import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s40752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 828753600833699860) (lf 57349)) (node (lf 15235063971) (lf 8486511163792654336024) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 9150485886046581620800) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 137999849750566) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900803498022609030) (lf 3416479) (lf 7231862355198526914592) (lf 900803498022609030)) (node (lf 26941055131685) (lf 126457528238156) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 9371900864724097204300) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1130512371275055172) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 16643981323) (lf 882796792335859750) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 8486421102795223040044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254024700054) (lf 1103463281693196296) (lf 135254024700054) (lf 135254024700054)) (node (lf 14093884496544902529118) (lf 7453178234893030866952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590957989897410068490) (lf 1117009264881107028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1026937269984591926) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 1103472078725873686) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 7010429357724455305228) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3342687) (lf 855785094202769428) (lf 1204359)) (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646789) (lf 9371927879724791709760) (lf 1646789) (lf 1646789)) (node (lf 2040037) (lf 134701315375142) (lf 2040037) (lf 2040037))) (node (node (lf 112709673787525) (lf 837753102634795032) (lf 891800693055733792) (lf 112709673787525)) (node (lf 95119165653132) (lf 139652607492186) (lf 95119165653132) (lf 95119165653132)) (node (lf 1843401) (lf 9372062994310682837068) (lf 1843401) (lf 1843401)) (node (lf 1859795) (lf 138002266177610) (lf 1859795) (lf 1859795))) (node (node (lf 83572884127876) (lf 109955995058187) (lf 108863999754288) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 8412724198492798189612) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794139) (lf 134702523547656) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 7453223270889304653832) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 1144050653854679160) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1144039658134208566) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 1130491477735243802) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 693631315811188748) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 738672805482364950) (lf 4630618117)) (node (lf 1035923583015338118) (lf 112162668904506) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 9150503904843137646664) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261609002) (lf 134702925594672) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433745) (lf 12482723847) (lf 882795691481890852) (lf 1433745)) (node (lf 12819226795) (lf 900814488306368556) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 9150621005030519259220) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 5534689829625983565832) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768341) (lf 918836583665713163) (lf 909834889216999492) (lf 18143619768341)) (node (lf 9224227824150619963546) (lf 981886979388424246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 1130484879725854732) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 101164196954120) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293663) (lf 7379472332187444281368) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734143692867) (lf 7527172404258653405242) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913040483) (lf 1130493677161185312) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 101164465389580) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3424627) (lf 6125057707475405668378) (lf 188423)) (node (lf 90068884532267569981440010) (lf 128655746220096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980293) (lf 9150593976835685220424) (lf 13758980293) (lf 13758980293)) (node (lf 61030076833871) (lf 138001998348358) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731785) (lf 14630469643) (lf 90167336173604) (lf 2214731785)) (node (lf 3959840803) (lf 7822284272944942678060) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 9371999951612480929882) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089211) (lf 5903633718300100444168) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462601) (lf 1026930675532202056) (lf 108859033845830) (lf 101715094462601)) (node (lf 96111964126363120197550110) (lf 954873077803057206) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 1130488178797658132) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 7305793433487435923464) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453079192) (lf 7822320290746845429784) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377247941) (lf 9371900854828492554298) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930162520133) (lf 747687706351681572) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342663) (lf 6125012668180596998164) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 747678907909849108) (lf 155655)) (node (lf 12013887651) (lf 9372062965723380514840) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 8486421113790339317824) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012120989734) (lf 1103486373450989606) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 352267) (lf 3539325) (lf 7010510433512864399392) (lf 352267)) (node (lf 59926672416805) (lf 119860995244116) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827023) (lf 9150566957436944203852) (lf 1827023) (lf 1827023)) (node (lf 2023669) (lf 1130525565414785092) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 17046790270) (lf 8191264187117543702566) (lf 10403111059)) (node (lf 136902151184537) (lf 8265096202707324796972) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526963769429) (lf 1103466580228128776) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310257855) (lf 720650710391455752) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 837756402512576650) (lf 1026943869403299936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926222913568) (lf 1144030862041055286) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862875) (lf 134700241125398) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 8191020978444014092300) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3514795) (lf 101165002588180) (lf 1335435)) (node (lf 1026915284114751620) (lf 13422362678) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 8634103152771341254720) (lf 1663051) (lf 1663051)) (node (lf 136354878750920) (lf 134702523826218) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 918813498284261508) (lf 981868290710913048) (lf 828753601907441700) (lf 918813498284261508)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 16845226072) (lf 2040053) (lf 2040053))) (node (node (lf 116558232961156) (lf 119852807667723) (lf 104459510726704) (lf 116558232961156)) (node (lf 105016045559987) (lf 8634103141776224976940) (lf 105016045559987) (lf 105016045559987)) (node (lf 51133398212635) (lf 1103489669972656136) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 747672308155727880) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 102264782405656) (lf 10805829787) (lf 10805829787)) (node (lf 6644392003) (lf 1144042956669141046) (lf 6644392003) (lf 6644392003)) (node (lf 53332690018337) (lf 137999044444186) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 6272631652368769122316) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 7010510428015306260502) (lf 9463472261)) (node (lf 3288653861) (lf 125356808634426) (lf 3288653861) (lf 3288653861)) (node (lf 8634058124478226456714) (lf 8486457146985404858440) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 137454725906634) (lf 134703462531120) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 1695883) (lf 12885426183) (lf 855785095276511268) (lf 1695883)) (node (lf 35737416622125) (lf 1026915279751790636) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972369477) (lf 9372062998708729348180) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 6124985639985762959368) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233367) (lf 1026922976333217803) (lf 999907981276201030) (lf 48930482233367)) (node (lf 12685107373) (lf 1053944574500094006) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1103472078054785036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 909801896485978120) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808763408) (lf 837753097467379736) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042086981) (lf 8412616119798322495546) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 134702523744288) (lf 6913024035) (lf 6913024035)) (node (lf 3440961) (lf 101164465897484) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3252619) (lf 747682206444732442) (lf 1237127)) (node (lf 129204227498147) (lf 116561655005256) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 9150611991234194735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 16845832280) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 15033171979) (lf 891803990382477350) (lf 10805715085)) (node (lf 102266595197074) (lf 9371810775139363586092) (lf 102266595197074) (lf 102266595197074)) (node (lf 9003002017000365523092) (lf 9150612004428334268512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007725) (lf 675614714117668872) (lf 1007725) (lf 1007725))) (node (node (lf 101715631349897) (lf 1144024265575612488) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691405471) (lf 1035937872303685686) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 134700106907668) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 891787500392595464) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 9150485864056349065240) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 9371927876426256826426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603340847750594628) (lf 137999715532836) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3162443) (lf 6125039689778361270292) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 7453250299084138692628) (lf 548883)) (node (lf 303139) (lf 109962706092076) (lf 303139) (lf 303139)) (node (lf 1477229061188665352) (lf 8412670166292385923136) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 15503777959) (lf 1130511269750145062) (lf 15503777959) (lf 15503777959))) (node (node (lf 1400971) (lf 3441023) (lf 87966836195360) (lf 1400971)) (node (lf 11068532859376786292772) (lf 128657088397396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695949) (lf 9150593979034708475980) (lf 1695949) (lf 1695949)) (node (lf 2007219) (lf 134703462678598) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 900814492534374444) (lf 93464394334250) (lf 7748434236364146507923)) (node (lf 16644513944) (lf 9150539918246993887276) (lf 16644513944) (lf 16644513944)) (node (lf 66526426865689) (lf 1103472077786349576) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204511576254) (lf 720650713075810312) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 8043618172539877081226) (lf 1144037459715145824) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171361) (lf 1117012562409111606) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202833862815) (lf 1103489670912180246) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 675616913140924428) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3457381) (lf 909808494495481876) (lf 1597603)) (node (lf 1368103) (lf 15033172022) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 9371999937318829768768) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084331) (lf 1130512369530224682) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 253969) (lf 1116976279532273688) (lf 747687704002871332) (lf 253969)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 8634085149367948017748) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 6051162634893771505672) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256524826167014998022) (lf 125351036895243) (lf 111056580591664) (lf 10256524826167014998022)) (node (lf 103916399648923) (lf 9150620983040286703660) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 1103492968507588616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 7305658325498614562824) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 116558433779736) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 7822284280641524072506) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348640) (lf 1130511268944838682) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3359035) (lf 738667310608580620) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 765694405930991638) (lf 10000375941)) (node (lf 162730942447652) (lf 139650460008506) (lf 162730942447652) (lf 162730942447652)) (node (lf 59928551710789) (lf 8265123239698251857992) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742821) (lf 16442392624) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433759) (lf 13422878792) (lf 101166076330020) (lf 1433759)) (node (lf 4362477585) (lf 1144008871808253996) (lf 4362477585) (lf 4362477585)) (node (lf 51133264076821) (lf 9371954915616207143002) (lf 51133264076821) (lf 51133264076821)) (node (lf 25233924184) (lf 7010429355525432049672) (lf 25233924184) (lf 25233924184))) (node (node (lf 48929945329673) (lf 954868679756480519) (lf 12348932184) (lf 48929945329673)) (node (lf 35738356244535) (lf 981890277923356726) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029609626) (lf 137998104920076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 882806691161735176) (lf 3195157) (lf 3195157))) (node (node (lf 106113677910169) (lf 1143997876691976216) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943859833552900) (lf 7822338323837052616762) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369789603) (lf 1130511269347491872) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 76973196640268) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899020805) (lf 3449251) (lf 855785094605422618) (lf 4899020805)) (node (lf 129205167055019) (lf 126457259802696) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832738445) (lf 9150639012831959007304) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538181550126) (lf 1130511271360757822) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1319057) (lf 15301959780) (lf 882806693175001126) (lf 1319057)) (node (lf 169328146415636) (lf 8412616112101741101100) (lf 169328146415636) (lf 169328146415636)) (node (lf 14161600663) (lf 9371981942711529554020) (lf 14161600663) (lf 14161600663)) (node (lf 2056381) (lf 7305586267904576503816) (lf 2056381) (lf 2056381))) (node (node (lf 828746454143238280) (lf 1035940073541779532) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551866543) (lf 954875276826345526) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008927827197329612) (lf 1130507970007253012) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211553) (lf 5534689831825006821388) (lf 3211553) (lf 3211553))) (node (node (lf 2886000675) (lf 8265096191712208519192) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 9150620990736868098106) (lf 1630279) (lf 1630279)) (node (lf 1603340847750348836) (lf 1103489671851704356) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3342667) (lf 6125057704176870785044) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 891794094777827348) (lf 1138821)) (node (lf 303109) (lf 123156845821996) (lf 303109) (lf 303109)) (node (lf 110514274869385) (lf 8412697187890150195264) (lf 110514274869385) (lf 110514274869385)) (node (lf 15504023753) (lf 134701315194918) (lf 15504023753) (lf 15504023753))) (node (node (lf 9887797105876965343236) (lf 83571943604235) (lf 909828290536620064) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 125358956118106) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679561) (lf 9150611993433217990732) (lf 1679561) (lf 1679561)) (node (lf 2023603) (lf 138001997742150) (lf 2023603) (lf 2023603))) (node (node (lf 5704425477) (lf 1116987274916986924) (lf 909820589123387434) (lf 5704425477)) (node (lf 34638576115755) (lf 8486484153190006341676) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426767385) (lf 1103475376321282056) (lf 66526426767385) (lf 66526426767385)) (node (lf 3219847) (lf 828752500516749320) (lf 3219847) (lf 3219847))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272032) (lf 1053965465221333046) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699612367) (lf 134700241453078) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309873) (lf 828747003226963980) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 6125039690877872898070) (lf 1409359877)) (node (lf 30239724199971) (lf 16643981366) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291233317385788735498) (lf 8265060189303468556360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 1130525563669954602) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81605370723245044590002182) (lf 442375) (lf 7453250307880231714852) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 139653412798566) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 8634103163766457532500) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 828739306377019400) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671562903) (lf 136348502523958) (lf 909831590682116158) (lf 10671562903)) (node (lf 105015911211163) (lf 864793387331960886) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 1130525561388253192) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 765686706665242632) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 126454038577176) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8486367067296275890234) (lf 14161633475) (lf 14161633475)) (node (lf 15101321377) (lf 137999044771866) (lf 15101321377) (lf 15101321377)) (node (lf 3506491) (lf 747674509863337996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 855766398478565398) (lf 13221666949)) (node (lf 58827831877675) (lf 119859653066816) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249052438445024641036) (lf 9371927884122838220872) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315693613) (lf 16845226032) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 14228185172) (lf 882795694300626980) (lf 1187857)) (node (lf 483379) (lf 8412553061706957799468) (lf 483379) (lf 483379)) (node (lf 12544200349672429731860) (lf 9371972930014716657754) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1040507) (lf 666607517547266056) (lf 1040507) (lf 1040507))) (node (node (lf 84122774184073) (lf 918844284206678088) (lf 909831584239665214) (lf 84122774184073)) (node (lf 69823216705591) (lf 1053947873035026486) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321755) (lf 1130514566540247052) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 101164197462024) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454617) (lf 9371783742546483036184) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747322053) (lf 8043735281518988918842) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442819) (lf 137999447425056) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 675621311187435540) (lf 3162439) (lf 3162439)))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 891797394520850458) (lf 684626317392527492)) (node (lf 8633913991695816810634) (lf 116561923440716) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 8412670172889455689804) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 138001460691006) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 15704342535) (lf 999900283486847014) (lf 5570207763)) (node (lf 34638307581975) (lf 7822338316140471222316) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577519767) (lf 9372063010803357253738) (lf 16577519767) (lf 16577519767)) (node (lf 137455329837244) (lf 6125012661583527231496) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 50031738740763) (lf 1008922873824018516) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019871287689374) (lf 1053954470104891446) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69825498701903) (lf 1130525562193559572) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 6644129827) (lf 9150539907251877609496) (lf 6644129827) (lf 6644129827)) (node (lf 12027736546106405347334) (lf 9372062984415078187066) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1099004218327990436) (lf 137999716040740) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277139) (lf 7231862348601457147924) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 7231871355800711905300) (lf 155653)) (node (lf 11476983971) (lf 9150593950447406153752) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 9371846814931498893376) (lf 15503843527) (lf 15503843527)) (node (lf 13208400242012121219142) (lf 134702523793446) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1138699) (lf 3441021) (lf 738678305724858400) (lf 1138699)) (node (lf 26941055131661) (lf 128656551526476) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 8265123241897275113548) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1103492972534120516) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 16644137080) (lf 882796793812254758) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8633995055385167888428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830006422) (lf 1130484879457419272) (lf 135254830006422) (lf 135254830006422)) (node (lf 14093884496544902529086) (lf 693629115311538184) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 102815008776339) (lf 1008926172627337306) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356162593) (lf 1035944469373550646) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913288357932668928030) (lf 1130493676490096662) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522857) (lf 7231790286609372577804) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3408225) (lf 882806691967041556) (lf 1335431)) (node (lf 125905692565637) (lf 139649520484396) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 8412724209487914467392) (lf 13490495625) (lf 13490495625)) (node (lf 1876169) (lf 137999850258470) (lf 1876169) (lf 1876169))) (node (node (lf 112711552868493) (lf 900803497418096664) (lf 909815091565248544) (lf 112711552868493)) (node (lf 103365704237196) (lf 125359358771296) (lf 103365704237196) (lf 103365704237196)) (node (lf 1646737) (lf 8265123246295321624660) (lf 1646737) (lf 1646737)) (node (lf 1859763) (lf 134705073340504) (lf 1859763) (lf 1859763))) (node (node (lf 954846693886673028) (lf 112159246352438) (lf 111063023042608) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 8634085127377715462188) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52233044189211) (lf 138001058430984) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 738665111585325064) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 1144050654123114616) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 1117019159478976566) (lf 5570601027) (lf 5570601027)) (node (lf 1843297) (lf 1130493676758532122) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 828750301761896460) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 7231862349700968775702) (lf 2483200005)) (node (lf 126455045701766) (lf 116560715481146) (lf 126455045701766) (lf 126455045701766)) (node (lf 129207314768067) (lf 8043735289215570313288) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288167125515646877738) (lf 138001460478000) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695889) (lf 12483354682) (lf 891802890870849572) (lf 1695889)) (node (lf 12819226791) (lf 918828887084285996) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 9371981933915436531796) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 5682263782215928414216) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 954865381221548043) (lf 107764488273988) (lf 13745439023113)) (node (lf 9224218816401005428890) (lf 1008908577555300406) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733373595) (lf 1130485979237498892) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 855758700152225800) (lf 3162383) (lf 3162383))) (node (node (lf 35736342700049) (lf 7822194189957278826520) (lf 35736342700049) (lf 35736342700049)) (node (lf 46734412161093) (lf 7822320309438543102010) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 1130494776672829472) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 76971719917580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3473779) (lf 738675004505620506) (lf 319495)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832738507) (lf 9371954905720602493000) (lf 14832738507) (lf 14832738507)) (node (lf 61030076833839) (lf 134703731900490) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 14630871130) (lf 828755801064947750) (lf 3288473609)) (node (lf 3959840787) (lf 8412580083304722071596) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269653364932) (lf 9372063002007264231514) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056427) (lf 6051207670890045292552) (lf 2056427) (lf 2056427))) (node (node (lf 88520954912905) (lf 1035937874518523976) (lf 999910174259609674) (lf 88520954912905)) (node (lf 96114251527134608856825886) (lf 981894675969933366) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241820749) (lf 1103472078591655956) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 882780299661443080) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453079184) (lf 8265042148516679974936) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289221) (lf 8265123232001670463546) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930162520101) (lf 1130494776941264932) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424585) (lf 693635709696950292) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 747678909386244116) (lf 155659)) (node (lf 15235113123) (lf 11543167020) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 9150503900445091135552) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007367) (lf 1130507971215212582) (lf 15504007367) (lf 15504007367))) (node (node (lf 614411) (lf 3359103) (lf 7231871362397781671968) (lf 614411)) (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893198023) (lf 8412724216084984234060) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 134703328641092) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 94561624227851) (lf 999890383050309670) (lf 12013723795)) (node (lf 12886417560) (lf 8412670155297269645356) (lf 12886417560) (lf 12886417560)) (node (lf 53332287332377) (lf 1130488177992351752) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204511772894) (lf 828750301493461000) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 981871590588432522) (lf 1035951068658057312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421881) (lf 1008926169741606966) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321423) (lf 137998776008726) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 666609718046916620) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3375461) (lf 101165002768404) (lf 1597579)) (node (lf 125355399856260) (lf 13690830902) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033081294923) (lf 9371972915721065496640) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 138001058709546) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 1008889888475185176) (lf 7231871364596804927524) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 139653010145376) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 9371927890719907987540) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 138003608354910) (lf 2007269) (lf 2007269))) (node (node (lf 116558434312324) (lf 123154362794038) (lf 891820483057057840) (lf 116558434312324)) (node (lf 105016045559979) (lf 9150611975841031946284) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909905947) (lf 1130511267736879112) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 828753600028393480) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 105563317338136) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1144050653250650166) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 134702523695130) (lf 53332555800609) (lf 53332555800609)) (node (lf 3424567) (lf 828752500785184780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3539307) (lf 7231871356900223533078) (lf 10000343173)) (node (lf 2617548809) (lf 126456320278586) (lf 2617548809) (lf 2617548809)) (node (lf 8634058123378647646346) (lf 8634031099575349706824) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 137454725906602) (lf 138001997414448) (lf 137454725906602) (lf 137454725906602))) (node (node (lf 1302663) (lf 12886007872) (lf 882806693040783396) (lf 1302663)) (node (lf 4362477615) (lf 1035922479140749356) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369429) (lf 8412724223781565628506) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307161176) (lf 6272559592575707807752) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346057) (lf 1053944574500093963) (lf 108864000081990) (lf 48929945346057)) (node (lf 12953559213) (lf 1116994970222805046) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 1130493675819008012) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 74772696662024) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884619280) (lf 864774695634255896) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926090784102505085681668) (lf 8633977048683239768122) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 138001058627616) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 855760900920426508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3375481) (lf 7453250302382673575962) (lf 1368199)) (node (lf 129205167038635) (lf 119860189937736) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849485) (lf 8634112164368642523208) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291503) (lf 138003608961118) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187981) (lf 15033524320) (lf 909818389160394790) (lf 1187981)) (node (lf 3422855189) (lf 7527172396562072010796) (lf 3422855189) (lf 3422855189)) (node (lf 1098999269653250196) (lf 9150621011627589025888) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 893021) (lf 828744803935240200) (lf 893021) (lf 893021))) (node (node (lf 6789122479188201341064) (lf 981896878281670732) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200686117051) (lf 1053952271081603126) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 137998641790996) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 909801897425715208) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 9371846792941266337816) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 9150593969139103825978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603340847750594596) (lf 134702523777060) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3195211) (lf 720657307461222420) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 765693306419363860) (lf 548899)) (node (lf 6778298403) (lf 112161729380396) (lf 6778298403) (lf 6778298403)) (node (lf 1477229061188648968) (lf 8486457142587358347328) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1108012517094375590) (lf 1130512369261789222) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1663115) (lf 3473791) (lf 855785095008075808) (lf 1663115)) (node (lf 11068532857727317475340) (lf 136353669906516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695945) (lf 9371954907919625748556) (lf 1695945) (lf 1695945)) (node (lf 2056439) (lf 138001997561926) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 981879282806915083) (lf 909828291207708714) (lf 1220629)) (node (lf 136352328261784) (lf 9371900847131911159852) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769417) (lf 1130493675550572552) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 6125057697579801018376) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 1035953267681312868) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 1144034160575987766) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967070927) (lf 1130511268676403222) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 675616915825278988) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 999880487445659668) (lf 7158066364012550996100)) (node (lf 3691307043) (lf 15301640246) (lf 3691307043) (lf 3691307043)) (node (lf 99739700883462732043010058) (lf 9372062987713613070400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930565173291) (lf 1130514568553513002) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 385041) (lf 1143997877296545816) (lf 765702099828031524) (lf 385041)) (node (lf 3154468903) (lf 139653278580836) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 9150593983432754987092) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8121147495) (lf 6124949611188743929864) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856673923078) (lf 126452897726518) (lf 122052099637296) (lf 10256632915856673923078)) (node (lf 103916399583387) (lf 9150638997438796218412) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 1130514566271811592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 7453232278088559411208) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 119856968712216) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8043645209526441345082) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401323098144) (lf 1130512368456482842) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3391803) (lf 828753600296828940) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3260783) (lf 82469278056470) (lf 11074117765)) (node (lf 162730271342600) (lf 109964048269376) (lf 162730271342600) (lf 162730271342600)) (node (lf 42336231399437) (lf 8412697192288196706376) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 16845045808) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695903) (lf 13422362635) (lf 101166076510244) (lf 1695903)) (node (lf 11215908654132681342992) (lf 7084387488397454164012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 8486529214475047567450) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130745) (lf 7231790284410349322248) (lf 16712130745) (lf 16712130745))) (node (node (lf 48930482233353) (lf 1026926274868150279) (lf 7305793463174249873470) (lf 48930482233353)) (node (lf 69823350956091) (lf 1008911876090232886) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224362949183415074970) (lf 1130507969470382092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 891813890416492552) (lf 3227925) (lf 3227925))) (node (node (lf 123705863954585) (lf 7084387477402337886232) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853827) (lf 8412634134196832010298) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 1130512368859136032) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 5903633724897170210836) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899086345) (lf 3473785) (lf 101165405241370) (lf 4899086345)) (node (lf 129205167022243) (lf 128656283091016) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793800333) (lf 9372062992111659581512) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007735) (lf 1130512370872401982) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 15435874311) (lf 891813892429758502) (lf 1204243)) (node (lf 20669825044) (lf 8633977040986658373676) (lf 20669825044) (lf 20669825044)) (node (lf 16577716423) (lf 9150639028225121796196) (lf 16577716423) (lf 16577716423)) (node (lf 2007261) (lf 675614716802023432) (lf 2007261) (lf 2007261))) (node (node (lf 828750302635278472) (lf 1117004866834595916) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 140200551866527) (lf 981896874993221686) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 1103489670777962516) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 5682263784414951669772) (lf 3244321) (lf 3244321))) (node (node (lf 3422871587) (lf 8412670144302153367576) (lf 3422871587) (lf 3422871587)) (node (lf 12027628456416746422278) (lf 9371981919621785370682) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789637) (lf 1130514568150859812) (lf 15369789637) (lf 15369789637)) (node (lf 3391821) (lf 6272631656766815633428) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 909808493555744788) (lf 1204357)) (node (lf 827429) (lf 125355869110316) (lf 827429) (lf 827429)) (node (lf 1646791) (lf 8486484164185122619456) (lf 1646791) (lf 1646791)) (node (lf 2040039) (lf 91267720216614) (lf 2040039) (lf 2040039))) (node (node (lf 81000834017446539126980612) (lf 136348502523915) (lf 101165807894560) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 126458467762266) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758963857) (lf 9371972922318135263308) (lf 13758963857) (lf 13758963857)) (node (lf 2056419) (lf 134703731114058) (lf 2056419) (lf 2056419))) (node (node (lf 10182981044251920580612) (lf 102263641554998) (lf 999892582073565226) (lf 10182981044251920580612)) (node (lf 34638576115739) (lf 8634058105779951190060) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691792317210304249880) (lf 1130496974085505032) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227907) (lf 7010501413119470108680) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 1117019160754192486) (lf 6375612447) (lf 6375612447)) (node (lf 106115490054304) (lf 1117015860944044086) (lf 106115490054304) (lf 106115490054304)) (node (lf 140202699612319) (lf 137998776336406) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375413) (lf 7305604284502109274124) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 828750302432985110) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 17046683702) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 8412634141893413404744) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 138000118693930) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 1105974) (lf 765702102512386084) (lf 1187979)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 9150611997831264501844) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 7231754255613330292744) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671546515) (lf 136348770959414) (lf 104465953390654) (lf 10671546515)) (node (lf 102816351084699) (lf 900822184887795766) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350227) (lf 134699302109192) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195149) (lf 828755799051681800) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 128653061865496) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 8633941019886220738618) (lf 15235375299) (lf 15235375299)) (node (lf 15101304993) (lf 1130525562596212762) (lf 15101304993) (lf 15101304993)) (node (lf 3522875) (lf 828755799320117260) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 909809594007109654) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 123158187999296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285601153036) (lf 8412724213885960978504) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315497005) (lf 138001461477438) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 14227767307) (lf 891802892078989348) (lf 1140957193)) (node (lf 417827) (lf 8633913990591875072044) (lf 417827) (lf 417827)) (node (lf 12544200348022960848916) (lf 8634112174264247173210) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007723) (lf 8191020976244990836744) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462613) (lf 954873081494143048) (lf 999903577189843006) (lf 101715094462613)) (node (lf 69823216705583) (lf 1116998268757737526) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241869909) (lf 1130525561656688652) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7231979435594699227144) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454609) (lf 7822284261949826400280) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 8265096210403906191418) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 1130525562998865952) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 828744804740546580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 6125057710773940551712) (lf 7379382255801213173892)) (node (lf 8633913990596238000266) (lf 119860458373196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 8486457149184428113996) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 1130525565012131902) (lf 1007715) (lf 1007715))) (node (node (lf 1812127763) (lf 15704342539) (lf 101166210727974) (lf 1812127763)) (node (lf 65425170161703) (lf 8043699245025388494892) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830104774) (lf 134699302215688) (lf 135254830104774) (lf 135254830104774)) (node (lf 2089087) (lf 693629112627183624) (lf 2089087) (lf 2089087))) (node (node (lf 10404224882845061103626) (lf 1026937272333533268) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9371810785588751483038) (lf 1117004865827602486) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701855) (lf 137998642298900) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 9371900836136794882072) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 7822320312737077985344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 1103475378334548006) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 738671708655091732) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 7305658332095684329492) (lf 286725)) (node (lf 12013854883) (lf 9150638986443679940632) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 8043699256020504772672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012121219110) (lf 101166210834470) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 3473789) (lf 747685502295261216) (lf 106507)) (node (lf 24741897609229) (lf 136353133035596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 8412697194487219961932) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 134703328460868) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 17046757502) (lf 891803991590617126) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 9150503889449974857772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568218308758) (lf 1103464381204840456) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14093884496544902398014) (lf 6051252706886319079432) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073901723) (lf 1053962168901124186) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 1053958868151468086) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357382577569822) (lf 1130494776001740822) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162411) (lf 7305577262904345001996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3440993) (lf 891813891221798932) (lf 1597575)) (node (lf 94569074278532) (lf 12482723894) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490495625) (lf 9150593972437638709312) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 134701583302698) (lf 16711983305) (lf 16711983305))) (node (node (lf 112711552835717) (lf 918817895927611416) (lf 6272640672762163413028) (lf 112711552835717)) (node (lf 846771849111306380) (lf 126458870415456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843345) (lf 8412697198885266473044) (lf 1843345) (lf 1843345)) (node (lf 1728691) (lf 138003608223832) (lf 1728691) (lf 1728691))) (node (node (lf 116558434312338) (lf 112155286749195) (lf 12348751920) (lf 116558434312338)) (node (lf 11585104751532957843482) (lf 9150593961442522431532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398278219) (lf 1103486371437723656) (lf 51133398278219) (lf 51133398278219)) (node (lf 3350935) (lf 738665113061720072) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 94568200896536) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1144040757645852726) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051161) (lf 1130494776270176282) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522869) (lf 720652912099065868) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 738672808166719510) (lf 4630683653)) (node (lf 126455515504774) (lf 119859250413626) (lf 126455515504774) (lf 126455515504774)) (node (lf 8043708269824413548682) (lf 8265096218100487585864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176132714901618730) (lf 134703328297008) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1302667) (lf 12482723851) (lf 909817289648767012) (lf 1302667)) (node (lf 104465350082726) (lf 954857684640120876) (lf 104465350082726) (lf 104465350082726)) (node (lf 14698569875) (lf 9150639019429028773972) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 5903624711100845686792) (lf 2089207) (lf 2089207))) (node (node (lf 48929945346069) (lf 981886979388424203) (lf 107764488454212) (lf 48929945346069)) (node (lf 9224227823600260169882) (lf 1026922976333217846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 1130488178260787212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 882780298319101960) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293657) (lf 8264916047727113371672) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 8043681238323460374586) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1130496975696117792) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 855785093665898508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3506547) (lf 738675007189975066) (lf 581639)) (node (lf 129204361732267) (lf 139650862661696) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980237) (lf 8486529204579442917448) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324303) (lf 138002266783818) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 15033171975) (lf 101166210220070) (lf 3288604689)) (node (lf 12550824099) (lf 8633941012189639344172) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364884) (lf 8486529217773582450784) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056411) (lf 6124994647185017716744) (lf 2056411) (lf 2056411))) (node (node (lf 101715631349909) (lf 1035937874786959432) (lf 111058057101386) (lf 101715631349909)) (node (lf 96114251522628260181950494) (lf 1008916274136809526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305051) (lf 1130493676355878932) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 882780301137838088) (lf 3162395) (lf 3162395))) (node (node (lf 8265006124671624741008) (lf 8412616101106624823320) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377182341) (lf 8486484160886587736122) (lf 125908377182341) (lf 125908377182341)) (node (lf 55531981545509) (lf 1130496975964553252) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457353) (lf 693635712381304852) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 765693303735009300) (lf 286731)) (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 8043735284817523802176) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007335) (lf 1103489671985922086) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155211) (lf 3383707) (lf 747685504979615776) (lf 1155211)) (node (lf 59926403915789) (lf 125358553464916) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 8486511192379956658252) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 138001863524420) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 837764092583575559) (lf 91266847801382) (lf 12013756563)) (node (lf 16644571321) (lf 8486457131592242069548) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865737) (lf 1103469878763061256) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204511772862) (lf 7231844327605877866504) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 981886983952621706) (lf 1117015861950873696) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691421857) (lf 1035947767908483126) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114603743) (lf 134702523662358) (lf 17114603743) (lf 17114603743)) (node (lf 3309867) (lf 6051207673089068548108) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3391845) (lf 855765298966937620) (lf 1335443)) (node (lf 1026915284114751620) (lf 14227767350) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 9371981922920320254016) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084387) (lf 1130507971483648042) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 918828891648401546) (lf 1026904286984699928) (lf 7305658340891777351716) (lf 918828891648401546)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 8412724220483030745172) (lf 5704933443) (lf 5704933443)) (node (lf 2007253) (lf 5460866824533992112136) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 123151745204235) (lf 107758045659184) (lf 1237015)) (node (lf 105016045559963) (lf 9371972904725949218860) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 1103490769484300296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 7010510420318724866056) (lf 3383707) (lf 3383707))) (node (node (lf 12819112095) (lf 109961363914776) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 7379562422871689527354) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348696) (lf 138001058578458) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473719) (lf 7231862344203410636812) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 747680007421476886) (lf 11074084997)) (node (lf 3288653833) (lf 128655343566906) (lf 3288653833) (lf 3288653833)) (node (lf 8634058124478159274122) (lf 9150539933640156676168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 137454725709994) (lf 134703730999344) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 1433735) (lf 12885426187) (lf 891813892295540772) (lf 1433735)) (node (lf 4362477613) (lf 1053936877918666796) (lf 4362477613) (lf 4362477613)) (node (lf 51132995625029) (lf 8634085152666482901082) (lf 51132995625029) (lf 51132995625029)) (node (lf 25233924214) (lf 666607514862911496) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619751945) (lf 1144016568994218042) (lf 111063023157322) (lf 18143619751945)) (node (lf 105565801365676) (lf 900825483422728246) (lf 105565801365676) (lf 105565801365676)) (node (lf 9224371956933029675210) (lf 1130494775330652172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 74774173057032) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225552) (lf 1053925882802389016) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681079912863791333380) (lf 9150485882748046737466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 1130507970812559392) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 882782498684698636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3408249) (lf 909811792090628122) (lf 1630343)) (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (node (lf 14832738501) (lf 9150620998433449492552) (lf 14832738501) (lf 14832738501)) (node (lf 13503516619794991923246) (lf 16443179118) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715081) (lf 15301640199) (lf 91265371078694) (lf 10805715081)) (node (lf 20669939748) (lf 7822320301741961707564) (lf 20669939748) (lf 20669939748)) (node (lf 14967005383) (lf 9150639026026098540640) (lf 14967005383) (lf 14967005383)) (node (lf 208915397443676) (lf 7010438362724686807048) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 720660063086346376) (lf 1008918476045942860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200686117039) (lf 1117002666804314166) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305037) (lf 134702523645972) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 999873890375893000) (lf 3293467) (lf 3293467))) (node (node (lf 3422855203) (lf 7822338305145354944536) (lf 3422855203) (lf 3422855203)) (node (lf 8412670170696942895236) (lf 9371972912422530613306) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603336999258325028) (lf 138001058660388) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 828750302298767380) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 101165002260500) (lf 77978150488493595035746308)) (node (lf 368677) (lf 116559775957036) (lf 368677) (lf 368677)) (node (lf 13490512069) (lf 9150539929242110165056) (lf 13490512069) (lf 13490512069)) (node (lf 1892581) (lf 1103492970520854566) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3506559) (lf 882806692772347936) (lf 1155085)) (node (lf 11068532859376786243596) (lf 139652204838996) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1843407) (lf 8486529206778466173004) (lf 1843407) (lf 1843407)) (node (lf 2023651) (lf 1103503967784779846) (lf 2023651) (lf 2023651))) (node (node (lf 5704425491) (lf 1026915279751708679) (lf 101166478983210) (lf 5704425491)) (node (lf 136352328261784) (lf 8265123224305089069100) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287234073) (lf 1103473177297993736) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 6272631650169745866760) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 1117018060974129252) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118368) (lf 1026943867054456886) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 17114587355) (lf 1130512368188047382) (lf 17114587355) (lf 17114587355)) (node (lf 3522861) (lf 6125012663782550487052) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3539301) (lf 6125012669280108625942) (lf 1089541)) (node (lf 3691372583) (lf 15435874358) (lf 3691372583) (lf 3691372583)) (node (lf 99740291179273090748661770) (lf 7822338331533634011208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564976683) (lf 134701583630378) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 647185) (lf 11543085067) (lf 828755800930730020) (lf 647185)) (node (lf 4228243499) (lf 128658296356966) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 9371954912317672259668) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 6272523563778688778248) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 128649974431755) (lf 7382695984) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 9371999926323713490988) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 134699301928968) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 747672310840082440) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 123155503644696) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8265006138411358617658) (lf 14161600707) (lf 14161600707)) (node (lf 15101321437) (lf 1130514567479771162) (lf 15101321437) (lf 15101321437)) (node (lf 3440955) (lf 7231871351402665394188) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 855785094336987158) (lf 13221601413)) (node (lf 162730942431240) (lf 112163071557696) (lf 162730942431240) (lf 162730942431240)) (node (lf 59928551661581) (lf 8634058121173113978952) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742765) (lf 138003608223792) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 13690830859) (lf 7305793448880598712356) (lf 1695919)) (node (lf 1466419) (lf 7527109346167288709164) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 8634103167064992415834) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905708437688) (lf 7305577260705321746440) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10330573015638421454868) (lf 1035933476740448320) (lf 882809986475393086) (lf 10330573015638421454868)) (node (lf 69823350956087) (lf 1026926274868150326) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956382669815962) (lf 1130511268005314572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 909828288926007304) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454623) (lf 7379535382582227583000) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289283) (lf 8633995063081749282874) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1130514567882424352) (lf 15504007363) (lf 15504007363)) (node (lf 3260741) (lf 6051207677487115059220) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4899151881) (lf 3506553) (lf 855768597501820954) (lf 4899151881)) (node (lf 6862972516324592599178) (lf 136352864600136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990904631520952460) (lf 8043735291414593568844) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 15436144742) (lf 909828290939273254) (lf 1543675923)) (node (lf 34638307680295) (lf 9150485875051465343020) (lf 34638307680295) (lf 34638307680295)) (node (lf 14966907031) (lf 9371999957110039068772) (lf 14966907031) (lf 14966907031)) (node (lf 2007229) (lf 5903651732698609958920) (lf 2007229) (lf 2007229))) (node (node (lf 828750302635262088) (lf 1117004867103031372) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 864796144299262110) (lf 1008918473160097846) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034767) (lf 1103490770289606676) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 5903624713299868942348) (lf 3277089) (lf 3277089))) (node (node (lf 6644097059) (lf 8486457120597125791768) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 9150639005135377612858) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789605) (lf 134701180977188) (lf 15369789605) (lf 15369789605)) (node (lf 3457357) (lf 738671705970737172) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 81369766428692) (lf 1335429)) (node (lf 6778363941) (lf 126455380754476) (lf 6778363941) (lf 6778363941)) (node (lf 13490512009) (lf 8634058116775067467840) (lf 13490512009) (lf 13490512009)) (node (lf 1892553) (lf 137999850078246) (lf 1892553) (lf 1892553))) (node (node (lf 9887797121270128132100) (lf 10201653272) (lf 855771896036704288) (lf 9887797121270128132100)) (node (lf 103915460010125) (lf 128657491050586) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843405) (lf 9150639015030982262860) (lf 1843405) (lf 1843405)) (node (lf 2056403) (lf 138002265997386) (lf 2056403) (lf 2056403))) (node (node (lf 117108257235091) (lf 102258474139659) (lf 104465953177648) (lf 117108257235091)) (node (lf 34638576050203) (lf 9150566939844758159404) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601361141784) (lf 134699301601288) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3252619) (lf 7231862342004387381256) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 1144040758250029158) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1035953265466703926) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 1130525562327777302) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 7453178237092054122508) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 720658409657204758) (lf 1409392645)) (node (lf 127005338427555) (lf 105565599039546) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410282221763) (lf 8486421118188385828936) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 16443179056) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 442379) (lf 765702103988781092) (lf 1187975)) (node (lf 7449600047) (lf 139653681234026) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 9371972926716181774420) (lf 1794259) (lf 1794259)) (node (lf 17114800375) (lf 7305541231908302716936) (lf 17114800375) (lf 17114800375))) (node (node (lf 711652314142883974) (lf 139647037456438) (lf 999903583229689918) (lf 711652314142883974)) (node (lf 9224227824150620029098) (lf 918836583665713206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350219) (lf 137997836992520) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 7305676339897124077576) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9150449853951027707962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095008) (lf 137999044952090) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211583) (lf 7453250294686092181516) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1105927) (lf 3359091) (lf 6125039693076896153626) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 125357211287616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939107644646129676) (lf 8486511190180933402696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429720636300764741676) (lf 134703329247300) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2214731789) (lf 14228217940) (lf 909817290588504100) (lf 2214731789)) (node (lf 417811) (lf 9150422824656682041388) (lf 417811) (lf 417811)) (node (lf 12544200349672429617172) (lf 9371981937213971415130) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007707) (lf 666607519023661064) (lf 1007707) (lf 1007707))) (node (node (lf 88520954929289) (lf 981894678989979720) (lf 891820485741428804) (lf 88520954929289)) (node (lf 69823216672815) (lf 1144019866924613686) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869901) (lf 137998105427980) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 7305766411889671651336) (lf 3277079) (lf 3277079))) (node (node (lf 864779649745617040) (lf 9150449835259330035736) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125908377215173) (lf 8634031091878768312378) (lf 125908377215173) (lf 125908377215173)) (node (lf 8634112179769926238370) (lf 137999447605280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227975) (lf 7010438369321756573716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900799099506311300) (lf 3375485) (lf 738678303040503840) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 123158993305676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 8634031101774372962380) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 138001460871230) (lf 1007699) (lf 1007699))) (node (node (lf 5570224147) (lf 15704612970) (lf 855775194571587622) (lf 5570224147)) (node (lf 65425170161687) (lf 8265060173910305767468) (lf 65425170161687) (lf 65425170161687)) (node (lf 122059885166742) (lf 1103458883646619656) (lf 122059885166742) (lf 122059885166742)) (node (lf 69826975227967) (lf 828747002958528520) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10404368998033136959498) (lf 1026937269984591883) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1144019871287591070) (lf 1144026463994478646) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364451407) (lf 1130488178931875862) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408169) (lf 666609713886167052) (lf 3408169) (lf 3408169))) (node (node (lf 11476967587) (lf 8634058094784834912280) (lf 11476967587) (lf 11476967587)) (node (lf 15503794375) (lf 8265042170506912530496) (lf 15503794375) (lf 15503794375)) (node (lf 61029808365639) (lf 1130496976098770982) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391829) (lf 6272640663966070390804) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 7453232284685629177876) (lf 548869)) (node (lf 15235080355) (lf 9371999915328597213208) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 8412634137495366893632) (lf 1646665) (lf 1646665)) (node (lf 13208400238163494748198) (lf 138001058676774) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 221195) (lf 3506557) (lf 828753601639006240) (lf 221195)) (node (lf 26941055082509) (lf 139651667968076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 8486484170782192386124) (lf 1695943) (lf 1695943)) (node (lf 13651140118577370775602) (lf 1103503967650562116) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161191059) (lf 17046683659) (lf 909818390100131878) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 9371864818334892130348) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287332425) (lf 1130485978969063432) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544365527102) (lf 6125039683181291503624) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073868947) (lf 1144034160575987719) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028256) (lf 1117009263874179126) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321435) (lf 1130496975025029142) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 666609716570521612) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3490145) (lf 909828289731313684) (lf 1204363)) (node (lf 125355869642914) (lf 12885426230) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646729) (lf 8486529200181396406336) (lf 1646729) (lf 1646729)) (node (lf 2040009) (lf 138000118186026) (lf 2040009) (lf 2040009))) (node (node (lf 774698310208405636) (lf 954846692946640920) (lf 747687701318516772) (lf 774698310208405636)) (node (lf 103365704188044) (lf 128657893703776) (lf 103365704188044) (lf 103365704188044)) (node (lf 1008919579920498832) (lf 8486484175180238897236) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 9224480056518695862450) (lf 16442572888) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954846693886673028) (lf 116557292929078) (lf 12348932144) (lf 954846693886673028)) (node (lf 11585104749883086422042) (lf 8486529189186280128556) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 51133398278171) (lf 1130507969201946632) (lf 51133398278171) (lf 51133398278171)) (node (lf 3416479) (lf 6272640657369000624136) (lf 3416479) (lf 3416479))) (node (node (lf 6375858207) (lf 10200989720) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 1117021358502264886) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051105) (lf 1130496975293464602) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359031) (lf 6125057699778824273932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 828753600967917590) (lf 4630814725)) (node (lf 1035923583015338118) (lf 123157785346106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 8412670170690432434248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 138001863180336) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433739) (lf 12483387450) (lf 90165859450916) (lf 1433739)) (node (lf 3288719405) (lf 981879282806997036) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 9371999948313946046548) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 6051198663690790535176) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768329) (lf 981886982677020730) (lf 108863999901766) (lf 18143619768329)) (node (lf 12953559227) (lf 1035930175722176566) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 1130491476795719692) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 891787497708060680) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293649) (lf 9150359763266782461976) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 8265042167208377647162) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 137999447097376) (lf 6913024067) (lf 6913024067)) (node (lf 3408193) (lf 101164465717260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 3539315) (lf 828753601236353050) (lf 1122439)) (node (lf 102815948431523) (lf 112163608428616) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 8634103157169387765832) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324271) (lf 16443179096) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731940489) (lf 15033491552) (lf 882796790993518630) (lf 9731940489)) (node (lf 12550824083) (lf 9150449846254446313516) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 8634103170363527299168) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056379) (lf 6272568599774962565128) (lf 2056379) (lf 2056379))) (node (node (lf 101715094446217) (lf 1117002667811340360) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691405487) (lf 1026930672914726966) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 1103473178103300116) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 891787498916200456) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453030032) (lf 8633977029991542095896) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172896167502018) (lf 8634058113476532584506) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162274341) (lf 134701180649508) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490121) (lf 6051252713483388846100) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 828755799856988180) (lf 286739)) (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 8265096213702441074752) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 882796794684669990) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269899) (lf 3408255) (lf 765699903489130528) (lf 1269899)) (node (lf 11068262641749675245580) (lf 126458065109076) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 8634085144969901506636) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 1130514570432561222) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 837764092583575563) (lf 101166478655530) (lf 14161240211)) (node (lf 136352328261784) (lf 8634031084182186917932) (lf 136352328261784) (lf 136352328261784)) (node (lf 48933972287513) (lf 1130491476527284232) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555360443547838) (lf 7305631303900850290696) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 981886983751221386) (lf 1117015862219309152) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691389089) (lf 1053962166686400566) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321375) (lf 1130507970141470742) (lf 15101321375) (lf 15101321375)) (node (lf 3326251) (lf 6272568601973985820684) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3424613) (lf 891794095985967124) (lf 1597587)) (node (lf 125355869642884) (lf 14630469686) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979639883) (lf 9150639008433912496192) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084363) (lf 1130511270018580522) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 918828891447050372) (lf 1035911486239457304) (lf 7453232293481722200100) (lf 918828891447050372)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 8486511196778003169364) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 5903588682303826657288) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 125353386082358) (lf 108857557303344) (lf 84022336846697872777953286)) (node (lf 103916399648939) (lf 8634112148975479734316) (lf 103916399648939) (lf 103916399648939)) (node (lf 50033349713947) (lf 1130512367248523272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 112160387203096) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 7527136375461634375738) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517664) (lf 1130507970409906202) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 7453223273088327909388) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 765694403246637078) (lf 13221568645)) (node (lf 3288637449) (lf 136351925076026) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 9371900862525073948744) (lf 1679437) (lf 1679437)) (node (lf 1126029114627145898) (lf 138002265882672) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1695879) (lf 12886040640) (lf 909828290805055524) (lf 1695879)) (node (lf 3288702993) (lf 1116987273641377836) (lf 3288702993) (lf 3288702993)) (node (lf 51132995624981) (lf 9150593986731289870426) (lf 51132995624981) (lf 51132995624981)) (node (lf 206716307161176) (lf 828743704423596040) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233365) (lf 1144016569262653498) (lf 122058139484248) (lf 48930482233365)) (node (lf 1564735) (lf 954868679756480566) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 1130496974353940492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 855785093397463048) (lf 3178773) (lf 3178773))) (node (node (lf 87046201075363972919787536) (lf 1116976278525100056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115941660810297348) (lf 9371846811632964010042) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 1103489671583268896) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 999876089399148556) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3424633) (lf 84668301312026) (lf 1122313)) (node (lf 129204361715875) (lf 125357748158536) (lf 129204361715875) (lf 129204361715875)) (node (lf 13758931085) (lf 9371981927318366765128) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538449985582) (lf 16845832302) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187977) (lf 15301640203) (lf 855785095410728998) (lf 1187977)) (node (lf 20669939732) (lf 8265042159511796252716) (lf 20669939732) (lf 20669939732)) (node (lf 14967005335) (lf 9372063005305799114848) (lf 14967005335) (lf 14967005335)) (node (lf 2056413) (lf 7231799291609604079624) (lf 2056413) (lf 2056413))) (node (node (lf 828750302635278484) (lf 1026932871938015243) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 140200686117023) (lf 1144024264971190326) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 138001058529300) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 74774173384712) (lf 3178785) (lf 3178785))) (node (node (lf 6644080675) (lf 9150503878454858579992) (lf 6644080675) (lf 6644080675)) (node (lf 8412670172896167501956) (lf 8634112156672061128762) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134568224772871192612) (lf 1130507971080994852) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293515) (lf 720657310145576980) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 882786895388868628) (lf 1106053)) (node (lf 6778363941) (lf 119858310889516) (lf 6778363941) (lf 6778363941)) (node (lf 13490512069) (lf 9371900858127027437632) (lf 13490512069) (lf 13490512069)) (node (lf 16711999717) (lf 1130514568285077542) (lf 16711999717) (lf 16711999717))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 891813892027105312) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 123159932829786) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101173961) (lf 8634103159368411021388) (lf 15101173961) (lf 15101173961)) (node (lf 2023635) (lf 1130525565549002822) (lf 2023635) (lf 2023635))) (node (node (lf 5704458261) (lf 1053936879865249836) (lf 855777393594843178) (lf 5704458261)) (node (lf 1531963) (lf 8412697176895033917484) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 1130494775062216712) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 738665108900970504) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 1117018061242564708) (lf 2214846487) (lf 2214846487)) (node (lf 106115624304800) (lf 1035951066443415606) (lf 106115624304800) (lf 106115624304800)) (node (lf 14967070879) (lf 1130514567211335702) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 6272586616372495335436) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3359079) (lf 693636811892932630) (lf 872488965)) (node (lf 6912663591) (lf 15704342582) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385855918090) (lf 8043699260418551283784) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801099) (lf 138000118513706) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647175) (lf 11543863340) (lf 7231889378995314442276) (lf 647175)) (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 8486529211176512684116) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 630578717843881992) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 128652189450294) (lf 882809992917844030) (lf 10268893331)) (node (lf 105015911276699) (lf 9372062976718496792620) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 137997836812296) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 747672312316477448) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 125354526933016) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 8412580091001303466042) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 134700509888538) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473723) (lf 7453232280287582666764) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 101165136805910) (lf 11074183301)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153092) (lf 9150566955237920948296) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315693645) (lf 16442572848) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574581133446) (lf 13691347020) (lf 882795692824231972) (lf 7600842271574581133446)) (node (lf 450611) (lf 8043618180232095678508) (lf 450611) (lf 450611)) (node (lf 12544200349672429731908) (lf 9150612001129799385178) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056315) (lf 7453151213295266594824) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929301) (lf 918844280247222279) (lf 891817185730150462) (lf 88520954929301)) (node (lf 69823350956079) (lf 1035933474257109046) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810525) (lf 1130512367516958732) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 101164197281800) (lf 3162391) (lf 3162391))) (node (node (lf 106113677861009) (lf 7822257240352062128152) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377182403) (lf 9150503897146556252218) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 134700912541728) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 6124994653782087483412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 882790195266093082) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 139651399532616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 8265096220299510841420) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 134702925807678) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 15435874315) (lf 101166210547750) (lf 1812111379)) (node (lf 34638307680279) (lf 9371846803936382615596) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716375) (lf 9372063007504822370404) (lf 16577716375) (lf 16577716375)) (node (lf 1810621) (lf 6051225685288554807304) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 981901276059746388) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689390) (lf 1026932871938015286) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825498701915) (lf 1130514567077117972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 3422904355) (lf 8634031073187070640152) (lf 3422904355) (lf 3422904355)) (node (lf 12027736542807803314182) (lf 9371999934020294885434) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 1130525563267301412) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 828752501322055700) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 81371242823700) (lf 1597573)) (node (lf 6778298373) (lf 128654404042796) (lf 6778298373) (lf 6778298373)) (node (lf 13490512009) (lf 9150566950839874437184) (lf 13490512009) (lf 13490512009)) (node (lf 16711999689) (lf 1130525563401519142) (lf 16711999689) (lf 16711999689))) (node (node (lf 95117487743109) (lf 83571943850008) (lf 882793493800976416) (lf 95117487743109)) (node (lf 103365704237220) (lf 136354072559706) (lf 103365704237220) (lf 103365704237220)) (node (lf 1679505) (lf 9371999943915899535436) (lf 1679505) (lf 1679505)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235077) (lf 109960223064118) (lf 107764488110128) (lf 117108257235077)) (node (lf 32439015923739) (lf 9371927868729675431980) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900407449987383320) (lf 137997836484616) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 1117021359777448042) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1053967664244621366) (lf 4765294659) (lf 4765294659)) (node (lf 17114587295) (lf 137998776516630) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 693631314334793740) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3539303) (lf 6272631657866327261206) (lf 2483134469)) (node (lf 95668720124038) (lf 109963645616186) (lf 95668720124038) (lf 95668720124038)) (node (lf 129206375243971) (lf 8633995070778330677320) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261609034) (lf 16845832240) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302673) (lf 1138742) (lf 101166076002340) (lf 1302673)) (node (lf 11745452199) (lf 139654620758136) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 8634112170965712289876) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 630578720528236552) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 139646432886795) (lf 891820490707484740) (lf 1253401)) (node (lf 9224227824150620029082) (lf 954865381221548086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350171) (lf 1103463281961631756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260685) (lf 765686709349597192) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749209) (lf 139648178307096) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 9371810782835944980538) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1103472079396962336) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 765688908372852748) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3391859) (lf 720660608680460314) (lf 73735)) (node (lf 90068884532267570048622602) (lf 126456722931776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124504285601103884) (lf 8634085142770878251080) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438324327) (lf 134703463465030) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473613) (lf 14630469639) (lf 999889283538681892) (lf 3288473613)) (node (lf 3959873587) (lf 9371783753541599313964) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 9150639022727563657306) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 5682272789415183171592) (lf 1007675) (lf 1007675))) (node (node (lf 101715631349911) (lf 1026930675263766600) (lf 107759522218052) (lf 101715631349911)) (node (lf 69823216672799) (lf 918844280247222326) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 1130485979774369812) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 855758701897170952) (lf 3293463) (lf 3293463))) (node (node (lf 1008894837821472912) (lf 9371810764144247308312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111478853765) (lf 9150539925943575281722) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1103473179177041956) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 675621313871790100) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900803497552822404) (lf 3391869) (lf 828752502127362080) (lf 900803497552822404)) (node (lf 1417261) (lf 125358016593996) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 9150539935839179931724) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 1103490773510832196) (lf 1007667) (lf 1007667))) (node (node (lf 5570256915) (lf 16644104312) (lf 7305793449980110340134) (lf 5570256915)) (node (lf 11437260579116744491030) (lf 8412634126500250615852) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135254830104726) (lf 1130480481410842632) (lf 135254830104726) (lf 135254830104726)) (node (lf 69826438225983) (lf 7305604282303086018568) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404369013426501148682) (lf 1035944471588290644) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1144019321196232862) (lf 1008922871206674486) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451359) (lf 1130491477466808342) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424553) (lf 828743704692031500) (lf 3424553) (lf 3424553))) (node (node (lf 12013838499) (lf 9150566928849641881624) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 8412616123096857378880) (lf 13893165251) (lf 13893165251)) (node (lf 65428391780423) (lf 134701314867238) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424597) (lf 747678905225494548) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p40752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x495605c92550e5d48ee91d92b385864ac6035823ea4771bc4161808d24760a7c00e92a1017e029a957c8550ed549d61278281254a399493a8d32a54b0adc04486e50dc611f431d8b1b04ba1e1c38c8745017203946d0852d1bb54a8616192a4a53300b493d80310dca1b8c06981bb036e11346c58d831afa365c6ce82810c7614b458d523b8dce1b8c95747298de21b9c37187292542023491d929905860a7c957c20304f94aae20a83eaa54f17ec1fd5299a47637e495092990d3a1a4c711824b1a7a39bc033804900f201f420f927182c2140291dd2a125321ca414c80531c76396404482ab2476032c0c981bb036e06cc0d68eab1b3e36f46ee924b00c2039405c924324e2388a940c38106ed49c61268d3d00f204fc9405259833a04ba91dd23b1bba1b9c370927106ed48ee95280cd0586388c9558d3d254e04fc0318e5901ca49640de86e70dc20ddc944838102c207246cf876f24764ab638a875702614aae95282c32553388c1268e58a54f4a84029929900f14a9637386e106fd4a8e0338078a5434a6c394529f90f61d9a94ec52d02f94a6e37886e70dc60a8c153809105824a5294cc7290de21b9c37180bb018203ac1519297854e4a560fe827c8fb321e43ec52938ece4a4643d8744a51f1dbc0e5528181f60184940523d8de21b9c370923ca51b0724945c0b924aa1dba944c6f10dce1b84943c39b06ed1ca63948e5886f71b9c37081ad071e0dea394d26d1c761ca41408df905063574029808d248e029a942c0fb250702e4940c74724ff1c743ad8130a4fb014c04680e7014d49ee0d99232a4f3014c0535277820204f293ac16700f149a63b8925190f61d42394d2510dce1b841bf87290586388c72c8249044e37e2928c6e50dc61a7434981bb036e06cc755925124d149ce03d841d09f549c61c78e6ea4df223442e526d8dce1b8c930c09124c149ae2328448a47703cc07d923aa383024c8e0477b8e461dea934cea124cf478c282526582d2012403c5263911e210e4408842a4af1b9c3729256a4c30b0413c4227844e0074117525f8dce1b8492ec38f06ed496e37386e5031b023c0c6525983261b9c3728195032e36f46cf808f24af04240c8525590f21d0a929c5a3039949466de86e5249f14b450b524d80a2029a925c6e50dc611fc23d8e9923c63a82924d2411bf1491e37386e1248b02fc060837ea48701ac161924183f608fa03fc06700fd48fe03582c303f6090291ec0c107360dea8bcc6b10e0645dc3654729a2f21b8c310872916652cc600f803104491ca68bc86231d521b8457a8b370c2a2cc435b85c5247a2244394883b0c0610342048d3d1d1a4676027919ca47b1b8459b86d7069e1c0a91dd2331b7948e6073807ca46f1c0c396c88b0e5a21f643e86eca46b03b403c52338dce1b94918c08f032145e61a786d706f245e2917c3f10a0145e63708a2286f31ac48bc437786f203441bb47af8d5a0f642b784e28e571cac3d7522d864648ae3d8872d10d61b32907d20f0f6148a635686d4a44f081410386a6a44b1acc36552238d62484a8ffd1ff0f614886436879d91021e7290fc86f0e521f241c2521d81e2078a90ac6ed0b62485443f521ba38600ca3e2c72d0f89486635c8704a42f1f143d3c88d0f4d48564408822a4271b64382479f8f3e0e1c39487c8a423222c907c88d0f35483617791c58dda47143cf520b8ad21be2904c2d7046e0c02430c8610d0d1ffe43887fea40f1b8435e870ca40b3d3c79d831d1df9480e40a88290f712036446880ca40320348ffc88d10d547f639487ab060547ee438879ea3f30b0413a51f7857e09da8fac5ad23e721bc4388824a3e31ae41aa8300a3df006c01783e89f9b3f34143912c83ff07fc0fe91dea3db0cfc8ef91eb812207f41608276a3d307f414b8274a3cf0dac19f51e58dee15ac0f081df035a0e4a8d5c3b32355478e049848b076611328f0c121005a08aa1a1c6e706920d0a8efc6e70685477605f80c30b421b1428051db8dc247661a586f8a3af030c06981dea3ab01b43638404a3a7019c076816300f547463ef91cf90aa1d728e6c06d0916183e202860b0c1e1a9a8e5c0c9019e00ca8e4c5f1238f1bb441791c590e2220a8e1c1ff04021a9a27ec6c709fa01b42458404a383123422651bf81da06ac0ae81dca37b1a5435084fea37703b40d5815d03bd46e6076806702d201e28dbc0bd03cf032c0f141e183ce02fc0f051b580ce46ce213807ca3631aa435e86d4a35f03440f151ad8dc21b8c3738bf6a337019c8cd51ab8126122c22245038a061a5c27e51a98b761be28d3c5b50df14696699852d1a7116de0d781df0b6e1be28d1c4ff09fa1b1c8d0519181260eb48c851a1890e467e0368415075610128cec06701de466e211807ca33306bc2dc9197891216828cac067090e1074202519380ce03bc211807aa32311842428444a2db1bb41c2887f11021f1a393c8830e521e7c43f872710da45b28c7c4ef02dd46362ae86dd085a194c8c5c53123131bb44069187911a21f28c2c20304e9460e36685eb230321b4416c881105945fe34e868f22fb15b437c517b8dba15742168536a2f31b34381917790d645d6446888aa2e7043c0c551718a261b42367c6b50d9d45be25c84bb006545b6367867905d945ae36f82df06a20c828b4c203057e091a8b3c23704a1) (q (ReplayFast.packedGroup 6 0x48ce23f847b25f135f637086e7036e0dfa6b2c0e72569357e05f80c524991c6637086e706120dda1bdc069036e04f2117c22f03261c640338d612466006c6b2822f0e3235840c99233005e023c37292571abe1ca493686e306f618ec6be8485089935f66ea81971b2d358603381931ac2006c6be879702c204f26bec169251935860338d609acb05a491a4d5f845e1b9437186e716362b6c12481791abd35868dc879702c2491c03c4d5f8dce1b8c56d834f0dae2b4616c92f68e3308bc0c9925f0e321e5c919802d0036089497f4797a5ca35f40ca8d7e8e3308bc92f819324ae1c640ca925c8e330934685437b832637140ca81971b4e495c6c3422f8e520ab4031926d0e2a0dec09f8ad10f2e0934117816902ca341c68d8d03011207c407a812f0eba21543c5930b04ba4bcc974422f849a0924394926d259e08bc68d8719250108be12492cf0f2e0dec568813f0e521c54156806324da059c1178de51b06359404481f101ea4b04985422fa4da08bc044808524fa353a117c249259e1e5c1bd813f0e521c54156806324da08bc6c3923b025e1d7442a8749017211f4240927a845f01341bd868b0dde1a740b384e504924b3c3cb8ad1027e1ca438a82ad00c61b9437381f1045e0894014802d031e4c2c42a875d1ac2366c6af85f71b26134c50a4d61825e03ec07a8d60a617018c3a48779017219a411d52cf81b24bbc07292a51b811e5e1bd8ad10e521b9c3708377071e0e04923926d0492093411992cf05a6346c9528de48f0b097405c92910f0d0b4e04482ad00c61e6416986650f2e097443c8784a59f037c97780e51a8e49f46e04ad18dc21b9c56f824915a20ddc16f8309166e1ad49764d4ba59e352c6a7437ba60e0dea984c0e700f14c1e03380ef2473109c0404723890211f423b80671aae4b6c6ac841d009248e21bdc7290e3a09341bd871988fa120447c437b8e521c741bd824d01ca018c15893071a36022405c87450e961c6439187870fd6215c9849281050633fc046930aa503018c39482b101121b9c37092810f314c2e97f80890562014c9358d330c7619b42fd86011a5e01b40758487083602ac202844f073a10d2984c1f101120ac413f929b04ba18ec9358d32a60f1b9c3718091058209e494d829925fd49ee37286e31c66478c718437b8e3a49ec92e81ad06f60e3c06081dca60b1b9437184491aae113c981c03701311dde4348776a603038c06f8cfea5d3038c974863b1a654bfe124824d1a254b3e14382831bc949ee93d81ad251b0e3c07681dca4f7019c93d80ef00f149ee02692658492370238ac6e70dc201a40db925f06ee491c1bf838105821c5407280df25de351c024816100f11c5692b92bd0e29494e3b9873390d21cca38ac06924f604f400d810100f2494c38a876f24ba49941268d02a4cb49940a6814f1a6d49ee09f816124a61c543b79265839249761268d0ea4a7018c1588743017211f4240824d11f31b943718d3323c634ba38ec729056235dc37386e125f64974932871d00d206dc92b925f1b4a0ddc1bf8dc30702031c06a82c1032a37f447c813d027e058468b805f251923e692b8da51b86065497d86e50dc61b84017844d1c2e18ec47c8a9d017214b43a18e1f0e2a16843b792528e3b35dc932925d0dca1b846c2871d032e06946e191991c3d499637386e30106021c0448da51bfa06cc967525d81b203940718dc31a2e019c932471d9aee3614030872925f60ac437386e101721d1c38e875b24f649746e1527ba4f6052470e527ba4f64bf60308130a5f71b94371847d09024be670b91e31c254afe03092bea4cb038c06f8d1724ca353293dc0f301f649ea97bc2ed241e0c8a97ac88d0f614bce07180df24d633fa93dd27b1b494bc6069837e9aaf1b94371809323c611242328d56a5df03940718d0ea5db0bb4975d2210d994ba693680d901ca038c06f8dc51a36353c0d6838f00ce05a4024807b011a02ac973c49703c94b960cb819d1b41352e1408d4aa3a7012c8e951879c2e1804747473b90f61cea396c6870dda461c42e47058e5a1c12971c72d244549be343926f10554b8643d8786a5bf065405c809925bb1d0c43c8738a56b023495a526b890a49aa96dc47d09023a3a392c7e101721c943a652d98e8e02e296bc8690fb94b5603180651c254b4e72592d18c024b42935c08d0dca1b8c93552d1874a0fea967d233058200b413e52cd8dca1b8c23e84812597393c8f18e4aa4af023c92b52c9a3c63a5a943c6e50dc2120c8cc8e38a47703cc07d927b1b4d35de394923b1aee4a1a963c6e70dc206b41bf52a5809a46d2950d25b1b594a660258078a4eb024c927c48501ad35de94d926d058601ac37386e50dc61b841bd924706fe08fc06280d3032606ec0d9801d006207a40fd844d253235dc6d48d511bd2389c72a8e4f0a5a0a1450b4d7780c24af49278d77254a0a041418d4a9aef0ac40308df31baa36d474f80e5090649d494281411aed493e3728d4f1bca369c7198e39050e493a94cc1b7018a49b494c8d86a4770b0c035924124754a1e37886e70dc24a840d69286a5874b0c05c52c590d21d6a961c75b10d21d1a960d1cf025d4afe05c87470e3a1d6c09a479981721d2c16987230f314af604380891b4d4aee0fd805304494ae6046924ca56f21e43ab52b58092029a942c0612509) (ReplayFast.packedGroup 6 0x17c37186e726a20c746fe827d03fa4d529a9c24f1bc54d4607d808724fd4c0e37086e707024d441bb9353255b0be498182e31b5e03ec0a380e10326017c9ab8077255a1cba9abc0bf018a00d401b803b1aa64d5c7385303880e4c0c738840f1cf14c0e1718daf01f6021c0a380e10326034c05f805f02621d5c43c87390ede072c2d184a7089e11bc9818d52a6af11bc054535387021b9c370935106ee382c1a8835526a549fe0bd927f0ed14d4e37086e714a14d460a380e105c6064c02f93411b4a021c98d875d10aa1d249a8935301714d566f1824f1c014d4e1658e00a6a348cc70f81bb1c160e0c7005341828e03840c9805f2682021c98d875d10aa1d24126824b0326034499a82b3269f02e4966d2cd1cb14d061718dd8a67b499c719531780de4d0292bc2b50556390a171c2e3036a4cf470f93231c7205dc16980d301a2032c06286e50dc608fc018844d1d5618ec74f42e3a67a034406286e50dc61b9c1719257262e37f292bd33d246606cc705925702ee0b4c0c9805f01120ad405c874710d21f749a78e170c76388a9a7d33d2466034c062805f0dca1b8c8f1844d1c260e741d683f308163842919c6e50dc648ca9a6c2bd1c754a9e99192491bc9091e06980d10196031437286e31cea478c2268e7300620e74953824685c706d492680d101961a4c34e82e30489492606880cb2481365606880cb2491364e06980d10196031402f86e50dc6478c2268d9500620e741d682471b2617ec9a5c40b07e94cf6926933d268b09346c5533d835201bc99e934181c24bbc6e3533da68205dc16981a9036a064c068805f049a092c6e39335267a21549a253498906492a5a0c6e50dc21b9c5c9835316814d1e6ea91e31ba54d163ae819300be051c099534390aa1efa9a0c1b3249a093499f5317a62e09f299fce4305f2362a99ec2b303e202243a48779017208ec330924b1d554cee9628768a67346b45dd5291802a02e49488716a66f1d2c12d878d903e1e3299ac6e30dce37a4713929581224a52999cdbd063a38ea998c44d1c9d1f4e43487d2a65f07f4151532d82020dea3f0c7c30fc14b7696e80b8a657014c14c932983fa0892993c74501714a4e05c929302f5495e07092571b854c96713831d1c854c8e048922c926f273449b532181f64bde0a392f6a63f017c06d809700ee4c76399873ca63703ec0975319863a096a98bc02d031d4c56044825a96b32d6405c5313859a0e22988c35307094c3e37882a6a45b1b8c373922ca61b1dc40e452f9911e1ece44087b2a5ef017c0708197039204bc974d2c50ee54a8642a878aa5331e943e6887718611d063c6881f0e814a360d781e2a51721bc3e4522d84060afc13e4dd9849a36a26d8c9bb022e2a426d6c40b1b61366e3668d7d8dda21b4440887e9a8b1e843c0c85b0f010b8e308850485a7351416982e306b21b843718abc9ac31a4c34e84fa9a8b1b8c51b4cf5a51607325acc8550e9127364e68d7f02a6341a4e6c14b0292343a49bcd9b1bb2051c69b47c5817e032c94c47b1849e368a169c2d305c71b8c3738a4c85a71b5c169820f15a10b4e3d886e10dce0b8c3e289cd05a606cc1bf82c10dc61bc436b829f159a0b6410a92f685a71b8c5ac838f248e24dc3708ba91b5233d416082c31b4e281c0f8824905a6368a67ac6e10d261b9c34e8d7d06fe06ec27f49cd8f6236b40d992a08f63396c94686e305c61f145ac86e117521b5c16c83230f6222343cd886b05de30c45d38309139a051473c4c318d621b32169c7291b4236a46d380e5049a342c6b0804d05a609fc14180a71a89281e38e8e00926b223c407c881101d1f163e289350dae281c3d4493585be1ae436b8303025a24d490c888f140f22043d9923c8f8b0b7c36b86e10dc61f1467c86b524591f1616f86e305c61b8461886d70dce0c8c3d8888d0f361f1472d8dad03660dfc1618e0725f238fa3e2c6ef0d161b84371869d0612281c1778113022e139466342e38dae1b8437186e707020ddc946812d05c60b7c19187b10f7622343e6879b10d6225c97292e90f8a0bb410d862119e91f1636b82df06461ed443887ab0f6222343cd87c5261747c497cc24905d94ba636b86e10dc633e449a9218a5cb1ad4366522b8d2635c634e84fe85c71b9c370838106ee396c6d7808f251a04b437286e305c6273449a8e7b036a064400d81031ae205040a18dcd2372349a49ac6930d3a4be2171c6e10dc62ea449a86e707020ddc946812d0d261b5c34e813f25ca2e9c9158323064a07dc17192e90f961f3444b922325f315cc27f52e980c20e141c382cd0596065c12e812f258a1e22915c6e10dc62ea4358922aa5cb1b8c36b82d906461ec4446879b05da086c3108b9e90df21c443752cf8e9602e2946cdaf249a363a3fec8810ff94a0616c82eea35b0e0437186e7251a4a048d652c18dc61b9c9604ae58dc21b8c3738adb166a0d4c57252c197764a3637086e3251a0d441ac8c30a51b1b843718ba906a62d623e2d23d070a1f143d8528186aa2d2293ec2d905d9497e73a847d1cf949760d9837e8e4f1c9c37652578352496a926c1b124ad48f616f8359064548ee07492b89117223444592228ea31d4443d8730a46b0b649164ded9b4e18ec6da422f9aee08bc7038249049a37b469192a5017e03b491e51a5a34a342a117c22f0e39))) (q (ReplayFast.packedGroup 6 0x1bf4294852f03f207dc32d872c85fb0ad418e8011002606042188260847f0b8c1238da904664c8c713831d0326034c06880cb018a017c72c82fd1b8e08fc72a81b91b16051c9a8423fa646389c18e86e50dc21b8c37386ff17d214b4727844d006208fa17ec3f10d261a740d581af0a09091e57282e304664c8c95e819300be35dc956824705fa08cc9918d77255a2b9417192bd0326017c37886e10dc61b9c38e8c2101721ec43a38da11b8a0e5c434831d177e2eec3ee863b1aa9308623e8c208f6306bc119871d0f621bfc924824f1bed1ec6171823326464af46bb92ad0326017c05c874910aa1efc17e83630f62093c95347b185c608cc18e92490f611c76119824f1b290bf611993231aee4ab457282e3257a064c06980c500be1b94371871d05fa36f46ee9333035606bc6cf8eab01f6492c05c87450e8e21ec43487670fba06042968ea123c6113474c839d075a0fcc2058e8c85fb017c171823315ca35dc99192ad0e3a4af40c980d3018a1b9437191ad1a8618ec61080b90e8e21a43ee8d5505fa36d48f1844d1b66360e1ce83ad1b5a0fca6aacc2101a6031402f86e50dc61bfc32f8d55035e37548f1844d1ba60e741d683f5081637426aac0d3018a017c37286e31d3e478c2268e97073a0eb46aa4c218dca1b8c933848318410bf618e8ae505c608cc99192bd0326017c05c87450e8e21ec43487670fba360c0d582fd01f605ea6c1d3230de21b8437392491b820a7c56fc28115bd0bf61198d931b2d0bde17e82f70e59350e95e81930dca1a4c371869d1b8a369c94381ab035e02e471c874910aa2074982933c984312040d792c88e3b4c8c95e8193048f1c746e68daf1cf606ac6108d8f017203ec3a2887b0ece4a740c98c2101721d1c43487dd048d2b960de82332646034406586f1258e35dc1cb92ad15ca490414f4ae9a5b63a6423c8ea095cb0b8c1199323257a064c02f8ae9028e054c6c18e3715ca37941408d429bcb0a0c5724d839cf606e46c74ae9849e360a572c6e10dce0e0c5698ae50f322ba43328dbc9b0708cc99182e30326017c99881b92642360c6f78da31bca0c749a85321846603440659320a663034406593211bed4aee3a180b89a8708cc6a181b9249237da6a1c1471a864aec6c14ad387060c7456952c7a6920b8c1199323257a064c06880cb00be35dc95680b90e9221543df824f258e0e0c3cc827f264237e46d18de50dfe0c741b1532183f6090430a8226a58f49246f752ada4ae0abc7164c218dca1b8c23d847f1cea478c7394233a55a06dc11982fb85f60aec15e8e0a85f7388c15c8e7c84674b1c95681ab036e08cc06880c50dc61b9c17d8e231bba39f47558c211c7609f40fe824b1bf130861718dbd010e064c02f924b01721d1443d876701a6031437286e3063a05ec0bf80030a5a3a84224844f25be49ac6ae42fba58e4ab40db823305c61b9437182fb1c3e39ec6dd8c211c720c74990847d09024b269648e9ea643308471c81f105c636ec043819301a6031402f86e50dc602e43a2874710f621a43c387dd04c218ec74f91e3089a3a5c1ce83ad0c0235569a58e889843034406286e30dce09f40fe824b1bed0bee96392ad035606dc0c9805f0de21b943708483072e0bec990808701721d1c43487dd1aaa4cc46e18e0b1c2e380437f8c20a6630344126824b266930861c1852d18414c861718dd885f70b8c17d8dd99bb23692982c6ff0a5a161293cc6e50dc238b471986ff0a5a33726aac0d301a2031402f86e50dc61b9c214844d00620e741d6827d1c5e37f493c927a85f7120c963819300be021c05c874910aa1efc3a388690fba1d1443d87eb0ece1d0c43c8739255a06ac0db80d3018a1b9437182fb23c61124226844f073a0eb49359321266235549825331810e38446a6803b01313556043805f0c020fd4038840b25be3552990c05f1b86374c6e892798c024d2a17dc0870906064c17d8e750a5a18ec93c42fb8dca1b5c37086e30dce1bfc18e8be906ca2fdc296852b0a4618e43188e1705eb0bec17a872ca60718ec5f352c7a55a06ac98b52ad846648aa93cc439002205f2119c23303724d146c252678dca1b8c23e8481268d378e13f827890bf18ec716471d835e06ec6e642359102217c3434233846a08cc38e8de32467093472a4de3835e09346e34db986a628ea38ec573025a48aa11ac233025a0b8c06886e50d261b8c34e8da51b864b1c0d78e0b1c3e1c7411a8b418dca1b843738b4106a20d545f4471d8466370c0d78e1f246603449638e0b05c636940438193018a017c37186e70e3a37f413c827f1c02038c15787988ebb1b9437086e716a230841ac8bb28e3b03441198dc3258e382c15a81af1c3e48cc70082e31b4a021c0c980bf018a017c071879904fe0a0c1408d4d24f2378a11ac52d24ce385a119d2ad260608cc0de8e010e3a4a22119c1bb01c20b8c0c980d3018a017c37286e326421d743b9877510d2215438d875b0e9236e41268235046636a472a808701f602e400a847b073a4cc26dcc1470326017c00181308ebb4c846dc875d10aa1d2407082e30326017c12682351b52021c9a74db9832603840a381cf03760b8c02f93411b7616a46dc5341832603ec098532185c609349908da8a55b4d549569340a6af0c741b052ada55a4d5670582e31b4a051c0c980d1018a) (q (ReplayFast.packedGroup 6 0x3aa42d085a302ee01bc37186e71b1e04c474e91990e2a478c27a8797251224dc5038e1324ce308407d84310eae0ddc43c83810ede073a709c08700be02e43a388690eb609341198d8b01f610c238ac6930d3a384c6e98e4b0a02065438a8e608263001c09886e50dc639cc74691e324bd363e0988e7c939b0bd40988ea90dca1b840fc85a1000e168c0378e731cf2387427a9199139a06546c780fb0862461e3ab8879251d3a3617d800705ea04c4043805f1ce613d46c78e7901f606740a59282800f0bd4098808700be3a3473e8d770902390c73c8e1d056210340ca815301721d0c3a3887910d21cbc3ee8077000e0fca746cea902620bd4043805f0dca1b8473e848107f23a743ee88690e8e02e40ca8233233209346e14e1d8dca1b848cc8dcc87f312041f8805f1c3a0e741d2924b230e3a341fc524b8dca1b8c924c09308993876240805f07e60fec20686011c393aa624482f49d3b0ac415d8e0082630bd40988b4981c2038c11942fd8c762d22119c6e50dc246646e3413182621b9417a848d0dc207e42d086e301261b94246849d089104c6119831d033e0bd4043805f02620bf47548e8f09ea365c74e80fb029649fa754c2f5046604c437286e103f211dc2d0831d0dc61b9c215842f093a2f52708c38317750bf61f88ae8826308cc15a819f05ea021c02f80b90e8a1d1c43d88690ece1e1c3ad82fd1d52384474784f51b2e03ec098814b1d393aa617e8233056a021c0cf805f01721d1c434875b05ea017c91980fb0262052c75452339d3213d46cf4ae5833e021c91942fd84660ad4043819f00be02e43a388690fba1d1443d87870ece0c7417e8e111d1a2b941f94e8d881a3a72572c767010e2b92708c31d056a067c043863b258d2b96008817a85fb3a8411982b5010e067c02f80b90e8e21a43ee874510f61e1c3b382fd254d08ce0cf82f5010e1b943718ae50126478c1198e11245a3a3424092a89c2310a493d84811c7508ce372848d01261b8c22683ad073a478c1a7805f046648b417d80b90e8e21a43ee92a91c223a369258e129c23017c1f983fb0816180470842338dca123404986e3089a0e74214805f24f64c843ee88690e8e08cc05c4ae5a5b63a34240847d15ca0244916924925f53a3696d82bd033e0bd4043805f01721d1c43487dd0eb63a349918e33267a38de71884f51b0e03ec098814b1c6d4cf699183a52643017c1f9840d1c6d3a3696d8e8d05ea067c15e808700be02e43a388690eb64c84998c05f1c2613d46c280fb0262052c70e5321857a017c05c874710d21d6c1a7924b09ea093497bc05f267e394c6c5814b0265492e1268e4a9d1b0af40cf924b010e017c05c874710d21f741d28e8d25ee0fca98bc0910dc61b9c13e81fd26a54bde2068e1c9d1b0e9402f80b90e8e21a43ee8e8ca5b70bd437286e11c763a84048922d1c464b6c574842f09ea367c8cc91ad01f60be497b8ddca5b738ec048922d1c460d3c17d819f010e017c05c874710d21f7496d8e9909ea48cc6cf52db874a4a9e953840d1d514a9e02f83f2a53b0abc15c8e00a46703ec17c92be85eb0bd4953929d1b5a39ec91993169b5b36b4043819f25b536b606d8daca5b73aac15b86e30dca478c74b84810126017c05c874310f21ce472a926b090a1c746ad529d85ea4a9c71c8093245a4a72953c2f5254e038c72a4bef8c022fba953c2f51d3e4a9c73d92db262f35dc70f52db85ea48ca953c2f51d5611f4043805f033e0af405c874510f61d9c3c392a7264638e431d831d258f0984007817aa54f0bd494ed2331c3d490631b872c9d1b18041fd471d85061c744a74d61940e381a17ac2f50dc61b948f18d609cfb1ca473e494f806e026a17ac52d05ea253c73a82c32495253e296894f1c660bd415480c11d42148c29593490342021c0fc805f0dae1b8437186e7063a1bfc5fb86310c72393c07180b90e9221543df881d06ca0d8c1c083831baa399417b8d4302be07942d18582929f0bd42968e4f018e48b41268e168e9702e43a5881f10ae19c217ac52d1d42148c29593490342021c0fc805f248238cc15b929d129e39d494380b90e8a1d2443d88550f0e1efc6bb82f4929f38cc37086e7063a1bfc4a7894d1d1a035a94ec4871ac149062969240a50f038c727524b9c2e49261268e4e85eb07e437086e705ea0dfc73a42f59c2e07c415b81a1010e1b5c18e86ff04b609841b286550c720bd2920c6e30dce0244916827d1c2e07f41258df2a457038c06d8d509bef1b8c373809104fa008c6fb4e8d9c9e38cc1a786f10dce03c40758dd5072e35666ac82a315a70a0c5694df78de21b8c373809104f209f406b81fd1b8137b600883f29bcb0a041174dd1893e035a6e0c0eb054d07e60fc81af035648aa6d6d26b1ab5365671c8d4f0a5a49ac71941f9a62e07e26c9cd8f1b2e355617e82468e9b1d3405c4d439b3a14b46cb4c219b3e11f46cb4ae5a4f611f471d45858dfe16123d8c6ff06c91c7622784488863017c0a3813085c7040409442d38c2a08aa12fc2d31bda36f2123c63b087108fe37286e10dfe14b45504233856a4d320fcc233048e07e46bb8e4283f3091c96682332646091c71382b505c636a418e92bd0326017c37286d70dc21b8c37380b90e8a21ec3b387870fd608fc72591e31c9e0bf472c863b17ee2f9c130825f086a) (ReplayFast.packedGroup 6 0x4d5c49b8d5b1cd535ee378839707f1358672a8d5d8a5a0fe238ec0950de20e5c7138dc51b2a1c726adc16126112fbe37886e70546357418e8bef1ac214b46ed8ad31ab5358637286e717662b5c1c182831a8d2fbe37286e717de39526aec6e51c4e371471c83831aaf14b452c4797800e1b943738d1b1a3e343c8d2831d0f2d35560b493089a871bc415186e50dce35446ad852d15ae352c66d8cdd809a46e266dc6f107260fe262cc27f25692fbe2968a4497cb06ac27f4b938c764ce23f5c0070dca1b8468b8d071a7a469469c82f90fd50bf618e82fc846708cc71c4b49883e01f25a0c31b0dfa1cb2574c6e10dce28ec5128353144d281e24480d6930b4b7404d49378a5a350c17c8e1e90bf28941aa8a3c8fd71bfc5c94755863614bc29486fd0c6e18bc396425b800e1b9434d86930dc61b9c68b8d271a6634f418e863b17ce469427a861317de34ba0fcce331c7611f46fe80630e8e1d2443488550fba20740fc825b1c7107e67198e3b08fa07e46d342339c761a6c3498e310c2608cc93c444d82b201e212dc4f51c620e9411983fa83f34c14716419184b6003c0f881811c2e14b470f4007940e35dc003401390aa1d52003c0070026217c6d74013800e07e437286e10dc61fac8f18a07264624dc0c88199002612342d08985249a16e46d041918dc61b948f18093000e07e434986e70d3a06442268db283231b8c37291e3012607e434986e70d3a2d040c8800700be2ba25a0c00700be4934574cda9257a36f4071848101721d1c43487dd090a360c925444da49a06460c8802f089a123428247eb8fd6281e42f80071bb11fae991885f0fd511262248d9e93fb393c713863b1cb1273617c8134930b1a4c34e8500926f495c9568e2690bf07e492d47eb800e097a224c63b1b0d08ce71d86011bf904c63ec872e8027068c0d38d9d249a36ea003c1f90dca1b8c003801301c604c4915926b250e1ca466d8e4b090e3554713863b089104c600980e301c2001c098823316923952224c07308363152098c0070026038c070922b0466390c72c8e27011a395491686ff19ba392c00980070dca1b84039841b18b1004e00981310e5235dc966824d25f504c600980070de21b9437086e30dce04c49a492cd08920c745f38be90cca3aac8cc83971bba1e5e1c18bb28893004c9a486e50dc6497c73e8e7b23c61204224475d85062b5a1fccb410eb904c600980070de21b9437086e326924b34098848108fa0fe48cc8449072e499c8f18e750e3b0e0c3ae43f98dca1b8c96441319c760244916824d1c45004e09880131aee3582009c131000e021c02f86e50dc61c641fc9323255a02e43a2887b0ece1e1c3f5885f0e3a24dc73e8e7323c639d43cb863b048e10dc009844f04ba09fc1418d5301d602b249bcae9255a1c6404386e50dc61b9c18e8be7128e060400780f701f6096c13f82830502355c4c28d93184218ec4e684f51d1d1c7642f8719010e017c09883f926464ab405c874510f61fac3a188790e72001c37286e313fa39f449b8e75012649ac242871d1aa527f642f8719010e017c09883f926464ab405c874710d21f743a2887b0f0e1d9c00386e50dc21b8c373831d17ce2fa44a381810022003c07b825b04fe0a0c14089850cbe0fea4c2cd7b1aba37e402b8dac90bf1c64043805f02620fe499192ad01721d2442a881d0e8e21a43ad8e2d10be38ec0038a070b0a273242fc3f9264638b471d8719010e017c09892ad01721d2442a881d0e8a21ec3f580070de21b943708b410eba0e5c8cc858513090fe609889fd07f21c64043805f05f602e43a48855103a1d1c434875b000e217c71193311b1d0fe609883f107f22f9418e89fc97cb1a4c34d8613000e1b9437086e30dce2f9c5f48be50cbe4aa26d6c0eb014d27f61268e0a87f31c64043805f05f602e43a388690fba04c442f8e231bfa27f41fc4d8f8b0a387a4fec0d5262d217e12681308e33067c0ca8e1d10bd04c600381f90dca1b8437186e7026239646bb8e0119b6392c6d684871aaa389c31d8be719c20c7c1258e3f0836315403a89fd0e32337c94c82ec9aab0b046fb4cdb9aee380472c86f10dca1a6c34986e30dce0fc4300861319b62f941258d5504ae18ec12c8e4f163249ac1514d559c4e0b0499a4131800e021c02f8e43033e396415e80b90e8a1d1c3a4887b10d221543b387870fd61d6c40e81311c9636b46c793231aaa389a6c7ce431cb2067c0038e011b1e161472a41319c86067c043805f1cb20af405c874710d21f740038ded2646389c098840d1ca537b672c8cdd09120fe26d6c6e50dc64b2a6b0c24d1ac1363e27a92f699bb0fc4349869b0c261b943708e431c02396472a86ff0c023372098c08700be495c05c874710d21f743a2887b0ece095c003932502612d267218c211cb12ba62448ae91692363c61089cc9b1f121c7394c218dca1b84373831d0dfe2fa25a4c4871d312ba62438e30940f017c71b49cd8dca1b8c3738e971c723aac8f1831d26063a7a4c2c007010e3aac71c8dad1d3e24de1d2824690bf067c0d08e7a8f2f1b94371809110be2612224c6e508ee1b840fc85a1000e1b8c57480930892464424b8e811d26103c535475782a6072a38ac7db086321ec3f542f581261122098cded0301001e17a8b49000e35dc4e64007800e1b9417a86e103f2)))) (q (q (ReplayFast.packedGroup 6 0x64629785290e5902ae0e68007015634cc7508e9f0dfe06440fc8e648323001c699819119ba3992055c0ab039a001c1198d5d1a7239ac0fcc0ed00ce024437186e702d233740fc8078846702ac119825b1c720c7431d91ad0635096e0558d5c847f001c68d91a5184234e2119cd5d1d5502ae0e680070de20e4c0558d331c2e393c66e82491be506466f98e4f0de21b843738e33053e0c7456f40ab8de20e4c0e680070dca1b8405582330322345c70f80670a5a1bfc4c3825b047d0646119819100c608fc6c1932b25fd08fe23e819101224a740cf80870de21b8c37386fd019a030411f816919ba0a9c13d801d00f108fe00391a51a724c0405c874910aa20742c242338322001c69e8cdd0e45064604880070dc61b9c68f80ed02d233740c881f9803a0124987827a8323001c9518d1e81571bc41c981cd000e02ac11f823303f2345c6fe8e1f0eba064461042338de20e4c0e680bf035624dc3f58cdd053e4ad20fcc1cd015608fc23e81f90466360c3f5425b80923552119c1cd08fa07e4074808d058a1b9437186e700d2035c119825b063a18ec0c88be68467121c11941f980c60734055929d033e021c49b875d1a9e037c0fc80b8847f001c37886e50dce34f471d93331d563374296829f1bf20a0456b40ab8156389a0e6d29d033e021c37886e10dc61b9c1cb81cd018a034411f8e171c9e3a846ea8063070603943458e9f0372365c96082f916722d7418e86651c66378c3cc423f839a034406286f1072e1b8c373823f03720bf413c86fd05320bdc6e192651b8d0bde13f83f90a5214bc94e819f010e1b5c38e838301ca4b0421787230c6e18bc3a18d8505ee11223a1c0630f311c8e71182491bf11c76700933f15d111261fc85290a5e1b5c37086e70e8e4b0217ec6f1072e4a7437186e7128e11246e18dc51bba35fc17c82fc88930fe40cf808707060394960842f0892018405c874910aa1efc38e863b15ca37f238ec19f1c4638ec17c9356847f1bc41cb823f1ac10c6e37286e30dce2ecc5dd852d0c763aaa0e6c6f1072e4a740cf8087000e1b9437081cd1a66385c7278ea11baa018c1c180e5063602443458e9f0e3a025424485a111921dd442a87490e4602e238ece4f1baa039404386e50dc21b8c37e80d514ca29842d086650b4633d2345cea10dc21bfc532431b9c9e37541c180071a66019c3788397058a38cc215831d011a039c503868a839b1bc41cb800706361c7411f81cd0e86343c033804901ce372c5a480071a1e012403386930d3a356c28047478c6e18bc59c8b4116b91d0e048929d033e021c00386e50dc20e0c07287431c46345c97d84890b4223243ba88550e9202e403092d509ea36123a1c0e5070602440cf80870dca1b84031875b08fa02e43a188790ede1d1c24488c90b411d1e0cf808701ca018c23e80b90e8e21a43ee800715ca341c27a92d11a5d1d6e03180e5070602440cf8087000e1b943708d3d0912168446487730eea21a442a875b0e9202e423c923301f62732464c5a301ce012403381cf027e02a424b807a839b4a740cf80870dca1b8437e80d50b42168c0e68dc31bba499c6a3806301be02e457287471afe21a427a87dd25a2374a0e6c19f010e0e0c07288c90dca1b8c0e6423f8de20e5c4868ddd047e376a486c6e50dae1b8437186e7070624343aaca59147a29943aa8a60921b1b946ab8eaa8e3b1bc41cb929d000e347c7008dc7259a39640338d5d1caa1c7402480e716921a4c34e8501000e347c02480671ab638fa38ec063033e021c6a880dd01721d1c43487dd15ca362c27a92d28dfb024437886e30dce4a5c13c431b8de20e5c16289470e3a27f4033831b011a039c503431b8de20e5c4a386e705460c6c486871d0de20e5c94e86e50dc212242d085a317dd0c6e37882a3253a1b9436b86e10dc61b9c71d8dfd1b8a018c1c18b5914b2283c51e8a6514c21564297865506361bf492049fd800e1b8c3738d3d1a36343c31d831d1c21251e37186e713fa4c9499c4937926e1d7405549378de20a8c00386e51a36389c6fe8e391b0e14b417c8cdb158e33746a5490d9b862b4c6a647bd80921d9a38ec71d1c3e14b46bd47678c3a01f2345c6e50dce2ecc3708bbf0dde3a7c2bb85bd176910ae7198e4f0de21b9c6ac4191809202ac18e80f10dca1b848cc929d033e021c2968e1f00c6064443d87450f7a10ac05c868b05a2019c18e80f10dca1b848cc819f0dc61b9c5dd9357085a24dc5d7815d25ce01ea345c06701e21b9437091990de21a4c34e839302d249ca215c6e50dc2466475286ef0d161b8c373869d08f210bc2158e9717aa107423791d31d1213a46bc84d317b9064604387670f0e31640c8475d863a4a740cf80870de21b9437186e705461d746a1828301be2b5c4868adb0a5a10bc70f80b903e24cda3aec0070dca1b9c8d2875d19fd02ae18e80f10dca1b848cc80070de21b9c34e8d1f1caa019c2968cdb128e05a466e829f1bd22b5c1428d51009202ac91d807b23261ebc6b58e471ca6134c5ec4d83809246e25f7c06316b20c7437086e710be29425acc19f010e1b943718e271a9e371406f8383039b07345308a590eea10bc5ac47978e9202e238ec0630de20e5c94e819f010e1b8c373879700ce2fbc024871d063a35846bd852d1bb60e0c0728bbb085e02e43a488550f7e) (q (ReplayFast.packedGroup 6 0x129a3bcc7f710cd04d63bc91cf02692e4e0808b4982b60482568c1471725261607580a68f1703ec09a43618f164d0c1b0494f810a2612382c6d90e09223635a92349113037496f460f80da183a27ec4fd09fd221e1d991cc910b022498c42478116091a441c6d925c52206042931e86f31b641bc487f80ae478243dc6e723d91ef603387bc90f301b45a44871810a253a434c6df15a1219636f923c800f001c8d2486180ae089242dc6d922f1216636c921890af1b9c8f3407780be01da322c6db0c89190e36d86428c831b6c320463f8db618fa29cc6dd0a7114d636e85348a631b74298417b810e05ea04dc08501350276042809c84bb022412e417d810e05f20c0c08703010fde03283f687eb01941fa4097810a025a21ac08b08690fce03283f287f701941fd417f810e05fa11dc063047504d6030813482670184099412f80c204ba219c08b086510de04584368133021404c42618112098221cc08b08711c0636c870086431b7c19045378dba14da299c6dd0a650c9e36f8326864b1b7c19243238dbe0c8a381c6d90e051c1e36c8706863701a418d485590e2218241dc87110751f8e43887e28f5721c43d5477f90e21dfa417c871105d20a644088648fe722043f9479191021e4238dc8690e351d4e43487528fd321e495d471390f21c4a3e6c8790fd11f2e3e687ca8f771f343dd47a58f9a1e923cac7cd0f291e0e3e687828ec71f343b148279052209a40ac8291029200e41488028fef20a43fb47e790521f9a423c85b108d20f642d883c8feb216c3fa47e590b61f92418c85b10611fe644687f8908322344204837911a20da3e1c7c310b120863e1882090171f0c40547d78f861f5a40fc81f10ad12ce42a84b2903b215440e480990aa20223bac8550ee91c5e43d87168fa321ec3e846ed91121bb2433c8870dd9219643f86ec90c72214376485d91061bb2343c8670d0d213e4328686909b218c34347f990ba1a1a32ec84d0cb91c86427865c89671fe425940158e42005238fc71f00291c6e38d80148e2f1c5c00a47138e2600525c9c0fb00c249623a1c1950e852d76073804925452d663609228968302448fb4ae9812247e2572c09123d12b7e02d919a888b024c22240af811a02ba223c093088d112e049844a8c971b8c325424380d6090a120c06b04810916035824484fb024413e4275812209d213bc09104ed09e6048827895a702448c2427b812209ea388c6e10e211c36370870c867f1b9c19f470b8dc21c2a387c6e10e1d139635684e48a9f1b942a745518dca15422a9c6e50aa51536372854c880b01b4202413d80d204f203dc06700f5020603380808153023405440a7811a029a056c08d015917e635585f889d71ab427544e78d5a139a271c6ad09c513a635684e88c9b1b8c326464f8dc6193a324c6e30c9101f6033807c8dab1aa436a43458dce0d121a0c6e706810cf6373833c93fb023c8b9418b811e062a0c4c08f0311063e047818e8aab1b942aa48f9800e23e24e6c15b2659261e07792a4928f01ac8b44937800e34f2486c0071a7123260038d368fe3001c69947eb800e34ba3eec0071a551f060038d1e8f7f001c68d4793800e345a3c3c0071a251dae0038d0e8ecf001c6834765800e340a3aec00719fd1d6e0038d0a8eab001c693474980d206ac0af813c8e8f173c1de4745835601a40ab92768e87021c07b817a8e471764019471d8f42216c3c946d786960a7a345c19f00c60be498d458580a20482297c5a1097a154a294d2a10ed5113640f87c088931bdc1c9442b8f861fc218dc04b0899097e43c876484b7021406f8287007e025a119d24d0d261a74119407980f2096c0da8693249a35c212dd25b00f108fe0038d228467496c0da84fe8157189c186407981564c8c12f82331cb608cc055825b1c86001c69380ed264638b473a806b0de21bbc0b48cdd00f237bc14f8049009e0a046a9831b1ce108ce215825b015601ac11f84490a5208cc737452981da05a491c444984b608fc07680ab00d61bc41c98169010201e400e806b0622187c121423f84b602ac99180070dca1b8469e9199047d10ae12d80ab264601ac71580071a3603b47198e270de21bbc0b48cdd00f20a7c024804f1a9e352c717831b88ea114c50942338466399217bc1ab01ad096e055932300d6001c37886e304b6349c73a8e431c5a39f431d80ef05ee01f40268049053e352c50f42f7800e109c693425b8de20e5c055932300d6001c37086e30dce096c6998e4f1baa38cc2158383063a01240738bbf17763a8432f87671771096e05586f1072e0c6c12d831d05ee03bc03591b287f307ec115431b8de20e5c9918e271c7637141c186e50dae1b8437186e70ea90bde37786e50dc61b9c024804f08ea2914526842d1481096e991800713fa347a05cc0b90e92215440e8580815702ac6d28da9000e342c0778249254a368a055c0ab04b6382c17b8e5a85fb013c8c942f79c86001c6938cdd049237ba12dc0ab1cea021c6e6819524be390c6e680e51c16018c15680b90e8a21ec3c38e7d000e349c03380ef084e096c03e8e2d00320bda12dc2ad000e349c0f8863b04ba09fc141825a85ef03bc03386f10dc61b9c21392a500fa007402482a704f5073603381cc84b74ad46a941cd809a01f2055c6e50dc207348cc80aa84671b8c373831d1725) (ReplayFast.packedGroup 6 0x31409680c706ea22fc16f890312120c0c3d4879d05da086c31088f092131ae49038908919f23744638027018a04f445f890306a2233c9a6c309261d4d2e43188310bd1112637b844902be0e5a99ac8470c812376463933511b94d1e00c802904554cd61a788bf06b238ec48448dd91ba231c45f82df26694d161819341a67a1b3299ac5570126024499a88b71be6193447e53358dee4cc6046809105454c3604980910c9937ce36f930c91bb4cd446e88e291d71ad49a048dda662486446388eb117e04b435a82df0dbe024c04888dd119e12ac2ad835106061ea43d98235105245ac2df86331be523ae0628027118e04f409688eb03b216f499c8573117e1ad416f890906b2488c8fed1fd112123ae99888c7117e486435a82df0dbe23ac46e855909561424367886d0f3a1ff411a882924fa135c2df85e3041e0efc2fc88f0a6830c0c99fc6cb267b1cac43b53398b1a16f299bc5770a654cd6049808f266712f42a953318226231c16c88bf264b1ad4990d2eb05dd4c7601b8077263a21c298fc85511214c6e1a5839aa4b7496c26b53198dee0e6a98bc82d105219ec2f5530f8d821b52986c65504b221f497a8320a613082410586a6a60b07ec120443988f20e941fd871508713abe06f80e51d5d4c0e0d9833903114c0635b8702a5f706bc06b52f783fa09d2445c88b10d546068c086cc860f01a418352e98b8617ba973d2c101ae023c8ef52e386264b7e36092da82630e9423c840d02620fca96ecf8702963dc296dc30b0da90c1e036850285ff0bfc33c8306a5a70ab4158900aa5a314b4219474185061d02966c057024d1d0604b874126294b2e31d8434a593067407d817aa58f43b488680e308fa4a0a6adc0451ab54b0604882c101ad4af632591e2a577134c28d4751881e134c03b875102354ad63e38386a507018494152ad80b617dc11552a981ea4a9e0ce8d070ed205ea952c34b01460a8a951c2ab03d60a0412e52a181aa030c120801d00f90fbe24583ee8267065c9618132a53b06cc19c929785820dd2947c34f04ae0cf2944d1fb0f914a1e1ac86cf22ee484a93fc23721dd49ee2e085ea912b209c44a52798ad61be293bc56b09c504ae0818188824b04ac00d8124a4e70efc26b5267896e1eba932c2c106f9497e25b84e287df0ecc20243e787ce007c1f7525d85ae1e94176525b9006219a92cc5770ab216ba92bc567096e139274ec6511d3949063fe882d0bd21a0426b523d896e13a2192c353064948ee2e692398882192291ac3e109d148ce1ee922d896a139a915c2d706aa0c0a914c863108e190a90cc4b509c947e61f085f8a3ef110471951ed8f6a47a68fd9280a3cf09ac1a151e18b9a19228e6c34f067d46e62b484410a9946ce41185aca35b15dc29a51a5900621d436547ff90221ffc26c519b8d621b2a8c9c86d0d9546162e885cf006545e625b854ca2e712f42a7516986921be2740c55b1d0145969458386a2c70cb437c4eab84d6192a754c6ed0ce61b2a752c5950e1d3a86135833c864f0b641934e9f83fa09da74ec08b01123a2274cc6cb1d2f21bc4224e939afa1b2a747c81110de1b2a746c489094a035a744c5c30c853a0625585369cfb0b0419c925c9cf7023407480d69cf3006c1124e758ad2154a6e1c1c91b86025a739c055015139c602b822a9bd303c46f44e6f835e03c45034e6ba56e1ce2732c5d30c91398606f84530082026a72dc0df08a601044a74131826201da72cce55225e103c8954e55881610348964e53809202a2727c0210315392e2c98e47897a1532721c1b10212062271fc54713f938ee362870c9c73025c6e181ca9c6f068c17c812e9c6712f42b285870a9938c60ba813c9c5f040c716c1a9031138ae0c4818d021e1532391c5db0e45389e2ee86a69c4703440ee43b5876e0ed43534583903a160a70fc4870809387621380809c2f12d42714e1390aa20442984e1180d206dc06b4e0b8d8a16343874e0180ee37f698e80989bf3015c5c94df7837204f26f9c64f11f90bde03482f68d171e24962868a9bdf0adc96c4ded81aa129a6f4c5b903c5378e0dd83749bbb0c740cf817a9bb74a7c9864dd986d2035a6eac1cb0eea1c7a6e9c5d30c9d373625a87ae9b8f0e7c1f94dc5839602646e1c73b0ee136ee1d883ec9b5f17343274dad8ea61cf26d4d1650906458a6d1c34d2351342e072803d1a15368616c83209b3f49f490783209b3b03bc0e64d9781de46d26cac56f09c9342e1418d0a9b274adc6994d8f806208aa6c5c2ed0f3a1f1c1c24d87a5fa36168e7871e9b07121c2534d7f853a1be26bdc0eb1af311c40544d7180620faa6b5d2e925f9358602480e7236935763f4928e9ab7134c08d4d5983fe08926abd2fd267605f262ccc590e9d3556009871e9aa704fc0ee4d51863e1cb26a7c56f0df135368e1822c9a970eac2024d478ff21e6a6a1cd3906ed34f61c7830a9a731b143854d37820204f2699c19d01f64bf2697c03d012d34ae1d5841707d9349e8e385ee9a4717dc1f64d1f901a14c268dc3810619345e20b860e8d0f0c0439586869a270eac1f64d0f80a22612685c0970e820972683d2c525f9340e3768cff8f960e1a1d8c3b1075e1a9a67ac6c519b716343854c59a56e4bf2610c30117df1e9c3cd4bd98aba20a25dfc1631777012c9514bb390ce209c2d64baf81e2))) (q (ReplayFast.packedGroup 6 0x406c06580bd00ba00841a5818903c609347f58f7d203e3f8c01b82bb1111245e06580bd00d601a402e80211ffe3f5c8038f7901c64b4c23c8037122e09fc1a5894f0312078c0ce8ffd832e417248bc06b2016401c066802304ea19347fe82830c76245a7f0c0cb017a01ac034805d06920d1c0f1901b1fd23ffc7eb90071ef203840cb92d3011611e401b894f11120a0c7f083331ff9406e80d824d203d406e811824d2035408e30082bb0902033401183a5063a18ac31d8277049a4032807c40727f6033c06680bd00da01ac0119149204a35b480084a70816113c811846108da409c37c902b08f20e9415d8601063a18ac31d900f04fa0d2413b5149a822101c9fd80cf019a032c05e806d00d6008c8a48e67229e43dc8a3840b094e450c227915108c211b437c8481057618048a683a51bd20c741a3862b0c7609f488a514980da101c9fd8687019e032c05e8513081a141c2078e5f2292260489f84a708c211b49fe8de90a5e4e2c717541180d2504428a9057028e426aa08c68700d601a403381731162144c87b824d2249348e01280171a454ef69dc93bca81f008400b8128a76717dc9d9540d8d561be2a05c1471fbd502619b82e8a80f12d491ac56f2469501635887008e4b1c941fd540386a6488aa00c021002e04829ffc3a508654a160ce92849c9f032c72753fd8d8a4f729fdc0cf0196019c37086e50b4224329fcc86d27ef1e7417653f5843649f29f5c21d0cb217c26d6c0991b5a046a9e7c06900ce4f3a9f4c72f0fb20fca9ebd3eb0496362e12690c692ff045c26e497b85ae362a4bbc61b12c52576036806b00ce3cc4493d0ad049e43a2343c3070d824fa49eb862112ba4fd436093d50c3612a4903834f27ba1654493897f12f625dc35d85c105ae1b7434353f58d82262603680690a012576360806d00d2140436093d527ae188430d8989125625744c549898d824f54313861b27ae1884283891f12c625762ca84a9002e008c1158627098e01ac012801707da2574283898904360f1c855495d8d76257c4ae82d70436170436e8d4705d94f5e9fa93f70c364f5c28393dd12fd4fde2fd823727ae141c9ee8926a7eb186c31393b6a7e709241258f4aa7e3429417653e980d6019c00b80230c4208ac9f493ef9e6a4fae858824f21d94fa600b80230c4208ac9f4824b27d54fa603393e91e454fb603680671ede18047b353d5819e032c036806927aa16829f5c06b00ce3cd400b80230c423d2c11582491e454fa612680170046188411590c6a7cf09340a88ff4a7cb3ba40a28ecca7c71b049ee53e180d601a40338f35209a051c84653df80d601a403393df1dca05447eb53df80d6019c0a581451d914f76036806927b712d428053d992fe08dc49353d7925608dc4c553d5897a14029e6d3cd00d2019c9e9cf5702923baa9e7cfdb279e3b3c034806727a3050477553cf80d23f6c9e6c0671e153f6e9e68147029a3f6a9e6cfed028640ea09ac13504754f2e06580bd03bd4f261aa8859070a4f1e3e58896a78b0dac9e1c347072d4e3e9c7889ca783242494053bf80ea3c2a9dec06b00ce3cac872824f21514eee0a3889ca773093412590bea76f247c11b8962a76b00ec2058880a767005c011822aa7630d2419f53af873e10241f953ad8092039c03d53ab803e0094015803122de139a8e5d1cb08094ea61d684448e8303dc0be473f8562037c96c45478a8e48c218ec4350cda207c3f74005863a0a0c002817b0006003c3a040058eda4abc3c6873f110a001404b47b1834e0af43d8474185561d023c5c19d0f154b3e03081a5259d4e9e1c7839106794e9607480a6a74712fc1dd86a6a74315248d54e4b8ad210ec725539f833a03ec0a08d56a73b039c03e4637811618ec0f8863704ba1e3c3e1866c8c6f0b3c31b866ca7370f9402b85f8a73307149cbd1650da1480e2e986790cee3994325842904ae14c49018320a72b218c423863ea72721043cd5391936e045c546538f822e23629c6c86d105a17a29c5c6e7068e1be29c4c6c30e154df632b937ca70f012c03f53858d060bc29c1c3c72703170c2f453518cee19e49a8537f897a15341f78504a6fb0f142f4537b835a4b029bcc44108e94dde2e086570bd2115c3fb8832a6eb17349b9c2650c954dc62ac85770a614dbe1aa8386a29701540574dd3812602446e95145a28a3d64205914aa6db3cac878840b21e54dae87190f50c7643ea9b4c51324494d9e361870ca6cb0d3c3864fbb850e3eea9b1c3a5252122de43686cc909f213c40184d6845308a445b535f85de46d63d288770d9522de47e88b6a17b023400c8091005208ac15250b38bd6429641887a091fb0d2c99848c785ae0bba114c229118d23c62b592188c6f207c9674229a6be08a4014827f0032089410a80c700524ac405d801901224294859824d1e2a188c03e4229a6be23c413f8029003208a432c8091012619340638029256202ec00c82172172429485e88fd0c6e17ac41a8795052209348da8f14a6c30d641bc535f84b24c3447e535d83b20c429add1c524f94d66436879d24f94d5e2e185eaa6ab142c9a9c4ab09b1345e35484b524321b0491685010dde345a46ec093011e159c46e535189b24d3e17789098f4a201246ec4b70aa5233e46788dd004e031409e8909261e240a484c3091205233e46788dd118e) (q (ReplayFast.packedGroup 6 0x101c06780bd004a005c79e4917813a102c035891727664ef2818c1971ecf03d497e4ebb834a4bf248bd0f1049a447a04ecebb122e02727a9c4612322495c1f44f3d894e23c41f44917a766245a77fc0bd002e11bc0544ebb9d760272778c5b9060d3af60ec938e9d7701b40358e591d7609348824ebb80da01ac2078eba9c9f0d4c392495d88e21be248bc91700da346c4ae4c5981ea341a4c0c11300d2019c44447eb81c2072a04ec06700da004404e8f528ef702240f8871686cb00f4130c0dd0131027603680671ece019c03680691de2101c06580bd004a005c0a28981098e141c269850d1ec20fa4727809d0ada078c0ef830913190276033806d1a5a1fac37c806700da01a477880f500d63cc40658021072240c497e87590ebe4b84226877b013a3bfc0c4902b062e0ccc7ae8f3d05720be41b281f104c208ec32f8f68813b019c03680691de203d497e87590e76009400b83e9089e02742378ebc813b00f4954809d062e09fc1a6498180ce01b40348ef1028a044c4c08c591d7a02f400b80a920162362727c06700da01a477881450226222262cc06700da01a477880f51c9e3bfc0ce8c5920b92606036806924ae140c2c3868712f325e42898980a0bb00f408d50338ea61da2815c0cb004240aa818c06700da01a477880cb0042068c0ce8f5d1dfe40ae196818881fb009400b856b01f936b601e80dd1b59409e35084e8a04715bc275501f855a0acc79c501b850e026a80bc8730da1403e2c088210ec1401e43b86d09fc709648b54f518f4a0bca7a6c6a51e6f1a642824f299e1e3d4c207913e9e1f10342048f5080230044786c573060d3abe91082ee83eb1be41c885bc80230044757840d081601ac0fa89908bfb414c126904c83eb07d40088eaf081a01ac0118f0d21da17f412590c69e1b07d40088eaf081a01ac0118f0d0bfa093c8584f0d849a004276dc659043a0bcc759d0a50be13abe008806d1d5e01ac8828eb3049a3962759c06d1d5e07d4008806b220a008c2fe824b21b53abe008840f03ea3abc036806b1d663aee12690fe9d67008c2fe89169d5f01b403580231cb243a42fe8d1b8496430a48bc24d12b9226e12b916a8e4b222c61840fd8ada0fa2008c917060e01b4035806900ce16e40088f531e563d5c0b993cd0b1a4c3c45988b10d6230c4286886b114e45d480c87010c0222ba008c91703ea0c1c07e8edb0e4a01b4033801111363f8c75e84091d75226e035806700463f8c75985fd1d6e092475840118e4a101c2dc806d00d601a4033805d004a005c011808500223cc47728f070812065c06e8f2f1e523cdc1f585fd056212043108f13050e346c3cc40118e4a01b403380230022226c2fe8f1f11eb09247a3489b880e005c01283eb004617f430a88f500ce18047a682491e4900462dc806d00ce004444d8f610c023d9244dc06d00ce102444d8f46802316e4036806700223d142048f4680230254042806d00d2019c02e82ad1d5e226c7b08eef1e1a3d940a4819709024a0c3f3801107f5226e03380951d5e01b40348023081201047788f0f0292065c71c827f050e218478f47258b7201b4035806900ce01747b38ef31e6a3c440cb8fe31d7e021406e889b1ec60e7c7a593ed1ede0ab424087249137019c0358f35004617f444d8f229fc702f400b80a89fc312d493b4edb893a245a76ad2eb118d37966f287be9d87156c9a94e55a36a4a024c8d101049a395248bc1f5122e503a4c5c56f1c2d24ae33c82ee922f03f4343898d27fa2644618892b115721b43ce88c6911305b444e41f583ea019c03690071da907d60fa840d0816101c4448fe100ce1d9448b488983ea1034819806700d216e47ef8fef02da4eea0fac0671db622ac3438ed9081207d44448ed2915703f40338edb1156262c03480670b7205b24c5c06700d63b2403680691dba18044c586c70c261a8428048ab80ce3f8c2048ed303ea2224455851913192226033840700ba009400b858711e216e48c88d2307d23b1476b8ec7089e11bc727808b08f23ab44448ec29fc7019c76c41f580ce01ac76482bb1db907ce0fa81f30ff1266636587f910d51f9e3ef92d7239e4b6400592fc81fb168c07e86870fce3f8c289901b133224e417982370f421e041294fe38fce03f40338f2300d63cd400b802304564fb430a88f49c37170c32885ea911300fc4444d478d421a5428047e781fa1a1c3f38d470a26141c4c04d4780d6019c79a889b84923d2a3f3c407019e02f425386870ade385c1df88ff0a261b4420987e710e903f680b840d01fa1b44436879d1136083c179489b80d64f5a099c5c10bd103f680b840d08163f8c807868700d6008c099899901fa457c9eb85fd8bee39c2099c06b0046185473893d681fb1204343889b081a102c20380cf017a01ac30085fd0bfe4404253846121da441c15880fd11624f2c9f040fd80d643b40718069209a386c02e813f02ca42340cb8133258e0b5c07e8d4705dd405e343901700da01ac882824d225d406e28985071302406636393dca02f144c47f4feb8f3a0bca7f1cfe31fd5402e2b79218a00f4064035824d20093fae035806d200a093480c4fe3880e4fec205840d122e3f8601280170d5a1aac1f68d72922f033c05e84a700d6245c801824d202d245e227846108de11b437c8fe1122e40c47f0808b08f2) (ReplayFast.packedGroup 6 0x50fe35b865f0c8a51ac423834f287d51ae25586db0b8a1adc32288451092215440a82d528d63a02a3cc1b10212062aa3bc5091d255066365886d0f3a1ff4a0c5475a7f21b42a39c79f118d51c636c9430a8df1ac49ddd3bb108951b643686d0925720a442e886d23f624ac366546b82ee4ec2a34d18928b5519e36084faa8cb1e6c1765463822e26faa30c5c52451513e248944e9fd73fac436545f953a12ac9b8881110de30c455d545d8d421a5427d545b89564dc2900d2012335512e25593710d62512aa2cc03305ce515e26086a6a84f135ca138aa6a8ab045c4d554538dce1a9ca28c3350e1d513e2a5826706921b9c23282a7289e1aac3fd544fa492513600f822aa897480436654498e1e1a2437c54478692098c049849124920094017944708c61b9c8ec8691093e37649d854478672062c0d48396a88b0ff48c3520f8d521be2193c327241e49f22a5c5690a9645caa1bd4370c89222e44586ca8c8b171432f8644a88707f42fc54418f4a0bba455c8ab0d9d50fe4498702a87b4594367543b844617e2a1cc86f186150de42a8844a86b06a406b543380b60a9aa18c82910da30c2a17c41b0a0548a636d92289d2f3a5c912542d9d2e45c2a15c5070a1229d2a14c5070a1231a2a13c5070a1231c2a12c6b12305508e36086a691a30044468541384560a9a2a5d4131c86152c21e849909f9508610182bf04f9507e0688188a83b040c094488d86a22232a09c54b0ad210ec372809306921be4a09849f2835504e3449412a837098c0c280d6a82f1b6c3289416a7334e643da541989b21a1417754178b8648a2a0ac6d90d623a4aa09c06900da1412a08cd7d0da1503e0d88504a7c30c34733539990de466a18ec47d063900161578004a707145c9cc52878d724a1a71cc0dd1c7138c60dc8e30911b1b7c4464ad181c22b4239fc0850e7d4dde1e293768eaf03843ab4d0b8556342a88fc651223d4de607b905ca03700fc80d53558ab64d52974c65127054a9e2b49378a35b03ec9534e378ab246b2442c2b51109091e23e8246910300dc4404de9840a090a6dec1b51c6d22660da889883cf23c40f34db58ca24ba26d9c35510b1369e07580a89af306bc6f447bd81d235e2073c0e70f7921c606d887090af0d1c42b4da5810e1b8c372808b1b6a478c6d980891b4e4c8c6d28dbd0d361a4c9f053fd8dce1b8c06680cb004a1b9406792490dc20dfc03c4547836a151a9cec049273938fe0da8e3e9af701446bd4ad3857e2b4a9fdc6810a6d4fb60438089064d3d267a48f21049a43127a4c24904963d229f0c6010c2623da9e6c69906794f2e10e8292a77b044c17953bb90de1b320fdc1fb25614ece10b865924f54e36016801b04554d4e080801b005e4b4e1f6900b07d54b1e0fd824287ef0e7c1fb52a981d602b28c3c6c5097a165427d51498b2a45ca89fc057025140ae2ad902aa23f0f24974502b8ac629ea79ec9b1135a14344de4f0f8ad613922a3c10f0a8d394e0738e529dff012c080815902453bf65098a1b07922852778c07514113bbe25b854e825706d40954eeb8d4e0ec475ec5d700653ae61bf837d068e477a5a0c2031681346e36284fa924f249c1268d1a95a306740a3918715a138de24685490b41370e2ec843f0c9135ae10a821b1435348e00f8120932306dc1be498d84d60a7a4c0c04f084a01ea4bcd1d903b917f632b85e888b31acc2e0938d0d9909862b08458813b0b5c396405d8b821b34436882d046a1ba42f4401180d601a4008809d00ba098420685fc84c301a403381131de610247778261060e01a40338ef3022616e40b68ee1029e227248bc56f09d123262ad84ab09ad22a608988f0913315240c547fb88c61be211cc19704711dee11285f885c3072c0cb80f51ad507ce06e8dc281fb02140458fb680bb1dec00880fd028602742058039081a03d4089806b00d2019c02e891702da226478688c911e216342c388a7116622a425586d90ab6135c3fd880d0a6214cc23c83a5033a4bf43ac8761253e1c5c3f083fb0d6e17240f987f9211a0b843a149179de21dea464c09d081a01ac444d10b049a44ca3bdc0fd013a102c206806b1322027407e840d080e033c05e84a70022044c236921900d6348c9eb41e780d201b428180cf0196079a130c407019e032c0368069004a005c281826107d2079e92b93fd0b4103f600880fd0226079c7788407019e02f42538261a0161a1c4bc85070a1a26320f3c145130103f607e80670022044c03481e7111108e6072928283cf019c0358f350472079c1c78f5f05f222ea0f3c0bd1de2079a07ec0670022032c05e813f02823c4407e82611de20792130c113279616ec2758ebc81fb019c00881411e2204fc06580bd03be101c008823900ce05047888d35119203f413083910df109860338011027e050478880cb017a077211cc01100ce08e41308143028a3d5a130c09d00d2019c775840d20ad08e60338917013a08e47878f56847300440338069122e3bac07a806b1e56348411f809d1dfe3ae401e8f3d089e11842368f5508f20e9413087591c6e08e47a7819d1dfa40ac37c426180d6019c79580cd00ba008c218873b0ef610d479d862b04ee09fc04d80df1e8108e648b8067002201a47b38eea825f00f404280f5032e098406e873d0e724b1438d87e9047204ba79ec0110226))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c54194cd29f62a14a82c485088e540e1dc9466a9f7158c53f86b12983158c509821d0b861bac8c1445d84c2117454a86d91522285432a842910c6211ca798a8f2982185454654c19522195436c885d105e170c10e85eaa8630b5c8f8445d84c211745418abd143e196c36c94c1155e1884a188abaa983196ca6054ef90ba20bc2f785c10c362ad222ec26108ba535e3bd94d89dfb2ae455586b328ed117613094cd0852535c77e86db1a36218c423842929de11745598ab1299f53cca6754ef8db6346c431884708522a1454394f30c362a0277ecd1b1426286c77e94eea9af535ca7d550183b216f2a7fca7f145653f610e94f585ae0bb2a6bc6db1a36218c42394f508ba2acca7994d7155953d636d8d1b10ba20bc37687a514fe0874a7a941109a636d2a7dcd1b14363bf422c94d7143911761e4865310ce2174a0b87f7105e1174142911e9ea33d4437654f990c6211ca7954f78c36189c63254f5843a0bcaa4ac65129291dee018801f0ef553ce2e2865f0c7d53c61e494ef8b861b6ca75c85d105e17f292ed25d0dd9533e30d8aaca9831b6410e83c923912c0ea6086590cae2c0aa60cb290cb6325aa4ac6550ca62bfa3bdc3bb075a1deaa0dc5f90c460fa2130c2610aae506c8b486890e15506ea67843d04c2155ca4a86e70692483c3758093283653bc54a8a931522236435894c129d62a32a77c5570dd6157c3738349241e024c24e88e7154e2aa455594c10d622a8ca75c29f0b86083c8c1541ba99e10ec13085570126127ca7588d9283553b6008891ea9d709842af94cf0126155c24f843b093a239ca0dd41b22e553a6a708a790ac22a2aa70c5630abe29f2a67c349299e5382a69c0530151533ea6682610852095ca678a9114f2158454594d30d562a342e18e89108a20bc9be84a114d1533e2b1855f299e29f2a6dc2d729b5539e1aa8d02a9cb4294178542d906620d43d28803285a0bc2a71c3c90bf950662848a30a79b14249a842618692152c13094e0a6a34d44a0c4f379e6e13ec1be93cca9c30a7c15194df80a6369aa39c35528e5514e32f944ea85b1a1426d54278ca6194464553698ca6194464c4d1b8ca6194453f45418cbe4e52130c54b1a361aac13091690a821aac242844707761b14a2942618a96346c31082610d56534c12b8615152210a49b48c7f28c233029b4c42926d2518454753698852320463b8c7b0c8a188c4228c3510de4da2130d42d1576152c68d942d0d56534c1a48a83154e142455e86b10d9621b43ce87f30ffa10a43118aa714e60f0c1309427012a1a1415394db841e0bb2a16cd1b0d56534c2a594db285953762e28a70a9b71854214825729ba095c214861529b550b612b84290c2a188ca168a84a9bb518455b54db8ca61b6ca308ab9154a1ac4a3b542d950e29f4540942d14cd534e2b29168a92b13140c3854ea893086c93d4d1b9a36525454882570852505a68dd4950692346ca2482570a9610a4a0b8a8307922af436c94d2a92b2abc1a482670a9629fc32986db0852219c3fb848508b6111c04a9494a8931b9c1b594490e1e150c34c8856a9b3121422354d7897a50daa69c65710ce1fdc22e8095054e083c8e44d1b8a965334a6984bd1a35535632b8458a9a712f4131854b299a13ec28186990d1226449d8854322d1534630e8aaca8c3194ca3054cf8aca45a4347868909f553361d9848b088d33fe67f8896a81f4f343874f37a81e06cc0db8f3723bd503e19e83410d32503aa65c4ab116d53261a486e7053e0a8c248846b1afe4924348802f06860cf40d9818aa9835304110829ea98f1b6ca62c5c30ca2530e8e385eaa7f30b5c9fc454b8a960d2423282a2a98300cc05282a2a72b1b6c2e18651272952fe3dd94bda7da23127cac087010a23dc4a386011f2952ee2e594b98d8e1a9aa5bc56f08c2121427184b9096e49228b4c6e722d152d63a28502a9531b84a54549f8ade12d4a4f54b39fd61b2aa58c56f07c2138aa57c0d306f952b633b9212a95716bc8f986caa94f024ca5384e2a9531b1435354a7875a00cc08184e4a94b0d2c90754a3908a20bc9c04e2f9c5e16f2a50c4b70ade527e23084e2a93b0d44a1e549b802225a2a4cc01112cd525e1aa943ca92b5134153549381a604f28d9c80f23655246077807ca85b50b4322548f82260bbaa46c2d705e1522e08b82eea40300949005489897e00caa42cce50a1a187462d4e898ca23a22a41c68505d9513e35c83550e05480606792488a97152ca279200a86f1b1c27d53498d8e184a45bc6db0b8a1acc11a88b6a403095c21493492402505c5469349290648042148257282e2a642558ab314920b64a1b8aad0c3a186c5378ab10a1a466c436880f28b6127455154378db6171435b9436a4032a449a49483153a10a4a428abb24022af2a43c353186247fc6d05201893a1264553947d2402516aa42c4ab0dba186c3138a73155e2af45268ab504360f1c16c85c10d6e49bc2f65299a5324a029fdc87d245220349fd54818d86184a9a4c6ab2842478c227827f0c46520406080d101aa0aa4160818d249200bc00f83bb075a04a403e85f905320a5c23186f90eb61d9448692d50f821d7497993490e3200f44a75481a90209f2a41d48104fa0b043885481806251fe2489248a87350e4448547d8a12143462f547b826e00caa35d2110e05) (q (ReplayFast.packedGroup 6 0x2742a08b1f194a32f465d8c11195a15dc2ac94690d621c141aa8b80a8d319542a58b0a963f2c7ca348ca919661564a4254698ca2517ca3494858436531aa34c55d0ab231daa2fcc75194632ac2b09470a8b7194436d86b30d9a21b4421882929e6156465a4b1f994a32f465d8cad18f2156458f4e978ca23a5ca795263a9e6498c58a54438dee062c8ef543fa402024c3888371282f0dcc6e8518986d61c422a0cd390a8104be031812e99a3471c9c04ccda562184a2a0c09d2a2a3344310809d0a8210a4a0b8abd0db233345538a9d143e2abca2d86592311505e04e8cd10d52478c8b4928f2a06112a668ccd1013a545279bc5d12885334604e85410852334479b4ccd8ab6157c6664f378a822af2668d45f154d266628383c709ad15062a0809d13321884a8a8429282e33442e186511ad654442f5855f1056545c79b4cd1aa3a3342a0bc6db15462acc54c8a1b0abe51a24ccc5410d5202744cc9168a51f155c2a54541813a54542a04f37942e135454c4cd1956613545114ccb905e1f22393c05b07d9150604e85410e4e544a649d46f29e51c9e2a086ab013a1c9c9c58999890a155c2a582f48e4f150436d809d08521c9c4cc8c93199e156c2a58c910ca6185443e950d19d5324e04e855f0a96320e24282f4962b197c35b87009333027458a9523162a0d2404e91e30852152c17a844b01aa0ee430a86231906266432994150a1a317479b943e933312ac1a48c8d287e197c4cc88b69907320c58fc65328e12c561a4809d0852157c284944b0a96112c1dd83ad0c2a17e4107951f233621b44218c8728ea197c322899986f20b5494747278a821b6c04e951d0a96188c3938ca118e6338c67786530786141c3b6c4ab24b51c9e04e951d0a96112c1d683bb0bf2083c31186db0eda324c63186530a1a1c9a3b6c54b013a142436d844b07760eb42fc820f0eda194c393476da8ea0b5c5be476385ae2662396c3c924811506a90809d08521db42a0855b0db61cb4a67865110fa2034a2d8aa88e5b12ac2ad86db0d62512c58a86510b861d8c42e94150e5a134c4178cd0962b1b6c590865510fa505442094f32909150658f86eb0abe333c58a854119952c7e54f86db0d622c7c32885c30ec62174a0a84cb105e21542698cd185d636d258fcb171996195428494148edb10a458f8abf0956547436d8317156619449ca94170ec6217443e82b7022a21bc40685311d02120c0d0817b0eda207ca7d8670963f547436d8cd119c6336458f85090ca208743935521813a1214a9082f4aa4b156c2af8a96aa4354842a595238ab62a5aa90c55f0a95547e32994149e6f095c79b551d8ab6157c668551b822e4d42a8cc5092821545e406945aaa2b121424e82f4aa271dec2429248aa1f14245ca54cf8db633a45958cd728d31954a3447638db61d8a26ed34f09b911762af8a3084c34524196870e813b0274130856908b950962e086b32305458e16b86bb0ff1117637387110e161a5c34491630a9d098604e826108ba50943118a69152a285454886550c422a4ca67849d1515533e21486b10a261b2c436884329e61854547542588ba09842149425152a28545488a8d0caa08742e1861b0bd6543c547542588ba2a44130845d142a195454a8a8d1526150610e942489932c2c2a08b0c88bb027424e8261013a11742b486ab271610a42648a5b14c22994507855f0db61954431884729e63bf630a8a5e89931174310826108ba188c21484c91dfa1bac2af8a6d15522a9c28686b10d9621b442194f30c2a2a9277ed4cf1dfa542628694ef8a1229b2a67c6d908522aec510865510c6211ca798615156d3bf635886cb10ee1f2c436879d0db23a4c77e8655146e0d54a7a828907093bf635886cb10ee1f2c43587a722ea21b43ce8a1f116a286450582d706aa5424a4b44c994462aac55f8abd0abe1b6c32a86151df9117604e849d08ba09842648aaf154e2af450f8abb0abe1b6410e865929de0f1c3138a72899311741308429299e10a4264821d09aa157c5548aab2a23170c328861b0bd62a94a87c82b2a1b2104a79550b822e26b2264c6510db6288c50c855f272a218c32f883125d21322a67c6db15462ac45598a1b0abe19544318847299d5426a27830305de0e140e294ff8cce199407a823888bb0274130845d093a53fc55753f9a7f21b3aa7fcaa7157a287c2af85090db21964a0844d5843a531a264ca110c3a287222ec09d04c2127422e85c30db613542848aab143228c4358821d05ae53d43d0879b10621fe42648db489ab194436d94110abe2aac50c86b1043a1b2c436882d0f3a36d426a82f288bb1b6c5518ab31436157c22e47638ca224aa0aac8050ec60552a78c6a50689535e36383fd09f51176358865528ed0276130845d2712535c04e8a79142a2a445478a2d151a194c10e85c5298342cca7a409d84c211749c4809d1506287c55a8a3716062abc1e4821d0b820b5c9f885ee813b4e2404e949529e25304a828a84a9e3541455854c18ac653c204ed495013a53fc2b194c10d662a02a7fd4950db62174a7891fb29fe284a04ec6db14fe2ab451985630b8a1aec16b885d013a3a4c8fd84cb05dd541e2b1865329e1541635e870aa9f71acc366445d84c2535c130845d29f62854546821d152a2a4437594cd284a541454954258b865092a7dd4d70ac6) (ReplayFast.packedGroup 6 0x5606ac08294ab2b4f1c3814cff86aa33fca275593ab26156c2ae8c7eab2732a42b18c88ab230f1c62054e587925392a96c3710e1953961e38c369d7b0b5c75e4db5843a53946da5493aac2524a75ecebd09c9533e36d855d2a593af6089920c8bab533c2f545af8d8e1a9c2ea8ebc8a670f5427444c990da21ac4079175099214ca1cac86b10ea45d441392230b5e0d3c0de839491171ac44455017a02e17aa9f8d3f11b69563e16b86b910a92cce32c865116655636284855f2821405e4189016ab0b167438554a3a94656123b1c6b50ec5347e68f882aa9170b5ca45558b8286414aac4cdb32b0f4844a7a55858b861902ac1c7050cf248329abc21b26ad334636d8cd0ab031e5441a557f8a0e0f1c4645357a9ea42949ab557d8dba1b6c58d557b843a55e69f89356aaef1b7436d8cd4a66b218c2e19334aaeb4a241775573846e1812ab8d0b305d955be2168456aadb03b404054958d7a4b6a581d4951605447e36d91c7223d55ae028812689bb045c26e55698a2a3132ab3c0d3094d55961a79206aac712fca5451b38ab246cc2985561891a0bd29aac6852a454d3e08b934f26a9557e2b99504a4cb477c932833eaabb1b6436d8cf8aab720a44478706aab31234223555790e620f430255558ae61c2aaa9c2d72419546e288951a900312ac21687f58a0e0f0c26b84570fea20028d2c6b52349554628683c3234b46944644c7da3ea1b2a587cc7d0cb6194c5874c7d98fa195457c517b895645eaaa7c01d00620fa299bc67724b53aa661a85611889338636d8ce0991f3aa43d282ed0cfe19e47494b2389564cda57ecb230ca6195457e4b23991e196c5915547aa8e27a2aa6c5090a1a14444f1554b8d6a1acc5c15549a3c613eaaa3c50b0a1e318265accb50a26313aaa2cb9b0a0e2db2aa1c2d70d6a0c02aa0c745234554f6a9e8c0eaa7f0b341c2553d8a262fea4fccb7f0a1a2d924f4ca0313d2141c4fc48a38022228aa9dd533067954e619f8341012254caa9bc08f01220d02a9ac4b5295154ce17282e70065524e8f182f529261412a98c34f0e1d54be36e86db19bd3aa643b8ea8a8ff51fc23a5269823649a40e5552d90fa20348bd552b875a111aa94c6b126bd327e35586e705ca17443534b35966a194c32a8b06966b2cd432d8c9eaa4f549c32986551609549e599865b1939548625486852a41548e10a82ecaa43523c274551f841e4bb2a8ed1c30449338636c86dd19c1545e10a94f4aa271ad4749476d8dba1db2775c6e700660b947755511875a112aa33c4b528cd54366189503a30621b434193f6a99f19e49f84feb9fd61b42a64c6f709c54ef69de9256a93f429493d54858cb2521292fcaaf0cb2287a667c56724bd3246667855d0ab23242667cccf0ac232229c2d1fb27090e56188839497232e4460f835519c5521610e925c8baf175c35354698ade138aa2fcaa90ab22a7aa2dd1df067e0b0413b52018d5a15bc9c551cda4024734641544794b2156452d543f8d460cf29fdc567096e138c92b93bb875a4e5602c83eaa687044c463528f8d621acc55c5201a39a480290fc6510caa286a900c09d096e159c2a78485088e00c4012801f294d4736a4f809c9e6f4fe45194e99950a158455445418a82231a657c3550d9e525c43585a722ea2162653caa30ac229fa652c11324ad328e35a8d9a9927296c5ecc56114a9150608984e489ab2aac2b08a868993488c0bb91cc813b150454884d50c422f6464984d50a82027430d84c898eb0b348b644c9890a50fc36d8429152a127442884c90caa21f442094f3151d2f6664984d50d524a3c8b4454b8ca6194463c44d5813a152c26a8c8319461deca3f4b1f9e6e09da26ac54b0a8202746498ca3093a2c7c6548cbb162232cc2ac84d4963f0274651849d23120d1c36d85412402478c0498429090a127c2319249271600c41dd86910d1232941b3833d067e095c5a081770c2631d45ec865527f6156465a8cad163e32ba652c34701ae09dc1b4833c9947511ca644c93813a320a63acb0b16262c7c5864bd9994a32ac58f8ca68a9734e42a5485190a22a22338d21f0d99152e04e9515013a15043388bd90852185463a8ca9199232cc66085590aee152c9318655162131d663a8541013a10a49a186eb194615646498cae99471bac3588ca3194e498ca7985a51d314d0e04e854b2a2531d636d8541013a32ac65a85590a962c4c32a8615198630363598d9a97b310a422583bb075a185431185f92a2a083c5ec8ca9199232cc63f8cc10aee194c9314bd98db63034618886d0f3a203c176868518ea194c5ec945e98eb31d49b88c76981b1b6c6558cb51902330c62785590ca61acc2898e928ce30274a8a8670963f1ac432893bb29e519c62a0809d163e19c460b8c15181e1ac46064e97a3ea466a606c541013a30342ac865110a71b6c6cd46718ca21b6c3388ca9199232cc2bb855910fa45d46d98b868ce32a242148e970ce221462ac8a8a8f630d544bd46718b86194436d9229272a217415b886f0ce230c465a467190ba21bc18b8c3110ce205441487c710ba47ec2fd8d9b0cee1ec429885750ce11ec6429934310a24a7c33b86790d6a14c429b82ef0f621d0c1c351818ca246049c04e978ca23a5ca2d8cc3195e15dc2ac888306aa2e0a74bc651194632ac6538e970cbe498c2d29394963f))) (q (ReplayFast.packedGroup 6 0x57c0ef475180721d421c6c38d0df152661cf840909a60f2a9fec0eb090a1194054801f08893bbe2e6864a915b22b43e34eaf8ace3bba4cec5d31d5525662af93cc83cf0b64a9440cf8d82033c8db88e712b223fc28b85090042005c4ce812103ce229a4cec06900ce0c340b94995a4224a024b9c30d227525664ac963c92e30d4444f49599e1a033c46586c50d5e1b2c4359175117636cc482491188521922456c7b3113d2286a6a88ac913f0b64191445985be0c021cac17710c9033e1ca84590d8224e416b88e70d8a268436c80cf019652646e6830703ce25cc2d081130ac2333c1ee89950cae483222cc3950d8a1b1c34b88e7019e032c0088459133a24cc4b186d91b9a0c1c4b885a10ac2333c2b383dd1326195c75e44598d2e0e5422c9469072a227c06780bd094d116600886c5113e25a436c891f11ce1a2434b845912b215844508ebd09c2079a450c959004a005c1f580bd0cb624441a580a90bee0a9a22cc3bf00224ff41f0856f12be116432c91d91221227e36280cf0196373418381e70b42044c66783bf07ba227c16b8eaf29f5227e49194d5125d0e56473963d2c7e0c1c2b986c50d821abcb20889f114e22cc2af850911161b2c1ac88a1068e0e52b20d64100d2019c0108017025205b2b20c307037a15cc35788d991b2157c28494aaac7f239cb1e80cb017a01a40338021002e04fc28b812703be502ab1ec6c111fd58ee18893ceac731b140368069097a16542825637a89e56f48f856358dbe0b643fc56338f3a1b7c16c87f91052155ca9056318ace1532b17c2df06a20c02b16c257053d3a861a48ea0ac57409c2fc56299d5609aca1f56278d4a1402818c14120615676328959caa4b1b84a064851aa4a21429c0c651270126361a4898ca037037c80d4d2f81ba34ba9e8c56527a12fa636c8be8abff1b64aff4d07828a341a3f3c0610fcd4f9e12593e6a50b021c94248958b5a225490956258aba21728b2d1650d9955d61b7836d01ad51f6aba95d6996351f462585131961588e2bb8858ac43013c03f4ad38c962b4c309561f9e0641941259068ac3b02340498474ac37023c0498552ac331404b0bd5dd09fd001606f80048edb156c3b65615a53e1cc2b09c4ab09b558462b985bc9d53005c01283e893930d4c4e44c399d52157c2b18c38aa7b121425349f993f254f2b07c44b00f157660d4923098675764619560da1de092c7a7560b85ea01e2af4c5d12bd158267ab90d1049643dab03c15f0a0551ae1a9946b24f90a4612c8290a7a3161c8b94fdb9fb63c2c9e88ecea7270964ab493930c8108be3e0822f0eb9581616c95fcac0717dc78c4c758cb6158c63a5601843249f2affc6df0db62fda5f4c6dd0dbe2fa2aeac3d7097213a25eac65b0caa2f52a2bc6792425431612b8da0a16b1b1ca2b4faf811e02448ef47f586a657523bccfaf218a0a0c85c44578abe1fd422b867d0ef13eee8878fbb2169445688a912505063f1aaf7c0932bdd44460dd833ea17742ec8888fc3050a431a85dd0bb05020a1c7df50bb9f620a0c85d55fd86a60c8a9ebd3d7082537963e080791bca1e1a297c52f0aa157ee3bd8446aacf02fcab3526d859a0952117d26d045e0a0c3df55f983fa09eaafbc1b1021204f26f6c0c11bd957d60d99230abe709641934e79805a39e2af8d1071ed6093489855ef875a00caaf6c3ad2b9312142224bc7ab922f1c2868bdaab931424ae455eb8896173c1d685f8abd30074018941aa81757a47f7940b1db157a6af38ef3029a40f2af3c14102863c42a3dc16d00d251eaaf2c29f072e578e160827c9bcb1b8c9308de4abc318ec12e524ba49601e2ae2c3b9088927e64fc85132b891e7e3cf82ec9747484c42c8ba28a571ecc11a852b0645577e1f7955909f557762478404abb71ae491555d997f20d445d555d786a60e1aaead53f251249f2ae9d5590aa5574607d8238ab9f53d45f7922aab8b2d845b2850916d95706ae2902c977b57045de4b3b86a62cea9dcc0f5032e4a0a5f5cbeb1e324ee485455cd859a0a3aae5c21504a157262898bc2aad3085493e55478376140aaa2caef0a122bb27a0d28f1d252bd657a8b250a0e2c42677c0d308092fae5f58f40988b122425349e393c6278428b8c4493c7144428489e28c6f0aec31b4cb5838a16ce2b085b2977b2ef41ac8b5a93d3551c4f4956919652fd627b816c97e32fd432f8bf09003194c4004beb849e09247954bdf97d62f7c2838bcc98c733bc6318cb4aa7b55145c34c258a122cfa5fecbfd180230542838c2497fb54f4286850917f933be6398cc90a0e33ba631c50d0a12318a5d1c6b7174556fea2795bf0e055716ae29058ab8f44ec8928383213527661a889d8ab8b050c7af4f41a1ca4ee47a055c385d20ec25d8cbb106b22d3aae0c3552b7f0d4c5a555bd8f562242addc105020e1a9aadcc4bf077956de16c82d7168556d69ac8c30ab0f561ca2755b3846e47c2ad8c10b0a0146ce2bb91b2ab5f08dc6755439a87250126ecc3671bb12706ad7850d0a222702ad7caed0a32270aad6c3c719a156ae17584daab533acc17655a78a0237dc27d550d843a5432ad2c0111221568e06080bf06f9568685d90dd0c764382867d0b521a618ec867559f892a1294973559d8b8618faacdc355070956661df8458ab230f24ac855978b1a4e227e6cfcd21ad) (q (ReplayFast.packedGroup 6 0x109610d82151641017602e84c9022610940ba8d810de62c2c6df850d1a9216f467a89e70ae60d3c39284a114ed36fe10d96d69a93086cb5f4b0b822605b416b86a902ea0c34269812d0d222c2c2d1850928565afc9fb87a91a9219d435c86bb0bda2afc55b8835288a1e94a3c927d10ae293a6a4c6f51a912c2e16b811302da04b40ba8b0b0d6a4d04181834f13cd2c2e16b86a9025a1bcc55485bd19ea279c2b98b0b157d01766c084c9084a01724f3c6f50d52279a02ec6a900ba168c6df4a018d060bb202ec11302ea05b4b5e86f300ba16f427a84a11401017626584d30d561aa435689f9172a2e6c02e861d172d36fea0c8a389b031ab451696c305ae1324089842502da1aa40ba830d025a1ad4366886d10d61e743d38303069e53d4aa489c3842a1aac35689c29a930c0c1a7839696170d3c8fe4a01837201a4355868d0d121bd435486291d1a184c16189e7872e0c324ebd66900ed109626489e709a61a2434789d7083e10949388e5c93af134c35586f5273a27b48ce89d71be127d6354942b1552143453649e7884e279c4fa49f7a73a1aac10789d693eb132409f89f5130e37ac0b08d8101ea40c43ac9251084e4e7482e8d4893db1aac026822b03fa089c37a89ec900f1f6440349f58d561a243478dc91b7e0584113804d045607f428086f5083e27b69ce82a293cf083c35586f5273a275e1538d6a9387086c58544c98d5213240a789c3062237224e1c9c313ab03b470e49c38992054469086a90621132626486a913791326b7384c90d5a086c37989d5077e270c4fa861d13c2144c1e296a3093a27b24e1c68d0d5a1acca1292ed0ca2196416c89c293ab1ab410d89d513ea1acc02e868525d92756356868d0c3a278428989f119ea27ec35895cb2a1a46044e1c9d713863aac4fb44c98a1a134cb73868d0d5a1324b7186b12b9654348c089d513823aac4f344c9adce132426584d300ba187450044c989a2132cb7386910dea33d4b7285730b0e26fc4d995cb186213244d456e78d561ab49c856e58d121a3c20d84faadc71ab44f18cf513d55b8632f8a04adbf1964b52405d8b821acc366805d10da0bac41685eca4df49bc2f456dd8e760d92b6dc0a3054d5b662378e72ad7f1aac35496bf15615b5e35586a915615b560d18f66ada717049a556d183a65b3e2c785bca2cb47342a64cd18ca23342737c6b522c926265f289890d121a3c73780d697bf2f1c5ef56cd8d521ab43558af5043a5b2e65d942919d15b1e28696c6ad93316ca148c46ad8f144c65656c586b22f325f2c6890d1e06bc5f256c38d521ab45494a018a12144450056c1822e2a4ab5fc6ab0d5a2a342848aa2ad7b1a4437a96bc93131a243478988ad7b3ebc4675499808a5262b5dc4030a05572e10d95b4aae71aecab94d459a8a572ab5cc2d70d7608dca918605106e1e6a44cc10311315adeb16916a9b3f0b646cf43b98772151492456b586d60e4ab59ce752d6304ac2a656a5843a1752b51d6a30a1a5a92920d24123255abe30996ada44e4acab55c267068535c600e8d70ad5301440575687ad0e4862b53c21b0ba95a9627189f0ad47143425a89f0ad431b142cf870ead3f0d6435a8459267a30c2b4ec48d1cc944460da9110ad3712f4ae256998ad2153222cc23708b15a5e16d82ee9bcb1bc414f8de4ad2b06740ca8ee0ad27017c071969185561e5aa86c6b10cb25432b47c6ad0dca5a362b386f8a80b15dca02526981ea065c934568b8dee0a8a5a4c4b524322d2427151a58a12469268fc6b1230117f62ad84ab0b860f242fe842d1a3d5a26478856b2d0f0164271568586b20b7c190568384d60d0419e86a3021a22643274c2d8ba6192a5dccc2d17720d645ab56818d7608dcb1753c7a78e4dbab3fc0f10b7959f610d82151591265e4cb821d12314f4e9e98153028e415a774cee902a6051c8294ee99dd205247a5567b881a430ab3cc02d024159de01583eaaceb00dc04b5673a5d64a02b38d1c31ce12d260808059169159be9848274acdb14840c54ae9a6122ba2b0fd2272c3d59ae119875aacd31cd4404851aaccf00dc03b552b890a54aab30c01b2cc1599616f8322acc706d40c455838db2560a116c05b00660f5c1164f978112021c7cb5661805e0faaae1c031005e570ab2fc03f0131597655289b9038a297a8cbc1b9232d0afe51882371549080e10182bf25611f1608087c50279596e5328aab038a26fab2cc4830b594bf603080630609361618292fd00c23612b2bc4411ce9540e2b391488bab540c33a85d4aa07540c366422d80b608b21ddc6a10a9e154c1dd9558a5fb0c0418281a325f94c7e98f9212acab1b1438585952ca71234222564f8d4a1a6427f49c5ac9e271428489c2aca32c44592850b138d593e28b85111611224e2c0817d253e20621b0c4850c910c6641e889283ef0c640fb8361262955261a58396a5274704aa4400380b657ba000c0870002000c94955cf8d72573a8fec6b923fa216264eccf30cae3272737ce6f090e13ea927c1a9011e03c4927564d8742011c38f564ba44e090ab24c611233d585601c80f701c205f4b0a8076ac8f06947b3564588fe4eba503c0ef00ce06ec503564381220afc06b564188f20e941f94e0181ee06540be4279881e114c700420b84f209d41058648ac7f16a40cd8756ac7b042444c55298356) (ReplayFast.packedGroup 6 0x123497d4c25a7a630927b8c4b529610a3e147871d05d93ab697a90c49a834714a8b45298a5205f24eac2592d09274e135864e93a3110432749c98206062a1fac9c913a20d541ac89d2847b0e8496541fb82da0c2a09acf7d2a7e3df40fd8f850c224b1c09a8d411d5907ee09a8ead03f63df49638d4083f707ec7c58f7d047a04d4756824f1eee3dfc9568f8307ea3e1a0fdcf7d026a3ab412781fa8fcf01b406b802b080908ee03e92a12e1904d67be8135084e03bc03e801f2e2e5c6209ad54d04763e2c21392c91ee227547ba80ef2a8e04d47c48483032e3e146cb801d009e1f9c7c19289073e3de41fd85fb04854b2621380ef25915c7e20d83ef1c3e0edc3245719ae323de2b28c5cd0bf154fea9f8f78a5bb106c3074f81a492111c2b4854e9ef709f49d882769a7f1c2c34a864887eb0fd47bc953f1ef90fd601d839f090210242fd83f50fc21cdc96b80651efa038c12780771eee4b749218f81040634fcb288f7aabc303840a98076a6770adcaf041359f0e3df48ce80ef26763e147c1839f08123dfcaa689d51eea039495f8f71032e04d43f383f2a6774cecaee97190c223de2005c2b90015551e09f8080a57f05840404777a61209f211dc0e501c63dd44ea8eac826b12047c5400f836e551a006c3b50809002e0d1806105f2002c96c92bf0eee003c11d400b8016003409a571d98e233b42838cc48c6f11f431b571ba6764652b8cc42701de07347bb82491ef95c5e20f861125421012b56c199055e1fa2b28c089056a4b62aa6c2b11f1527564ea81691efd07ee0fd8f76877312341dc44198832533aa9fc249049a3ddc4c38eacaa571184a954f738a92478a6a0c24f1eed34fe69f8f750e92057c0848f73033e34f47c04d3f832a066c0cc8f731f123e0427784f71a8234fca9f96ad1ef154feafb81611d5a09347be52c9a592020299dc01f1b2d4b260b08f7ea51318041cf848107f51e2e3c5933b25912f9ea9f92892a4527c6ac280d693d31b6c5f349e393d2278caa685190a2627c24dac9b1136a14244de4b078cb2195c5834bb997722fcc1a88ba498572e84615835117d930ce4ef8b5506b22eda4efc35506a62d124eccbb906aa0d4c5a349d1939227644ef49c993922742612d09b1e16052c81d4bb5977a30ca5a9c6cf17412d0e5de8b5306a62d0c1aa8c2496a72ec42848b5306b22ed27e9c5c10c0d3e460a5815102a63f4a773c4bd09fd0d0e1a483429d973b2c0a28ee69f1b3e3414282811f213e367c68283208127164e29650ae2b518c4fd5713827205c2b88c9a5022e28525f3c6dd0dbe2f9ab87d2c520615c16b828e6687f31aac1fc570d803e10126b1cdf500ba358a970c75925c22212b85c05d1ccd4c7606d931c813b111caac844b01a602740c4854eae130164094570780a204a213cc03b04f14f8635493e0ae0b01746b657039c3201746b3570180ba35d2b7fcd3500ba3402b7ec6a9061a34821a1c34303660cf2b7dd5c5088a5a8c35356f98b762ebab7bc1d30b79272e4dc8117151d14fe0da853f031927264e489caadeb03ac2388c44ade71b8c35383350c9d1ffe25587ff0a612d0e1a98355168514be2d0852f01ad5bc60868188addf134c20489e096770d5459d4be197122f841a88c16addb196c14956eb8cae2baaa67c04f00f952e632994cea3ff12d4a5c48d78aba235a4c1c6cf23fe45aa4b6c56f07c258724b5c98312da15644b549838aba15844c153c7a78e36cab74c3dd1c2d5b9e0f181728a5f1b9406480c50126023c29756e3850a0a0c7fa547d85b251f29b1c47926c53ade3ce94f49d6b3ad4b718eb105023adab71c283050a3c5ab6bc3490545031e06380c504520dd2b61c2591f755afe04980910c9d5af6048808f1e293ce6048808f06920d0278ac34706813ad675a8f15050e3ce22aac4bd0aa95a8e018802f05d1409e2b783e1204e47e29abc65126ad175e37086c30bad51069c09181106a19e4a205669948e157c5215663805e130c73a96630a995656549855f155151162af8a8ca87729142ad8a42a84b1b8437c53f7948a15645235271869249c4133953aa4e300cc0c39538a4a31734755505d8122024c6d74e1d87ca50ea6c4c5d1044247e26c0c5951a712c2e1a995952bad22b61a988ad2bad27d635586ad1c8a34ac72449c386d61674114957493134fdc34185ec80bb01744c486890d1e132620d850080bb017458586ad13ea29a202ec4c900ba262420386a916161ab4344868f09fe14042478d810d561bd4314861120ba362470680f1094e34ac237805b054e377c2128507138536264c48407099201743548b0b0d5a360470e9251071e27e41268e4105f23622928c989080e132402e86a9061a360270ec68f0d122c2c35485010d5618a4308805d099205a46828d151c3a0c3282ec68f0d121aa420385010d5618a4308816909fe103c6828d151af238760b486a90d5a0e3c4fc82f91a49360608986f502e203b49ce89ed00fa37ac0278e5d09a60a9c4e14989899201746c081d702be057469096bd13121bd41c98e3d058609347014d8180ba06ac90e8b0b80ba132409f85a31b02057c0ae8d2100722c2c269840f0a36202439a807701c638f26dfc21b1565363e35a92eb29e9360602e86890d1e16e427f4d4988d239ca585ce5d08421aac356849d07cd279e02d8d8f07d9)))) (q (q (ReplayFast.packedGroup 6 0xa5c5ee83bb041e5e521ddc5f92ca21a541dd8e430da24dfc43585730b2a45d4530940315792f766c097992f290a5e30a834906961b44436886b10ee1e743d991750f960a5c5ee9651041e30ca14bd27d1b024e5a04ec0030ca62aec2019651052e3bba001cc2b0806113c25e83490dee47bcaa78ea9031e000caf783ad013a185402785cd0696192c4a3978aa72f1484940979b272e2a52bcdcc13182e5a7c5a7539785b20d4cafe9311280606849cb57998dd628f49a886d105d621ac5288a4b0f4e56cc5125795a7f251d4b91c2d9144930ce9fc86d110da1e7493e8b3e9857188c201459386a6222a201d795080616541a583490ae604b432b84c914660b5c8fe8ab2899330cc61544038cae194c55784c92f2a164c25e86f72e464ccc1a584431f0614042028c2d052e100a7c1c6c70d8218a2264d7950b2612f437b961b0b2e161c2ca978d0cae194c55784c90d2a192c2518f82899312f4264578d819e4f52b91d7950b2a161c2b9865706920d2c0bb8dbd1492195c32997232f195e5e37a86f10d82189c3078500ae472abc52e8e6506a6581455687bb0d6e5c8abcac44f2f2712f437b961b069245cc2a68e430a0613fc1d994cd091647541a48e43237a140c18386f70c960994bc984a301ad5e4e05f81a90b7a5222bc8c6c52f1f390c27f4e2fa7a2161c717578d8cae2aca201c40301de184430d978b861a2faa201cc2d04ca113c2018e652356374c1fe806d01ae360c2cb93d10aca493c2de47778d321a4434f86a50eed063e0c78552af130d6442c5787823a047c0195771832a5dc2bc2c56b26f955062b395408e5b195c39646058d6e1812ad6c1952b5954fe080953ea4a700ec92949998abe26623ffc55b0ffd47fe35691feacc710f4b31568386925a0a148c655052137963738de4ad270224b49565f81ba597aac7c6d92b1d00160cf8004a7ff11e49ff57838dc65292b7ac5b52de914ce2b78532845f4a6c117566781b6599a3e2c1590f89591e0a29646ac8701acb2151798ace45e2bc0c6c52b093e5e0428f96ad1312d4b4456d981d65b62295c6df0a55539e36c94e69a0f03d46834ba3a4462e8aabcc6512af15dfe36e958ca23f195c88f412f828204baabdc6552af54f2e32c93caaefb0db471d54438aca510a31bc0630c6d579e0a295e6aef70d2c15354a38ca2528a400c55b10012c8e2ad8b22a6ef15849bb57798c564732bbbc227045607f4b45577581d239cabb9c4151b051d063a0903326f158c625a96310315486e02b921aaee303740e5576f82ce4e1ab3ac2832ce95db62a491c08e97069c37f874aaed70b0c12252ab87564aaa920c561079214249204bb38a1212ac433876d102a2ecc29857698abe4cdca3b57678b2a159c8c394cd22f15d96b9e8b58aec71eac18057618d761162bafc5990e155d76b8c82a6aeb7047c1ef84e699974ecc66593128e5b158c39657598d8e5d5e25a84faaa83333ca959178a6fb23c425a954124ed471e2e08657238e4df2baac56b2a0149e63569278aea74a2caeb575196921402ba7c34b07255d3636385008c0b171432f8604a07f16e4848459b8b3634fa7c7c0d70b3234fa3c2c0890f093e3681f8f8d1f1d5d2ea958e32ae9339e489f5541aa8216f2ba3d6a307695d1628081012b4d5d0e139820cae830b0c120573f86ee424ab9ec4b52432138c02c83eb005e0eac27d85010372056c09e5217a42e0c02b9dc77d04a55ce610d85ea9eff38ec325834f1efd5ad61a396b4ae6f1b7c16f8234ae6b1654b99c4bd237143a641d9572a1cf43a420490e6ab571ff4ad58234a72f0bacafe80f70a51169e36c8829110650543e385a9070d169639285a50b4e4e5a294cda12bfa14a495145eb90c61bb441887a50bd5280632c821d105a1e742f5ca010bd55cc62df864aae570d4ca0a919b111621dc2d3972aae5f0b6436c86f709ca044ca3e85ab24195cb61a986b12e52484c44588970b565cae3e595d6ae4f47f444788970f3a1ecc3e5972725015ca62b985a722e605dc456522b8d720d5416b86d910521bb4382920d0f521f1c3dd857724565c9eaeb939f2bf95c969ac919aae47225c90957218abe51dab8cc227265e08aab68c7230c9d5ac62b085acac2b053c6ad55ad829a5852ad4c11714ad560616c95a8a5db12dc22096b309d14a9e32895ac9d2f144c2bc8e9693a317344e8965126564a9a827c6b325d9063e0c4818f036a153211ec47d047940fe04a8f8d207e0a1c827554d812a0a0c7dd4e238182388a85bc287050642daaa3ca2b150e0d5452a480788fe16a41f988070a3502d63ed873107e602d403b553f82b62734b50813c98070d441ac8c02a913106c6c153d388f616a42c04bb388a22eca929c40f2c7e494caf0475181ee1d42968c47b25a14d8e24583ef09e213d435385d31f014cd604593628d1707c434588848cf7217433d85e8a5f7041ca4452cb86965a3a964d6b126654a860288da6a10b040c0d4818aa0fb03a483dc05101512c5e32d8657162d3c2610d8f7d05e53c1e220864c9e0b3c147838f0904964212783c24f04923c1a782d07d1e0a093483d52898672151a8e2c04d00fd3e2eac085ea9f1306ec9b34f878ca24cd27c2c6e30df13e0e13280d6922f0f8c48b4f7f84ae0c827bed0a50bd93de637b96d09a4700bc6914f77890a119417a4f758126) (q (ReplayFast.packedGroup 6 0x32947258caf0696079c28982d91fb62f665ec8dcd14a53f6e36c80032419392e657834b14b532be37b83491c963f6c2b0855f2e5a290c5208dcd147e144c6578a249fb7392c37b84bd1856153c2b98fdb28060b642c9888f0f3a0bbc08984d124ae2a2a7edc349148d392e001947098570d240018177185615cc0958e4b1fb651c41a583490dee45b45238a5b28064be4b02516da2da495c9bf516dae5a495cb344fdb869230ac09589731fb62aac2af925715293f6e1a4897314a20d241a5897314ca1b7c001834912e621f497a8177111a227a725c349052e25cc55f8349185604ac2b98177052e0d2c00192570db25654414887d111e4bd45278a6306a6515cafe4c2b8692390c7734869ae5248aa294c5290d6a1b2c43687b310d229444b88a6490d321946578a3c8a53289451d8b7d144d0a5e1a4852912e60a5a294c6c1097a4f442c3978e852f0d2c1a480030a5221a437b82972cd2294451e86d910fa1e9c51282d724ba0d548f8824922d921a637b86df052e21a43138fdb26b621f437687a70f963f6c16c8e4b272e4e645558a3118564c429ccc50714ee48ac514539794a6141c52d4fdba9c2392a14bc6c1097a385c90c8b59052e30cc964973d09160ff48cf486985b21b7c25e8e4b29c24d6c43e86ed10ce48343d392f50f96209c7ed8a6514b6289c2d6821b06b215cc4348a5c9fb73f6c6df8a3b0c2e498eb408ab89fb7538429096052bae05dc9cf854f2bb615cc2d68a309c9729e454a8a57151628b42b0922a91e74dfc1a996688a530d2c1a480030c3614a2382c2d90ccb086cabc44fd897a13f2294c6f71fb6189c72596630d8212f42908405186613ec28085731c864cccb2b84290a5229949bf95ff2e72297c9318621185114a621493970a5210a45489263151d14a6aff93990a52157c5539263154914a61a982d910fa1bb497a87cb0f4a4d6c940960527da4c44aeb87052ab604540ca8e0101ca0b2c35b8529255e23cc3328796a73329349318a4aa72f2a54aff8aab0abe5ce43108ab2a6ff295c2af8a5aa5875b2c328971ca0ab037c4a74db98d9218a25bed3992c0925ce37b9148911b0d446dc488baea6466a1cac6b906b21bdc44586cb0ae621b48b987b30729199e1a58a628cbb290c08b89a880072df4001834906961bdc13f914906ee223482a8973147a29042ef86f722921484b318e4b1fb6188431182d714864b0c17786670c2a293432e8a51148e101422087cd06aa50ac8ab93ff22b14b0e3d2888710ee2fe463186ce8ccf0b5c52888c5148e293c4608355285623ac42d888b292e069481886650cce071c9614973a0aa22341a4834b0dee45241bb8b7d000625cc9bf835914aa3f6c3108623272d13f627e854ca72f0c345fe913aa6ff1bdc8a48a6492e74154446834906961bdc8a4837716fa14841a888690ae6161c8dc86230c42318c4b951b986a20b7cb938db290d312f48b9854d02ee390c43484ff237a140c10783b30916475420b85f8a0ab0d2451283490dee452451d834b144e0d240018b7d111a415451583530b461bdcb3184bd2372153431184fca37315cc3108623147227e4445505594561bdc5188fdbacc638cc2c3849709f922361a4888d272e3f6c82a8a330ca2392c37b9663097a28dc51284412372595c1a9818f1cca15cc0bb8e43021a5814bcb87bb112e2e8a7edd397111a4154aa38fdb0ca2528437b834922e64dfc5244fdb897a0d2437b8887149a4dfc7ed854eaa8f4e5c4469055097a46e4a50c5731d5336cc44788910f3a3aa29cbc88d20aa0d2c1a484bd144e297451e865126fe595c530537f869205dc37b9663097a0d6443287bb112e21642b9854d093213f2446c6f706920d2c8a48a650dee0d248a4888d0ca22aca446d0551c961bdc1a49663229212f49bf8597157a595c0bb8e432de25e5c5288a3b111a2afa9bfd149097a46e455e5149897a1654bc89148a0ab000c82a8d81150d41561a5800314aa000c51588872f263f6e2b98db311223aa63d58ea8910f12f437b86f50de21e6c8ba87a71b66576c2b9812d0a9a593c281841b110d3aa616b94f5279230ae12491f096fb2df437b8349294212f4b59900a96fb30ac00183490dee12f427192571b02044c96493fb082e30cc5be8a8498671b04ba88b5896fb290416c929926421ad45be4c2b800612f437b83492dd20a5c66783d707c2360490c92c909fa15cc1a58a85150e551c3924bdf819e4f72201c07f1fb5000e001840324ad2f7652981c514d9100e25e83490dee4b242018003089e5ba46c0961b0dea1bc42718e2f07ca17cc1eb84fd2f1a55645ee95bb0d4e00cc104c2091ddd13f625e91731c8613f25eec3490dee113c00184032dd212f49648e2f019e1b1c5ee84e307ae17dcb0d955917be5e1c615938717d530ae4a38eee97bf09a47774bdd8dee0d2414b899586960c321ddc6990a010a5eb7484bd0d82385c90c8b5907ca0f5c9648b930c2e13f4aee85008007100c310840300060eec1a482970c46161c5ef43bb8006100c14b862306960d2430a85950b0e318c5fe83530ae60b6429083bb06a60ddc1868ba320aa223c44b879d0f661f2c940889f273e575a1ddc12d23fa27e214bc4bd06921bdc8b9854d1c86140c27f83b30916188c8ea409d932a500a001cc2b0806194c227834906961bdc0018615013a) (ReplayFast.packedGroup 6 0x42740cf8fa500be4ff414d829d2db203ac06b82a92146423c8419091213e0e8423c81eb01c64a421adc1950fd503ee1ad85a3000216e40bd80fb01ee163409f834906961dcc3b892c5253e34cc208816106ee3afc7af829b1bba3cfa208cef306ae3e4a1adc5a3000216e40bd80fb027e0d6c2088195039603947a5816120a51046788816120790d6e089817b0b72000409f85a3025a06740b683571f4a072c0728fc286af394c24b939c81f704fc001835b1a664b148e7877301f60d5c0b38ebf05360a7479f81eb1e450d5e09a829b053a404c0f58ffa81f70d5c1ad819d01f60184043813f0822059c7f780e50395104675f93fd053a5b647b58f232c9a3d8a1abcf4b02ce40720bdc5b9037e000409f85a300060d241a5827f06ae05ec0ca97711c721dcc01e8037258a34cc1adc35b02b6059c779435b9fbe058476c417b8b1a16e4043813f06ee42740cf84111fde03dc01e84d902c213d478890a100be036c440809708161ce439d909f04be46440bd90a3111a11e4532835b264d13662dc813f207a05b469989870eb2420c39d825b207d104609f815b02ce40f47888d330eb2473c39d873510e2599c22784070822427c229840b214646ac8504411a3de5c221abc13f06ae04fc13f81372136065471c8035007a04a481441bf80020d241a586f70dea1bc413f84b511e25e147f0811d037e01a45a4815909ee233cae197872436489cb0441bf9fc25e142dc88f1025633d42d181bf02ce41cc7f085a311e25e1467a85b9037e059cb6c8fc711e2059cbc285b9027e168c1abd0571a664b143b997712135070e1ac8a26837f5b6425a86f70dea1bc40b9841106ae12d403684f323420eac0e1811d027e0ddc2d29787244e4c240df8f931f963efc3458fb8837f06fc26c8ef3207a00dc71c44d99a664b143b99771213a423c345908c882305cc095811d096a1bdc20884f323420eac03684d90a52169601482e88a53047437a86f12f0e486cb0f44d98de2070a208c4b506af30cc18641c3896a47fc305974c837f067c0ce905882ab59fc0ee85bc8003000c1a4834b0dee1bd437885ab0df60ddc1a480030822163c0c6858b0ae61bc437a86f7069616ac2d385a30a52000425a92772d1223c417e8113024204040aa92810f361e943ce917525ea21dc3e3919b037e298c3608c33110e56ea0dfc3531b665814aeb8f5f15a241620aaca3d02aa427482f878b207905560aa8f5f028e41620aac3831dd100062c7818d0ae604940aa85a5148a28f4460943b1486197443481bf038612ac26c902d1fca1ffc27a880506ae40bc3d2847905de5a5c00082dd2669169609285a506a640b40a693071ebd055684e8fef02aa0d4cad445298b7210420aaca452876290c32e886909561364096815488231bc437a86f706960d2400185ab0b4e14a4b3f85bd037a25e40d581ad0a0618d409288690822169652c8a572b521692208c3f12bae0d4ca3e87c920b2045c3f18143083610445344869947a19747ef902d1fca1e2e1aa878a8b5721a42d58cf514a121a667a8aa08b570b64434858d0b1616ac54a84b524ee5a24478811302420bbc08081050f4a21dc44186a727b6221e305919e91071abc36086cb157d21a6b3f85bd03ba06ac0d696a10b562a5431ac4b5234649da2d5d4630b49169e4d989a90b4e33d44df45a79356169c360930f0b562d2425a8e17243230ccb4484ff1a46105c090848f020a183a2d5c35305b21b744d8855b0b4a16ac0de95d71a061e7c3e387fd1192179c31089b68b5726c4255855b06a61b742de85730c6a1ff440788290b56232429889ad08a2125c4d7463586a6223c90986b70c3626e22d5c9b10956156c36e87b30ffa203c4148321119214c412b83c7085218d44db8daf1b61169e4d589bd1116164c0de961082f303940bc45a5a7823b0a0bcc323064205e40f58dd48a531bdc37a86f12cfe16f40d48978872b5b044de40038692000c9e88e430b0e38cc25e84ff0a061b1c25083ee852f38bc478400386960d2414b8003097a1bdc2d388690a521b642d58395110628941aa85a51d79220eb97972a872b16ac294834b0692000c14b85a710d228f451386d9097a1bdc1ca8ebd0a262f622d5c52906960d242d38a5b2b6e28c492b8887291d14a61a4897315560d2c1a4897314ca1bdc1a583490a4212f4001829712e616ac35785a710d214a44468a508a5329945288a3b0dbe0b6475e84d51b9a29dc2898e550a5250f49cf88ea90d325cc55f8aa90dee298c2908ca5149e21a451c45a78b561b1c357829706960d240018caf12e6220c37b8bbd0b4e23cc5a14bbdab2a298c527922b1471169e36c85a70abe14247a045a79486295cb9685a696871b645de8b431e8132be1a48a470b560d2414b800312e61abc363888315522a94b4f8a3091072aac55f88830dbe2942441d721152916ae14b834912e6000c44185ab157e25cc615caab14a22a5436f958c8b570d2c1a48003052e1bdc4418c2b12e648640898a6506922aac5288a3b0dbe4a0444682d90d6a48343ce935f0b564ad2615c973157d220e61582970696220c6578a62994b32945274caf8dee12f41a482970a9e15cc5278521194b46e451c48838696000c6578ca526fe505437b84bd1856153c2b98003052e0d2c1a48caf194a4dfc5a18882994b32bc1a58349147a))) (q (ReplayFast.packedGroup 6 0x128431a4529822623c437b8cf517d22afc1ca813f06a20b7c35c85292bae22b458593c70f8e1f2c3d98a9f22d6148c29582570dda18b4b988aba8a530d4416f85a3037a16f42b993c923fa03940cb82e089a3027414e817906a20b7c1a4800119ea0c3c26882ef0f361e748ba87a725ea1f1c8b5966527da2afc35c947d2b7e36ccaed931109060adc0a495d089a302740bc83f585be4c921d4c7a510ee4b920bcc349053a33d4187809d14a2293c1aa817906af15cc39241798dee16f40de8e6e813b0a741a4800300020c3c5128cf517d228ec1ab857302f2027451c41798b46044c47882d906a628bc45e88b9147228b435894030a22134425581150232223c448889710aa1e743d9880f0f960bb429895d726220ea40bc43578dee16f40de947d022623c451c8a2d0a1a1284514430f8d820fd41878cdb14750c3e1fa829d06920d2c18781bf1c16186c31083570f52498a1abc79d1b7e53d2187c3f500020d24187858d0c42189c5f68bcf043653d43d08781107a0d5c30d8bf286af1aec11b85c10c0e1034129430f87ea4c3c360830f00060d241a586f72cfe4b7c2d281551ef2106c27f91bd0e1612fc1ab8e1f1cca185c5fb935717d90fd698786c106961bdc1fa85730b4a055420d84ff097e14a21fac349261e1b0437b86f50de20fd425a88f11fc24df45a48501082e570c2c5919f0c1e185c08282e92ce24c24b6c82a087eb0a74754829d06920fd41a98a2487eb0d24000800307ea289451684d1099628bc40d9175101a4bd438385311b4210a412b863b0c9a28da40dc79b24fa086c3108a3287eb0d24512829d000628bc940879b0f461e748ba880d10061f1c383921326221adc51682b10956156cac1853109b618bc1d0845106390c3e14e834b060e163418789051176008400b93e302520c1c2b9806900ce4f1c0de816d25bd0c3e183858d0ae60d240108017053a2654187811302520fd49ee894d127a268435782df26410c3e4ca83070b1a0d2c1a480cb037e02f403480670dee1bd437888f102e24e3c4bc830e87eb01a40338349022650041fa8173037a4f1a1fac91b013a24e2187c30f279e0fd481048058c2a4aaa3ffc45526391fae2f986a68fc73b440a58fdc8f170524760468b9af2140a32ec08d054118f61c3928b186118d654a850d14ed16aea318a948b4f189c51f45a582aa140a2c0c1252d120482208c02f003e04a2002c0170042019c002429d86960d2414e85810dee1044478811319ea298c17787a510ee30c4532458185ae0b6459c4497abba351a208cfe1096a1b049878c331692105c1d584ff0c3657720aac5bd02be06ac0aa429d8696295c000834b053a4b7c208429d853a1bdc2de86f50de2125c360930f02be140cb27841b076a14a630d8e1e89b34b1c162449786960004208c4a114c61434529429d80060d242c68be90ae60d2c5328a3d038629645138a570956156c35c82df24264c7c44787b3101e5a1414e853086b713643b9429d8852095c2df863d0c9e298214dc6c90619073e8d595c50a0105ee02d85f71a5503ee0e1885e800b04a40b8400180020d240018f79031a001483785a3069606fc83a9073027e09fc07d8f0302c205a46cb903720be00d402481a31c723e7a07dc34b061a093c126906520d2186c963400580021bdc07d85bd000a05ec0af912482f7001400086f701f65bdc183967f027e168c0018503237a0d5c899913102f6414a002c0fb06920d2c6a18004837f33d41bb417b83421042002c0010dee03ec2de813f0b46000c1a5827f000a4ff414d829d02f6067c0df81cf092e0d6c88d841120a1125e86f9045082314b423d900f1a650d6e09f81eb110a1e24962824f1a663bcc0b49056839f446486e905b03d64b8469941bf82be05748a682af033e3d5c02f80e3229e021c296847b017105ee8ad9159222e0684296847b0b02206c40e92c52d2634cc7af91bf20b1001600086f701f65bdc18385bd2cfe04fc2d18003000a456c0d0817b20b2140c8de8d3306ae1d848ac88210a5a11ec2c0417b82be44ea002ce0b00021bdc07d85bd00060d241a5817b000a06fc8a7852d038629120dfc001000a1bdc07d85bd027e000c13f81cf02ba45348c881bf1eae450c9da9146837f000407d830702ee000c37a86f109f206fc35183b72356125c9b141bf8dee5bdcb3f81be839f000437b80fb2dee0c1cb3f80030a0646f40dfc3572299001606f82af033e000437b80fb2dee0c1c2de967f027e168c001815f02d2140c8de8487000a06fc0e795f106af49d49b991e2837f3db4126910a800b037c157819f2c864af40df81cf000a446a0e7c0870a5a11ec05c928500be3bca0dfd05b1b524a120bdc2af027e3f3c7e3815f02d23e4c75f80e3250a120c7e840fb82f603ec7e38001037e16e407d835702e605d409b970681f705ec2dc80fb039e3e9414e9083049e42420e7c5a30002163c2c6858b0b7205ec07d835b027e065407084110a523e4c69992c50ee6073c7e1834906960e0c1bb8fca8a5316e400080fb00de16340bd85a30b1e162c1ad841102da127495044d9a58a34ca208c15b026a0a747fd824f20390d6e037813f00060d241a5811301ee00e40b6806909ea233c1bb841101c20d6c3b987710e664a7c03b874303863f2c8ab96d9081645520e1c88d03862992208c0872142) (q (ReplayFast.packedGroup 6 0x151e9ff87152c8114fe32c82cd042e3e2a095c547025614fc272457d8afa326432d8b2a8afb196432b8b0482f32ccc595865519e502de10d949f27e9000e2b9918c80030d2437b81790afa199c2d38a4f156e0004549921902264a043cd87a72d0228e2000c1790b4e15f455b8003153e0d2452780011552199c05b8a388bc71adc2bb92128b93037c94145c7a42e0e1a2d3c81d0cce206c37886f50dee0d242be84170bc620842d386271451169e2e380b70b4d171e3138a70816f0d4425582d70dba1aecb4082370f521eb439587ab0f3a1ecc11a883d112e1f24a7a82ef2c024fb48b585c90b8e1714b118385022a4a8c16587890f1e1c6c3e180b700ca19bc30445e3903a1b74333881b0006000437886f50dee0d242be841710a2215425585070e421ea4310885f05ae216c5258a490d76178a42dd68110b62ab242fca33144a216e10d8999121249f2390c81b0a0e207425586dd0006000437886f50dee0d242be841710a209fc3fe88291d8623244cc8119022a0f041e186211466292447688ef155a1aecb9b85c90b8a1c8242aca8f148628b416c96810f521e74176821b0c422a32427c621272120863138a68903b199c00183490afa291454d8a2f2d021ea43ce94f50436188454c481b800600041a4857d0cce2a5c37886f50dee105c52386dd15162a94255881b14624a043cd87a72d01206e47488e505b2046408a8a310d760d44b4087a90f561e743d982350f9253d48b585c90b8e171438d878925460e12333c0030696296437886f50dee0d2c1a481790afa199c531841714ad199e000834b1036199c31393968ccf05e4333481b82f20d2c531834b0692000c000857d09561b74a238a3d05b2297c51386bb0c4e18845298a5d0bc717041e3884e882f1b0425a8e171866178cae184172bb918b631386210c59178e36084b50bc518b636084b51c2e30cc5ac8b492e7a0f54b0b45e396b22d2427f450b8a16141c4d6457d82f2186c51c834b069205e42be8a4f06a21854558821b26ae49f455d879b1d5a30b22bec61b14c50fd636283ab2b0a10120bcc1790afa0fd40008a3102f215f494087a510ee45c42be82d90dbe05e400186f70bc60fd43168a292dd2373440d85590ac229ea40dcdcd241a1c1e5158657146518b60bc85e30006000442893cd0afa29a494087a510ee53ec30e8a8e8c1f09a461645e38afa05e400092810f4a21dca7d8aa500021874536457d80020d245238003069200049fb81790afa178c2848a428bc70d249a88a428b270eacaee457d896a000c1a4800127ee05e437b8a450dba15f42898a3f1b9a5ba45208a490cae3af4512457d8b2621b43ce857d05dd164e3678a248afb0b5c512457596762f3a1edc0ed0399070600c967682f305e41a58a270dee044c90c8179145a000c00086f7022615d490c885107b6070454b857d09a6164c43686cd0cea1acc55286191546086c7be927c8b2700043ce927d0436188c551457da8da12ac16c86df0f3a1ff4414927d0bc623222bcd0d1224a092487b41c7869e38ea0e0c1c1038e14242af8523a3ea1b420e3c6c52aa9070608980010dee070490c81c703df2aac2848a94838f044c37b921907b6000c0e385091c9e15dc54441c78d620f6c1a980030002044c37b921910a20b6454584cb18621b7c436886b0f6620a411a917506421c0c12b86312e622a9a0e0c3db05b21b7c000800304fe07040e388e515560d4c358888b0b26466c42d857d2e4a2df40ca886d10ee148c3d988290a561f2c19081ef0c5a4c4415580e50f09071e36883db000600040e0870705b2044c436879d24fa1bdc90c8a950c1e36fa0e0c2d911be238454b8aa106a6222c2c9919b0af22df40e081c710da21dc07b817d0f661f2c95783212d224c42307c4ab0da251d4436820f0ffa23241df85f92ca2172c55e88b7157115d600181790aea28ba187c5cd061e59422bac60f023204542ba800300021bdc089921910a20f6c16c86df02f212ac3689475282221b410787b30ffa4fb446483bf0bce206c1e083c3103a28d451985cb0bf12076368820f10da09fc35988b7046a16fc0f785f911da1c8638d8720903729bcb2885f914e6172c45b8a708e0f15dc2c9460f8dee044c90c81791459178e1df820f0bce2a8cb2885f9154e172c45b8aa48aeb1bdc0899219000215d453685a58a1a2a2a2bac6f702264864284851314d114a62e686a687b70d24512817980020d240bc83db0a521424523452987b605e4001834900024fdc5238a45234a1b7425593f92a260efc2f38763041e2924268c5bf0bf10f6e37b834902f2044c90c8a4286af1714ab9429d87b659420bcc001069605e408986f7053a486452d850914ad0a760008003069605e4a2386df0d6a0a7452c84ab27f2544c3b186cb041e178c2df886d14ba1ff493985f8853b1bdc1a5817905390c3e8c88648853b044c90c8a5682f30b7c35a835102f21b3c43588770f4e1f2c180838504924fe20bcc351022600041a586f7243239bc16f86b506a21b240a789b5268a06f4089812d061a05ba04ec35105be1b3ca1e88eb10da21dc0a0819b01ea40c43d987cb258a45acb3283850ee60224155939f01ca08e42ba81ca8003000c1a48001053a0c3c04e817909a214a42d283510dee183c0de83570b79183e1a88e6e8b4b33d408988f10a52) (ReplayFast.packedGroup 6 0x227441586af0ff20b7c5b6431f98a6311c634855d09560c7c633842d0bfa31949c488810ae62d9c298881110de1b3a2fec4ab18d21714359888116ce5cdc8c9431f98a60c7c36185d3271239949b3965323560db4228c03119990c7e6328c6916ce1ad416f8c47110212ac033922510da1ecc11a85bf1efd005e00b8c531886315c32b94e500ce33d462885092ed1005e3b680670aba114432b8017063e312c626842d10ce205444d8c49271215cc29886771b350c7e18f93890ae6195c2fe93890ae615740338c711766190eacb8c5e863f12ac1e486570aba019c33a842d0b8617f49c08573105620c4385880d10821abc8bd8643063e213233ac0672da631aa00bc4510cae15743b680670cea313437687bb113631249c48e6526ce30b42b98429069e095c00b86850641226e0338c0c8ceb19d49c49367185a06ec94b46758cea1142417c6950e1919d61e486570aba019c42e882f29c604cc33a8c6d114233d462e44518aba1db40338c4718d22ffc255845118ce194c21694b9231a15cc9c48c650d6617146a8946088a331a4255855d1102114463293891cca4d9c2b98429069e14c49018e8e88a31574359845111852206a14888088a312ac2ae922510da1ecc3fe880f1192114429885730e161a54325889b16cd230e0339477110333d462d476d97922f345e28bc30792195c440876c9177042c1bd48a5aabe17f244ed5550bf9220667a8bc68e471a5c2a2870a8c4b019cb694529acae110419c864c89d309aca1f89d280cf019c36c8a76866f0f949cd84e8860f02bc8a580532ca101a6362806880cf36040334127989a5644634406d800a1af42b384b7023e2374356888100da1a9c2a983370e1901b60028567096e138c46e86ad075a1104a99852927f501ae002872280d3162438540678dba29aa011c5d92ca500862ca84fe802f1b748c5401187aa51a2002c06d002222744bb889d00d60c1c00b800500da4d3401093e3024e008c03480670c3e18949ec8993022e086c7638fd502963fea44ec06b00da17ec313889c80d70c1c00b800500da4d3401093e3024e4e3c035430780da00149a68306913b00449db402380da008c00b822b0c4a234242bcf2f0c023d821ddc2d702264c82067c6a5077501b646884a1019e4f7403688fe817b0dacaa4406d91764b9425080bd114a21b43ce806d118649f442b821b0d6a1acc49786191265215e436879d1e1a239c03480672502044c0b681bd11b102f644e84a1019e04fc9ee84a10179048e1248d1481970c441cc40bd819602f40ef889d0042005c091963a80db032c010963903161b14002806d00d2589c42b491f9ffe3b341258ff4919742bc875824f1e6522ce356856b284901ae03593df201122c62b28f84915f159c91e48a3ab164072369cee504923b8a343c15102963f62183c62711450a6e2908444815714840be40258d5646a2002c0111196005c01180ab123e0014ad28225042a0b340124005802202ac48f829b000a259a012c06b00d241044bd82f9214d001600286d3119600440368069004a005c9f180011a8e0c1c28085730d0e16348bf89692b12083c10d941b12bd229e36e9624914b033c036806927aa140a058c0b100ed228632b9240815702ac002429b85360012066c6570b8253aa002c8d1019a350c45980051162229c491856b1b9a3f8480c96e9114a0efc45088ae9247350c459800517be229a002c005124524e635a8ed49247032c05e806900ce5b9a002c939000a234461981130ad601b403496e91b9a385c9ed9019077e1abc99082d7125e248ca6a89329273019c0348173186646dc06681bd0226232c67a89a128e624e2459c06900ce22cc0898171098e4e3a002c069000922ce0668d43098e01a44598005116122ce183857300da01a46a384c712b2239c2c6800500da01ac0108017024e22cc8129001195e22bc30094389a8701a40338c25019602f46a949639a864332066c8cb019a032c31391b106fa36a430d896306aa526a4b1c01100d649fc4b14da98c4e53b26a7d0cd2152350e30090d299e71704aab4cdb8ca65042657c06d00d64d22652c4b713f930ce033806902e11dde160877697ef20f4ab94bf38d561b9c64f945897df2fbc1824bd9aaea38ea22cc35108b24cf4a7d4bcf809601f25ded44515452df631d91229687023ca1a4b398dea0e6a599cd7724952c2e245969a85030a047d54aef80020a9a568c08501163e722a2c545091a571252dc2b11cb528f6227823c93570d2419e49958ad613aa4bcd16f09d125cebc384e6879f134c02283ce929b1b94353893d898a130c019491b809a08aa484c107227d241630d862c82ab159425e930f0d82161c0aa84fe91e744fcb8485f891db11cc73948eb80a608aa460c6d90dbe2fe2456c1f105660972446c88d032a067481c488d9ffa40d2445d6951dea065c76f48878bb62216134864a883f0d2413582a28477107cb8b8611006208ec0608240838730f463d83c7192903ee07d81c314a1220e2e0821b0bd922062ec85db2f0d21c637196530bb24e8c32583352df521a69ac86ca90bf1ab46a7485b86d621561a3833c90431b3c8bb944e903b47348bc4497892e46f240dc50d0a122bba390cc6313f21b6492e47158e1603bc2138c448cdf158c53446678db2471a304ca930ac62a122d3d6e30269)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139635686a70dde1392635d687006531a624984a301ad131602882a68987130c26284471c5a15424acd68712b131962b784eb09ca138c1ea8bde89d715bc25c88e717be0f8c27548eb853e23ac1514c5d914e2a22581cb031051316e35885590aee31f2628d68907d63f82621c1bb01ad30ee2ad8a98980715842af8c7897830d24b1445af897e16ba44dcc4314d519be44d866f18692eb616b951e969b25dc5694b3b828249a2578c79d268623c24f2c02f1c590a5e2b582968edb1db453795cb147d2276b119259069e06f4aa4487186963e1200bc4ab002d1db60018a768c5b110c32445d7a3ee5d2a2bac575169a15d46018bac8aeb15d41a88b3b16dd000e2eb80030eda0dac903406d8e1a0db41b7849f13e1008e15191c311d5000e2eb86bd25b6175c00180230eda1b8492b806d15e1008e57889e500061db42eb861b0c5a1bdc44e856f0aae12d4bc086bd0d5a1b84033930d0e1a5414011887126120cd4b7988a50b7e25cc1df934b14dd2bc65378a2926ae29ca4f2d4950bad19de33b870c8edb000c2eb8a6f0c3633d44f28c3915e230e40338a670cae1db2578c0671782195cb9c49e58ade18b24b0c2c10045228635e870d2a0a06ec24e930d0e1a008c16087228baf29d42eb8a6f11421964328865714e628442f38a669143175c4508a6f00062584b6f8a1092c34b2c53548a1914233d45378067145228445368559290922862eb80030d5a476c2ab8067194628a2440c2d7209d175e53a8c5b18ba22741a4888118b6317444e83490dee000c62886ad12c22794578865b0caa30ec6338dc3096a38ec90c83290c52175c5ef489d80061b8442f968f18ca2284461889c98cb000cb4786e110be30ec32d865315e2319c461c6c51185316e00186e114de31746328c5b11413196370865718aa299a62fc3bf022648b262ed6a714dd316e1a6885e98ab000442f4c538d8a3a92628ccf514ea294c53686c526ca4e0a33bc6770045312e25a85ae988f239c2724c438aba299a61cca6d0ac2299a61bc0c1235d077606180d303b916762ce80d6818f031c4d04c33abea5a849184c0d877e2f16a90876292f3570c1f54505836e141246cd7811789216e386869910b52136b1e85008007000c534432b842e4ecc16688350f06459a001c32b109a33d4001482f897a4592001d78100061af4537882f0ca229cca96930d0e1a0dcc24f80d6905f20bc033885d23f6086ca7a8a28865733d461c884d000629bc4bc86bd0d52360438688d92a0a0cac011497980ce2274b9c48d99b0215c47c2484d99ea213446c4005800a25e25a1c00516852536002894c927b001449e4973800a25ca5f9c00517e52ffe002921a97bf0014bc34bd9800a5b425e5c0051ee92f2600292fa8b5f00142d74bc5800a2f625e1c00524e927c600289f0938700144e14bb3800a49c2576c005230914be002852e95d30014a2c422d800a08b2569c0052a752686002957493270014927497b800a57ba4bbc0051bb125a6002959e92cf0014a99495f800a54e24adc0051dd5256600294a6926700149bd492f800a4b02491c00525cd23fe0028e7a81af001406b4033800a00ca473c00522dd236653a800500061b14a96978119ea239c537882f11b21944539930d282e1c32473cc3914de236432b8a66918709ac46148d980ce217443786cf1451234642188389187008c38548a58bb2558a2cdc005261a110478388a50b36099424f8f8e914b1104783923904161a5432148a18cb25baa44ec6570ca230fa44dc56314cd000e6c08002905f157c536472d8e5a464a2fec21b0b820b5c8b19464800729a40018a3f0c3629ac2558a6f00ce29c451485c122c61e6c9fa45e7800a23f440691db093e12442319575105e1922001ca690bfa000c5358a6f0bce220632c8a108bcf29d4bbf8a6c8bc3179ca3a40038bfa000c5378a6b0bc22136a778a748bc300142f0865114e64c34406884d093e118c32686491a7e099434a89f103761c32426c65114e600047c2480d800a4c34344868d0e1a1c2c325836103760b046e8467584fa190e160870c8bc3156c2f046259cca18a22fec49d00051786033941114e90fe63629530802f5cdc2f088c88007299c534801700060fe431285fd14d60f2432b88a516d612ac03386430ce918962b1806718a62f2463384ab085a53dc5b385c50c490fe635e86a9261a1c34a82836f06da008c33b97830e4615c2001c017000630dc5e08c3518760fe461f86510ab6019c3b6c85d23f64fd2391c0051d1919de16086e104161c8c5744003802e000c6218c470cee186c62446778cae15745e18bfb00ce2d8442e87ab2d01189616f86bb2abe384a001c01700060fe4312950718a918961e486570ac6229431286758c3631aa321c5c105be1aec93745fd978a22945e5400398a612ac1fc8c67000654121fcc6bd0e1a54140dd929700471934011864a802f005c533431f800a4e249b381bb0d861b842e98e65185a5a748d58723088a4b04a408ad32d5e007c1fc86f51b81005e3b68017063e18a4361938926ce0db422885fd1886315c5b186b51142565c62845fd800a4d9c1b6834f0aba17f4625895b16c20b7cbc08bd91be62bb41a580eb2ef64a5415145fd8bfa1b0c44e8b6b0d6a228432144518ba63994b4e91ab08a211122fecc710b8612ac1e480672702) (q (ReplayFast.packedGroup 6 0x2e5a429c6b510a513560a684d5136a336c35a86cd10da1e7416b88c707464e443648f3d1362186426588b713710e8e35a86cd10da1e744638d8f10d61e9c16b92fd074526d626a86c9029a26d436d8bc50aae15bc6518653135d13560a684d51aaa392c28886b50d9a21ac3d382d726420514aed8e689c97144452b4d5589aa336e35a86cd15e221b226ac14d0a2e1444545814d0a2e1ad436d86cd10da1e7426a85570ade328c3298a7c8747010c366886d10861b6c2e18e9d2302084c11a80f9074635546ad4bc58d6a1b34436879d09ab4d0c90c414d829a28dc0a686b50d961354396c86d0f3a53d410a8a1e89ab05343648313178a000435a86cb10ea209c436879d29ea231c107821b022636c455790270e5a13525e2c14d14c1179610d94f4829b17944d38e4b0bca2f1450586d110ee1f2c4398781059a4c4c10a8255029a3faa5e2c5e5178a283c2f28cdb0dd6546c5164cdb8bca1b6ca0885571f861b94000940c978b1b241898cdb03c21b2418985e5178a426a75fc6511465283e5078a329c9717945134a0f8b86194410d901690431ad4a7a86710492550a2f2c5e51c9620824edd1c1239920864108a0f0d6a1b2c436879d118e044ca8b88f12e21208650786c90626276c35a86cb10da1e74463861515e2272c4108ebf19ea5c5275fd48b1cd333d454a49db8d6a1b2c436879d13b6336e000872c93b7231ca2a95a913b5283e66d8a0f03c21ad436588770f9621b43ce86c9062653d430a8ebf0712092412790871e16090c00e807e941f1ad4365886d0f3a545c5074cdb99b6083c9fc4cdb8d920c4c30a8cdb024a40a44e5823721ee090c4a3820705425b642fc4cdb8c2a336c0f086b50d9621dc3e5886d0f3a1b2418994f51d7e00047344ebf8d6a597441082372cb6071c75f4e698712092414f8203210d336e35a86cb10da1e744638113204e324e64986db19b62952725c6230bc937766f68244996b0914601c2c31c751cb673492788803100431445e58d6a1b2418986cb10da1e7439685e518064e444634c038d6a1b2c436879d118e044ca7a88770f9612d44788e4b122e07844db8dcd00fe0e241278f0a8e3f300c65645e58d6a1b2c436882d0e3d133635a86cb10da20b49c086510f3a1b6c2f240158d6a1b2c436882d1c364e04421865110d61e9c3d9879d0db63a4ca7e84cd00291cb635a86cb10da20b452e871f8436386a293d39f060514963968aae89ab26ec5538cb51505133632886cf10d61b6c35a82d7099a3a4a259d18707de391a023c4d51042377200ac0471d3a170c36d86b505ae231c109876325fa0e8c07c80150e3e1e3425985250a4e56747448971056e4c52725c79d0db61ad446381131a3623c4725459d8b3e1672267c4cf116d3f7e32a865315853dee7bd83448bcb328c2ab85e49fbb194c5094f8f97aa2b6a606cf8f14f52f166068a268bcb4fe41df85e5178909e606d82788307009c0c14da98b9636a2063c36b018d3f6e372920a88b31acc22c4fd981b659d2274c34909d12b460438ad08eef0cd43bb4533897214ca574c6e715d13f5636097649127068444944578786115a7e8c34b2bc93e1e36d8f869f9f066c9e9475182a21d427e5c56925d90ad607296ac83ef0ad40fb4fc78dbe4d6a57ac81b15e93e562b1911e9e733e547cb4bb39e722eca569d53715a526de52e89b7038a2a8a606ca31038a269a584c6d110da1e7441686db0b8630349c0481baa8a206c2898b088e5b2a0c3968a9093f7143428c89fa8ff30f1c5b844cd8b86460426687f89f8728b42ad8a2e9f7f2e042af8b9492470dcc1b88922953b2a742ae8a8287fb0ff436384b52e8a48b2591cec324b21d0c5914fab8ad63d027d2c37126cd208632f88209f3f12f42c394d69f3b044c4574f93951e157c5524f8f8ab229f26a8cd51151d3e2e548856315053dfe0ec81749ef3167c69c4ce7a84e339a6dfc185177215443529110977306142a9495f869636fc36b4183869200bc00d8ad312be098c0c180d685cf47342a8413b85ce130409d8183022127664ec8bb89eeb062c7b5c3732d413d8e2c8871097072e5c2848b829ec328ac3298a369c8712f48b9854d1c8653342814f418d8e0ff425a974524313cfe01784bf2b4d3cce54a8563150d3c3652b856314a9117622e8a2c9deb2a342b18a7e8e97120c3a54ef3a43e497a5a6c34716993bae515856114613ba636c8ee897531b6436d8ba89dd31b6c55e4ee5945a158c5154ee38b0e5e1276fc1371b513b462e284ab0ec530fe07482a295e732bc92b4aeb987e2bac3298af2987f195432d8c3e9a0721f48ba8db306aa16a46814ecd8b961b1c25a96891fc20f5c5f94ebfa67e550a75ec0eb0545312e3568c4a9d5b03acb6c946901513a965ef92189d1f2a642ae8a7e9d1b144c5514e7b8f361e9c8f8467d8cfa135a737c55f155539561a48e4f9b7e0a7a725cca71d2527ce28c850d13e5391e2ca8e4687170e2c37c4e39894a12547084e2f83761682709c9470c9537ce508865b14cd377655285611501376650e865b15013756aac91cc9ba3559c90e4dbfa9a60a8a6d4c5cf092d354e24f849101ad078e06180d303c535462b18a809a87194c21694f89a7f159437c420b84161932666c16f02e6012ca484caf896e159c9644ca5817e030c2d04c7986965d7243dcca510f5) (ReplayFast.packedGroup 6 0x149600a814d06ae136c2758a91154e14242af82d70d6a0864990811511f61b3443b87cb10ea209c43587a722ea363c107813f095e2af4a27959b2bb6525c15896590471136e00a8aaf09a31ad436684cd90da12c63ce85e4804312f4362802086af005410c83570962133435a86cd10da1e7416b886b0f4e185455a88212b660d3c7058abc899b1ad4366886d0f3a2a0c463882d10de3e2c2928aaf1522134c32b867a8963336c1abc01504321ad4366886d0f3a0d5c16b886b0f4e185455a88212b660d3c71d8abc874717e435084e686af00541ab83a3002a1ad4366886d0f3a179464b43a38cae2aba1abc6b50d9a21b43ce88c702260d5c2928aa70a122a421abc6b50d9a21b43ce882d10de12d492b922d099a0efc651867b2aed0b7e34084da8433005453040ffa04e0f846c482230009011e28484ab234a1d8c1df84d0802b0d5c023814d027e00547b883a30432127416f8a1514321ad4366886b0f4e21b436d85092e4203fc50642df8d6a1b3443687b30db619547f19669194503fe3d9835112e252740ca80fe843305340238357002a0e8c10c84b10d6a1b3443587a710da1e7407d882081ff1ecc35a82df12e218cc18180ff0956355a258c0010c2a54942b486b50d9a21b43d988531496291416b94ca874700540238357029a12c41d1849d0c4618f47b886b50db618545328d9b0caa206c52a86db143a3b4450b4a558ad229521d1cf71093a1ad409f83a30db629946cd8655142929962ab885114ab391c2ca9778936b188c53644b1829a011c1ab8015043212c431e471fa39a12f4b4c463d8d6a1b34436879d1b1e231c08a81190c7a1ad4366886b0f4e21b43ce8d1e8c7b185435a86cd05ae21ac3d3813f120e2ae445b84ad042218c611b8d8489631c7c257c001095e0a96048808d054912be00086c52f023daca9696db01ad08667b8813f04320e8e35a86cd10ee1f2c43587a722ea21b43ce88db152a231c1aa959b0c7a513ca7f95da843300047b8813f0c2a54942b486b50d9a21ac3d388db151e2a2416b8d8f116e084410c8237096212ba00ac357008e05341d1849d0d6a1b6c09f8631002a487c6cd43a3808e12741d1814d008e0d5c00086b50d9a21b43d986db027e18c400a8d9b0ca22924429c71f2d6d0e8e023849d029a011c1ab86b50d9a21ac3d3886d0f3a0e8c32888531a3e2aca429c001217a1b14bc08f6b2a5a035c05182a70e3f083c6c743a3827e18c44298015977a0e8c00a45d78bae3f821abc71f0d6a295453286cd136a21cc41e83571df9295671d834f0d6a1b3443587a71dfa08dcaa149b58cbe3bf24b2d7790a991c7e023849d0e3e4dfc36d86b51b36194452e471f808e18c62b78bc4808f18c40a680470d6a2fdc52a86cd10d621bc8ba896519b633d44da902b0c2a1c7a4dac6db1926328a4b2c6b50d9a21b436d8b0315e226d238fcb091902514c63d46cf8b8a197cab946318d9e1ad452a86cd10d645d40a680470db61b245fb830d13063174815871f194633d42508a8706aa513c31e86310c5e197c64181bd2226453489c8ccd0c2a143416089651c71317635a86cd10d61e9c436879d10de33d45848d1f19012c263298c5c9307260c7f046cf94aa011c36d814d16121b3c4dac13f1dea0e8c4da4b098d6a1b3443680471fc22c244c1d51113052fde2b28e330b0e47347214a7da9f6171432f8bf710e5295653e8f0d0db61ad452a8d9a9cd35334a1b4a7d99b6011a4c1c56b037f1ab4000927922d206fc03c4047808e1b6c4c194e91946194c53c850914f9260e35a86cd10da1e7436d84b5099a328c329898314f912be2578d8493071b6c35a86cd10da1e7402384b5099a328c32985131306188c53349838db61ad4366886d0f3a12d426686cf9a36328a023c0470db61ad436794e913063a4c38f865514251b3e367886d0f3a1b6c35a84b5099a3a4c649c6551fb915061df93d6899b155c2a040478d6a133436d814d027e011ca748e930ca61b3c43587a710da1e7436d86b505ae363c46380430c2a29e408a88d5150208442e29163046e12b46c240478d9213341868c930d6a000436d8b0f0c2a011c7498d8f041e57ac8a6862f22a1152ebba8174808f155ca928046899b324c35a84cd0db653a468d8e92899b152c2668a7e96131e749a192568a971b6c329871f1946152c2ab8b09194d1c7e36d8e688a971b6c2a58ca3002a1c7a52ac65314a92c3e000968e93072c3c6cd46338d6a260c319973695ab194c56a4f3b8dee58aa4b5c8dd12d539a632985631945392e2b08a969a3f0d5441049c99eaa3d6431d8f3a93774e7415349b5936a127468d49b5802a1ad436d8e93093a3bd21a1c3491f5e0d0c5ef44eb92da362427594b08a330d241a1451787c222ba1a1c2e504ce477c1a189c889ab12dcae98eae829b13544dd84d5029a1444548814d0a2e146426a8aa714e63f841df856b1b9a3eacb748a83156a535455744d589aa26d44d34b6f877e33424dac4d5029a1444516814d0a2e146426a89b516de15acb748a2896df3dc436d8b651dd62dd41ee865307fa366c3598b96936b053428b851909aa26d47f08cf5077e392c5b38d1f16dd392e7f083bf19ea3eac9479181146526d636d8b9516ca26d4328855719a2366c1df86b307fa2e5a6aad47119a22e824dacb9516ca19447a08e172b32))) (q (ReplayFast.packedGroup 6 0x2b522a7c5650a9d3f0eb0690c89f7f57a413d43b18762389a7d5caed12993e763058d469ec3537cb454f31894218a24ffc9ff085a27ba47ac92711ea3cc27aacc690c5130be6058c2f085a307a713d1c31c4d258636289611c75378e284801697072e0ca084c9da6d232724b0cde312c21c2a33ac6e1261219d27a0c36d26cd2e0e5c18d9a9e7b12ac60a4f3581820b04727847105453bf63618efd1cc93cbe54f855d15093bf677e91da9e53085ca6140cd87920332292ce3b06da0dbc63445178a2e1492786c2430406081c3254ad78dba1b7c56b4efd8a7a1c2a768c0d303113b1ebbe92f68c87190c6f141279932049a6f1cde30e193afeba0870c8e1f37dc3874e97a4c21c32326c64b0c9a1764222470f86f61c3a5e4c0331792040427f4de39bc61c2a687cd0f28fd338e2d38ff2960f2c1c6714e938056587424c83ec930700cc2218bd88c5b260c048806b0c5a00ca737c659142539a67378a9497071acc35a8b829cb3159c8a446778cee1c2a721c3bf1f95382e9fd8af2838b298c0e28aa899c7326c32d8b2c98af1b6436e8ce298032c5c6424b6d980231cca738b6c84ef034413b8d88939331c4620842d18ad08362e6820d139136be2b997329b1757dc93281b7067d0df619e837d1b130cf40d991de9aaf0fbc3244d55985e0d545d341439f1a050c75a4be18aca2f8269fc56f1f09347e32d8a7e84170fbc68f820a995b3c2c6569094998b0354a574cc1897e508a5fcccc51982197c6644bf197e22fe21dec6970d2a0ef2275cca309d5347e2ec86488e071ae438197631121336eb6496c72d9533361e28b80997712041f94c99999a326465d4be18b0e13f25d8cbb50a1a2cfe5f08bb106a60d5459f4c9987860f1c64c4ccd878a0f1c63f4cbf8dca34fa656c40b212d082e20283ef01aa082a649d5f7265a0cfa21fc43f0c9d2fb636f8bec876b0ed42804c8b995a0f0c6454af9878a0f1c57c4c5d878a0f1c63b4c519fc20eac62848b991724daa61ec5f70c512c0e58184fe987702fc1bf4bf7a99a30b41f74767988a140a3adc195032e1d6c926876696fb478cad3802f2525112ea49802f08952dc61ac89be96cf0eac8ea48b7916e2d7a591c6e30ba616ba58ac9772bc526e611b89b88b5f42d42d7803296130fbc8f049c79d8e092476449c193822c4428789c69607034c69b4af1805e0fb2553d511152301e494d924729a5299697f879294c317442fc4a5584063bba526c56f08e9292e2b591d8941f43dc0a590468c7b3ca431e49f19e62102479749c9aca225ec6d747f98ff22dda4c1c64b0c9a024c0354971a7de4fcc6c58f2292cb01641f648a392ca09344514965a012050c8264637832e18da46bc4632a7922fe1b689f0917322e412689c89173443c5be9126916f08dc61e485390a63cd2433c2171e39214e880840b2209208606080d103bd1d8e207840d1cb2093c86a472d81de020231ec63d22851a0606a92f08cf72e1411b8cbe8c7b3d5c20591468c671df412a45e990c620c41e385e90d02496a292c525204d186646b88e28b6715842ae8a968a4b25b41f0856f2baa51fc02980051b12261226dca410aba291216dcc3b1519053628985b323e645c200ac14d002a28da15cc5871c6612f4734414d829a0b6c00a82b9093a3b9215cc14d093a00540a68f6105710b6e00a82db029a1b6c7b888f11fc2044cba583571256260c7ef43579456157451742db802a28cc0a6849d05b50d46b6f8a0a85b700540a682db1dca23c47f08113077e510216dc015029a0b6c24e814c85b70d4415cd47119ea28ea0a6c2b909b600540a682db08b905361ab82b909b6005422e8015029a0f841e0820f146215645178f9d1fd50f064b6902723f2047408f8aec86af0ae437584db002a283c16d96a71f7d0b6e51885130ab228bc9338a288573005451883570a4a005436d86c905720b6ca088d9b13f2142430c954a85b7005432a8a0a85730d5c00a82b90a1228b215cc01509b60d5c29280010da221ac8ba886d0ffa28b49a888b9117a046408a8623145218cc26b83c10c2a28d42e288b705b61c6c3b487890fda0ae43599634857322fc3688875104e21cc41e886d1086203c3fe827f144a0ae45178b2314761b147b5952d1aa50ae6227852114aa28ec74b865f0c0a10cc1bc82b9262a1912319c4a9095628bc2b486152a4a28d451d865f162a0de42b9896501f514961ab80150db6149427585278ca25ce21abc4db1ee2136c00a852506ae2e5466883bf13150d5e28983570ca237345b3435786ae37340014525802a1b6c75f941089b7005477584db0db6005431985270a4a194c00a8d9b0d6618545c14633802a136c29386330c7a2dd4289923316bd18f692b9233245a0efc51886db0ca6219c3fb85132ade2d8a319c6db022624ac3298b750a26188c5af4527802a1b6c7b0941089b7005477584da8a4b2dc42848b7489d7543c5c044db802a0d4436d973914650d5e36d8d55096a24ac1df811309cd0d46328865316ed011e548855f154d005600a80470d6a1cb43664219adbe287a00bc7fd002d011e1ab801509b61aac10c80470ada0d448b48a4c86a31ad4366886b0f4e21b43ce83511041011e35a801504321b3443587a710da1ecc6c7820f05ae4c840a6835709b613ac5488aa70a12149452686df06a225c4a4e80470a4d) (q (ReplayFast.packedGroup 6 0x7cc10483a32ef6188c729834b029a09a4038861501da57a412186ab0d922fac188802128e20eec6404021a3b602f40ec815f004215c21ddc6150d56330c6638c63046e32fc6558c83085a232a0f9c61501da01c4aa586cd10d61e9c439883d04120e8cbbd86231ca6053413495e904861b245f5831103e6194c61a8c7b0a261b3c63b8cf5190107ce33d8cb103e6550a1d1c61501da01c4aa589611429053603880ed0412594414586152a960534366426981da57a410482692ef6394c30a824312e109a630a80ed00e2552c365814d90da1e742a9407180e2053428686231451053607686152bd2090c104814d01da01c4772861504d2188c51583c3145109a6134886d0d960c3e3598a3484d31e743fe84d726aa282a0a6d77b1ca625c205ec0bd1fa101c635a861501da57a4121820905ae01c4375951b26421b3408c811510da21ac3ce87fd0f4e53d40a682692ca2188c1df950909ae12b41458dd9046e545c10888b51b090a2eb6c977a84d31ad4366886d0f3a545c145977b1ca6188ca848970829b1ad403886cd10d61e9c43687fd0f3a0b5c990811502321baca8d80ed0c2a0824355814d2ca2188c1df8589061e135c4648269095a53d416b86b52a2e08441d1834b131a22c4522969f15350e8e6ec88b50c610c3e28686351be629c44c6969f147d053635a82d700e21b34436879d29ea4c8437586e90c2a03b4af482430412545c0a68623061e0a2e7ee8a1e829b1ad430a850d0996134c31195ab29ba29ca038c0ed029a1854af4824304120a2c311838100e20c3ebbd939d12e101c61fc8a11143201c4509428b8a1a14244da407187f201c20a6c0ed0c2a0824355814d2ca216241458f330aae158c6a8969f27162902145c20901da0534b2885890c461854145941504d10a2ea388634829b0b5c35a861501da05347c58d51099e4c820a6c61501da08240a68623282a33d4134c6b50d9621b443587a70ffa29dc55c8a87078608dc1fc830f2a86288c0f9c1d9069e55220a6c6150a1a188c5388a7319ea29f431a4071878601c2076c623051608241a580ed0d921854bbd88fd0dae4b2c9ce820317d60c44316814d072e0d3c0f982690746144c5af8b6916d615d4a7d43a396ea229c5cc85750d9909a635582691f0907ce35a82d70d9a21ac3d38303025a0eec0b6414daeea41f41d140718ac21b4443a882710e61f9443687f3029a5ac4209845f033601c403a81f284d31734b2882691c3a0f5cbba84e128f518b6104862d051515d632985748c5b5dec36b939d040625c21fcc6b5236a545a145c0ed0c2a0a2c1fc893d0a8219cc35986b51dd618b22a0c6cd10da1e74a8b95231dd619fc6cd43f981da0a2c1fc8bb114260fe44dd85610da221d441396b10ae61b4443987e505160fe4a0885410db61b7c56d881d2af90fe614580ed07f1229e35986b5172d0fe63689221114d0a2e30a80ed07f20a2c45b8aeb15821734b2886b51daa044c92b95ed0c9122de076851314310a2e32d821512fe144c57588b714aa0c1c853828b1f4d25fe5ba8c8d2a2e4884a7d43f987f22bacb288a55233a25c21fcc6d110da1e744bf88730fca03b44df8a130da221d441388730fca185432996b10ae615045978acd0da221ac3d386b51daa044c92b8b1b046e316caa183f9166926fe57e8541aca229542a049bb81da28624bfc2150cb61954a8b8b79060e431c1458fb092c34baca8b493d9432144c0338c3919462b02453c2152a2e3bac64744db86d638ea076c6230ad6082435580ed0696503465f86e30d3657ac2fc8079053e491c1608e730df903b630a86ab0ad608249c580ed127a5d5424495fb15e623c40898cf5251e59cc56a84db28e22942076cfe10d920c4410480ed07ca2fac121802d024223c22c4c5cd06c241742528fdf1342162438840edac4202049c380ed1e760e6a316cca3172e144c5b4457590de229c43686db1c9620a2233c8c915410c3e4df897f15290826104830f00020054b2886ab1f0a119c8f0430f8412005436489610c5a0c3c52a8623061a00044c683770aea26ec7e1430f8412000400a86e30d565a341874d578982313a4b0cd8104120054777826b12c20052627c6c52b6252a25d8c067187250424c1c1b501ad082630a820890370b946274553942a545c5164209802a59447f280152ca2188c52a86c9061a4174355862d041257a48f78ff30aa6206c4fc897b842a363a2a9c8b10aca0d342a9804f17d5082600a96510c462954364830d20ba0f5c7f992571aae00541048ff324ae00544bd928f0b9a59441eb86cd10d645d4436879d0c46044c2b38c4f09fa15cc5d889829aaf2f7cb108bea976303ec9114983a50229424bdc0150b9a188c6ab9186927b3b8c187462d9fe61b2400a9651061a2ec4af4862323de18b40278fe28aa7260c4bd893d0666154a5d8c6c9002a4174b2883d707ca3fac1868fef12ce2ec27f7c6c9002a41742e6965107ae0f947f58ff30ace0c343118fef189e3a9403f8fe29fdf1b247f74ff5a99e03b40b74ff3861e00527f7c30d17613fae00a965107ae59548f0467d8cfa20a25d8c37701f644ea2bacbb10ae9313e52a974293f727ec627851113d53f9623091e09fc73d5c868824f22493f7e8c891e09f1f14344644ac38cae19645614bd397a6196c56c4bd5849258ba56acf8f17aa) (ReplayFast.packedGroup 6 0x28ec36894110d6a005c43640718bbe1db4618886d0ffa10fc038809d8a1a144c5454071986221d4413886d0ffa2144a38800100e216b462d8a2f1486027449c4071986221b43fe879d2b6e0bb42f0820f137601c221fc0a50d922ff452c89af18b6303a1bec0a5002a19f42ea800114810d466d78db2843317048b141ef84d60df2052c4cd0cfa07bc356856f0432476c1a8867d043207bc2b786ad23b6133405285c30db646041df86cd10da1e7433e856f2a4208d416b8a3a843307bc33e92012dbe086435a8a0a84330294b6f81ef043228321a8c6b5147508662e186510aa61b320f7c0a526ae292c05286510db61174518951914590296266867d04320294356856f23b62af405286ad043219f42b78870814b086405284d1146d029633e85e70cfa23f40f7826b083e10fc95280a509222d320f7c67d093a0d2c5208be9099a214451d86b519461334366886d03de005e5288a951476005c550421986a2086433e86c90bbe166c2c486970d861ebc314459b899a166a414c6c50b110d461a884cd09b6166eb6f8a2286a3133452583508a9b127c46c43518bbe0d4477996a5143d0d461a8854d10a21ad4b6f86cd15ae283450a8a17143221b46f18ca28a9b19f42a6859b185515362ef8ef30cb2166c51144cd986221b441684cd1c36083c488867d148a30c4436882d099a386c107865112220d2c33e8a7d1086177c36b977b093a095c0528e8908521264238876d25d2153442f869d1d591536618886b22ea21b436c8ac110520d2c35886e50df21a3c2a6818f0ae600b49098fd106b206f4b348bdb178e52aa560c45d28e12916373834b11fa1b5cbbd82630146124423886f912ee1a44aa48b43067d274eba7935d2a91133653e8a37099a30c2488ca7d186221b441685df1ad6386c10c452992224dc2274c44113a613a43508528948729144d78a42905321444144a7d8cfa17541a58a410dc6217c5258c3110da1e742f2867d0d9228bc53e8b7f18b612644fc4a7da832316c5184a65910e23aa520cfdb0d1a48e22eac5df148235ac2ea4a4b893a19f2520c5df0cb2284e5058d6b1b1d2086ba7931b11fa06b44108c68935f0f1c7c7492b805e062a339c6b5175a14264d78509142624ac3394a3f8db22fb2339c67d0042329c5198ca30ce61b7408992571531284e28488f1022619f40108939146526fe00092788a1314244d7c3a9002914264d7892b004219f477a8aa314662a342849513282a1b745598d81153126be49580210cfa3bd44d749bbac5a521a4d7ca33194651c436e8ab300d22a62495c92b135d26d649c8b94925719f40108a3312561ad400086cd10da1eccb5b898d149126be1d480210cfa29724bfc001069919f633e84d1145525861e28c489257347c50d4673925619cc33f9320927b1c442dc839891971aa466045b38b66303226ac56709a917663568d3e887f176421f40118972004245bc6d91a05105e3548416914f1b6c6a1487b8d4a21ea3f2c0bf1ca91d2e15e874a8cf7172c76f4589a61a01b22bac1d7073115062058e8489d713aca08451184d65a0ca0744d78d5a54d21d4c51107525dec47e80eb11b10ea61d48540863f360418f43a9ad4e135c1d48ac28a8319ec28887e50042329c2a086b516ee2b24b3e8b450cb63f1a2a0c0210aea329c6cd85410b111f96364870786d65af41a388d92d6a0c4436fc1d7072d19ee67a85108b131b7c56c457597a61b3416c886d0f3a548c50d4553a30221b443583bf2c65144628885530cfa2a1a2a9c5530a2314442c486c90dae5dec2ba831126365d3c8eb80e9126515d633d96a70cf615d4618886d0f3a195cae585e5167919ee2ba8511186221b43d98021194e51c401085890dae095c52496850e0d15d62c48511186221b43ce86b10db2263433d86ad2716155c3f285890a221b5cbbd8e53131a19ec356938b0aae4b2c1318c3110ea209c43591750d621b646cd8c830dae080c0108ce70aea325c6428b77280a15dcb11862f069e3d24aa49199221115d647e8653173e33542bb96230aea0d3c63387f38fe6552233dcc3110da1e7435886d929d219ec3f2cd9b0ca2195c2f28b788cf753a435886d90042366c68d8aae8a23162436b977b114e22dc3f288cb0cf61ac44d7893d0a22045c10d94b2927b572c5e848cb8cfa1f962c486d72ef6229c45b8021119619ee356867b0fc9232e9c89299149122de364826306224c6c0ea849511fd229ebbd8e5311fa1b5c0ec954905824a8471c816c8fcb0d2c36b977b24f2508472987e491031ab433d481d818230ec1cb481b9af6139a3f9c1d118d11f9653287c08cf71b8c52545898042162433d8b072d4d19f632b96a68cf71624a8696a70cae284a2c4c0211566008450d8589186221b43ce86b10db2347c6cd8e8f042a4ef22c4c0210b1118c685293ea8c5b3c6420590cc8b133bd468f94708aeb144cb58455380422aca26bc5e51585133e10d88808997317464544adad464e8a22fd4f514750eee2b1850d07860eea209ce590b2a20721fcc4b512e50eee1dd886d0d9619cc99b43bb8ffa19f21d1c5450c9109a649388f51e3d082657e851315d507ceaa78a60829b475c5d740ed8cb651c205ec5cd103501c65f188c917b500860768071145a185407695e90486082435583a32ef6394c01085571aa2476411b87928043)))) (q (q (ReplayFast.packedGroup 6 0x43e42d484830336357217dc375125d0bde10a87f4816f08841118faa808f155c42886e5008e2ef400b9595241e0bdc0238bbd002e565422e85e50f4220c49d9861b1f25011e21f94e90d56155c17d9595271659a442886e5294a197405b8e6908ba48ec02389d50f6a47eca8b42fb887e155c42886e5281a0d2c32e86ab271659a405b82fb1cd110fea7488510c42565491d801484c325fc2ca8260816f155c42886e5016e2ef4a0686151f26117411b843f06920d1c32e8c0f26fd10fe2ab914910a102de00b95950c363e4c42886e50aae483c375843f0cba0d2405b9668887f117416b94e910a25cd4abd804685f70854ada42f7800219720eed50b14d104460ee8e2316860bdc08842b3845e01e214cc6ef0dca1b8c373844f04fe0acca10843f044217dc14c95e308ea0bec21491e3130e23e496a87dd2cd61f043ae89370902010438c9054887f1bc434d85f908de0a9a159c6f1053e1bc415185f70dca1b84227827f056649ac4c3919900f21f74b3587bf0fe224346bb83a125a21ca43c987ef0c7610fa159c27f05651d6e3ad876a856749ac4c380792cd61efc3e0876b0fe2065407289371aee18ec23e82b30f2531c63518e3b066a192a637cf852c161be22f7c3731ec50bc613182a28307060c06b818b04c63c5216fc2f1285a1e8c2f7880305bd31b632d885c98cf03846ae4c6189f6140c260874898bb18840014c598d761adc5d54bd18c4618545e88aeb1af931262fb83e698871524b294c3f8912310a595c6b319e653ea0a1c1430b4f169c6714a3d803a59e24ecc0891bdd224e29688928eab434c89382871f911d2e10d8215165507c600f80310dce1b8c3709491187e1e4c3a580790fe20ddc92395e30f7e37940f88511166209fc3df8937267617dc3c787dd085628f44af474b8f26018c37886e50d361a4c37086e30dce10a48f188f91eee1d7404287c1045e24dc30992f30eaa18044ec874b072e46644864c3f8dca1b84371932304864acc95887bf0bf61d5403c87c1090a0344044842919064bcc49b88f9093a01942d0874b121930ee0dd892e986b1ae418095bd10b12fbe16b823717de545a615c237181f545c1668d44981b19549c94bdb97b65d3a5f6c3592ec11c76166871c97d30d1c13586d711d60804755471d842a0a46148871d2ad12f8e78b90c3081a431a5e9c65329e507d65d796f90b7207d431e4bb384462eca4fdcfe113f52f463668c310d6631ba5e3c77b2b9100965e38bd30c4200945e8830c804b0094ba78015178e38ecba78987178203ec5f14025978e38ec31080250186111417a877b17b65d3c4c38bc1176a2f8e8778f4f049a44725edc311061a075caa44025978e00945e9cb312b91107e51c8237156d00965e3862117a20c3431181cd047e38ec31094d30bee1aac24284a72a2a107c777937515ca2ed401291a7226e3d3c89e909324a644ea5e8c62319060d2caa486e3090a00945d74bc7abd64644b284bb195ba196c5eb4bad844608840194b9992ce0d125cbc987233a17e250cca192a912dfe07494d296f331b4639865f18e12dd630a862307dd2dae35385f527192da610d821515c52d7e1248f42966b44a487e824d1ebd2cbe02a82a6914f15744534b1b86ee01e2583c21d05b24fc2307c4b528d20efc7b88ce9201600446e6860f18c2280c03a938719d2086c43f83111e31183e089898f17be2e6c9ab8f0919da170476d8ceb0c1e2c9257ec4f309da470a579cd7125590dd606080bf06e914a6436880f0a512bc68058e7295b7326c5bb8355180d2b5e0a893e702963f5a3c5d40b1f221e2caf3814f1dc11e2e7c8878b1d8923d63b188f508123d12566d09f2142102c78849b99372269a3f1d5c10fc605440a28eec9583080c1504a7d80362bc2532cb5d054d09de13b818b28b5239e47384e691eb23d48614a51aed6481a316c62d2195292e8f2931888ff43cc23f90f88567018c1594a458126024445c899e948716e40ef42b383e20acc3c24a418ad2118499948ff91fe0a9a50cc34b12c126ee2e882210bf126be3508e1d11cd258661f8e4e9273470c3b649118dca15a4a5248d187ba49da456c8d10c8121c602d803290871b6436e8cd8901b50b42f8465d8cba28622d3c1350b4e0a1c80645339a4614ca066c56301991ebe6ca83eb09cd1e3602989848387177c0e183c912c11db6984829e8cfb26145264589843a162232ec55f1429190e7fa81708bcf4e3489f45e1803200ac1f6961c8bab1c3438581bb1aa516b6048865c89a31a5c35084d08b3703746e2458990ba4e14a6145539b86192c13980328a8315047484511806251321d4c22707511346321864a899b196479440a598b21e2200bc0a5002a1b242ef85d5002e4c3426683490a2226741b983711ea9133633e80a5002a005c2ea880d06f910fe3c688ac86fb000471d8f791f0a3cd41ba40178baa029400a8a4b06fa005c4ce928f0d9a21ac8ba8bc1069e10fc4c6820f1b1e28bc51d85e3146910fe0528015131a083c6c78a30802f1754525837d002e10fc33e856f178a28ea21fc0a5002a19f421f84cd110e03ec39293830aee26cc4718c64899b30c44359175014a03ec52c9623144d10fe618886d0f3a56dc10d82ec802f175400b80a50bbe0054038c26b0692299200bc37d17d2292c42886c90baa19f424c807118c6) (q (ReplayFast.packedGroup 6 0x4940b18f2b0a4209e48798037090e2d0c09482a9007e168c0288fb3010a036c05c848321f50f3687b812d04f243cc21f90f1007e168c04d8037210e0f34795817300761cd4404851b098e04921adc12d04f243cc21f803f006e38fc93b812506b605cc1e6c04b10f10d6e2dc803e807700ecaf04279807e09e421f8fe084f309e424e803e84f309e487a8479006e41ec7d9843f21e2114c020839f21ee102401f85a30136371c3ed87df0fa220241e680170a3d09e601b907b1f660fc401f85a3013609e4823845d08fe16e4843835b1132419a1adc35b2ee109e687b843f21e2102404d8eff1e56599c39787d92c8a43e4b1e827888bb43dc21f90f1081200fc2d1809b1b8e1f7c8e788091a66147c8338509020644fa21fc43f21e643dc8ce8f2b081a467479596d91f66016404d96670e5e1cd495b880908de131c094810102061174823446fa1ee00fc2d1809b0a3510fe01f849d234201644024437a33a3caa20ad0e307b33f64872439da1f60ac48724279a0ce00fc2d1809b081e599c39a87752ee21d148434099acce036c6fe403f807e00dc04c846520f5026604c8279084e3caa18dc481275d0a363bf885c84f33ecc1ec90f10132106c879839f080e026cb33872f0fb232ec87d403fa1ee09e401f8fb284f300dc146831b07b23cac87890f5013609e2171c2a901ad00fe028803f05c60a3687a83d921e20264203809b006e411c20d842721ee43cc795803b073a59047d987df0fc241ec8e78737089e34ccaf0854720ce0a3484343e9889e114c7298fb287b3108404c428d8a4242120c0c01714e903f616b8e7b118d026687b8099007e4c3c66d821b0bce42a204cc113007e4c3c87b8e0507b2026457a80372e924ae4854828d1f6502660c090f121ee0264795840f007e4c3c4f1809b04fe03f45fe83e90bf219ecb8387ff1f650fa687b803f261e278c0898e03041e0bcc3cd87a7227e2424082867b295227e4a188c6281fb060487890f701323cac207803b007e4c3c4f1809b263643940ab80e3208e36a403b80fd0e5e364c83343d9808e554c4fc42b5979e3caa0c0c181007e5c2212dc25b0c5109f6b3397071f6506060c090f3007e026c70181070202040c8f78a7d208e419c227819d1a661d6496291cf0e761dcc87b8da90a06313c28085730d8227e4631827d1e56474c843846f1f66597c06e9589039109f639a809b081a599c2378fb28303016401f8e031c0e344c1d583e9089e0ad48339709005a03cc0828101208e06042e590b4830306741d5809b07de1014aee8b0921ea035423b90f91a6614b43ac929f0862060421b831704fa4daa15ac03f00b25072155d4cf02e503f608188f2813300dc5e7403f806e00fc04c90f101fa43d41d082ab1b06311487c90f3098e026c87b8409100e52d484342ab813203f487a840721e20e84263809b1c2e35ec7d9804108a60f2c3e787d70fb21cdcb20966721e6107479540fda1ee00fc01b8485094e026466795c52356138c6bd8fb321e6101c878809b084e3cac87d966709021cbc3ec93ae8133108401f80372ee643cc87b80590136559c6f68bc321ea369c7d983f300fa3caa01fc0371c06381c008803f21e6121c4c583d900b2137c1f091d510be00046a6807d17d500fe4c590f7013611bc2308fb321ea00fc20a815905f900fe23090f508f211bc07e8fb307c20f6421f908700ca43dc22784c7006e411c24d803f081a2604795403fa10e411c0cb80dd013600dc08e817315be42a4872803f20360a1c39e8739129e4b1415a82ab1a6643bc04c90e289370e9404d8003100e59042a390f90fbe148424485a1239e06d422ecd3320cd10fe87b809b131611bc1ec84611f6643d48e984159e560fce206839d874a11e49f49666813700dc09f809b210e0e747958a0f0356077c1ce8f2b141e43dc0a89001027e04042c0439d884e04fc1c1409b827e00dc04d8f2b073a411c0a08bbb20010e7604d8f2b006e43dc0a7831b20010e0e01b808086eb13d4823425b8bee2faa04dc15321ed02669819066806f43ec87b825b21e2439415880ef1e56017c0758fb3006e0214078908701b2103caf0872f013243e4241819b0fd1026606c80ef01d63ecc078908704b643c47958037081e57841ba87350eea1cc439d873302a6017c87280c30182380c703809b20ce065413c8fd90132025c0e4873f21ea438c227827f070612042a292f721de43cc19a83b325b9026e398873b0e5e096c87890e5056203bc795805f01d63ecc01b808501e2421c06c839d056a1fa48778197208e042404d84532c7a43d2141c33921c5026e04d82832606438a1cec0eb1f6603c484383750e621cec06180bb1c06381c240847d21e643d41d993a1089e126c1b283ef23aa4004276860b2b762ffa1bac4150e61096e87282b101de3cac02f80eb1f6600dc04280f1210e03647018e0706ea43cc24090f7081a578439787310fb21fa439d819b032a065c87c9067208e096c08480ef01e238c408480bb09ee13bc1f9839d17fd105639d90e504b7096c8544375882a0eac8d090e5056203bc79580eb1f66021407890871c06381c87b815306ea13d4823843f08fa43d4230919118861484833939f0c2a4e54800443f875602ec11c8beb01e62bf4438437581de3cac078908721ee054c87282b100be03ac7d9808501b2) (ReplayFast.packedGroup 6 0x3ecc01e80dd00f610dc02f809880f700fc80080131f66037405590ef057a066487b90f9009243d4045807b1e56017c20692d921e6341c1ba407b880e004c7d9803f2002037400490f1015643bc15e819921f206f402490f5011600dc027807b02de13d48798065264e1cec4c383ad1a5d026692a95e080270024b6c90f0801302ac87782bd033243dc02490f5011600fc800809b09a600ec7958099001204147d980db0172012487a83a1007e4004022809b07961f54009811a820b114c6d64099809243d404590f7015643bc0cc82bd00763cac01f90010132036c7d980dd08a65b7499340db880e4e7204cc04921ea022c87b80ab21de066415e803b1e56036c06e809881b7012487a808b03320af401d8f2b074200fc80084d3008a4b643e983e9079500ee02f840f01c2495401d40aba1ee43e40de803f006e06ec244892f21c602ac87880db1e5605d402f840f01c200ec39990fb13b206540cb9067208e04246fb40dba1f602ac87c81bb006e1224497804921ea438c31d90f1007e40048728987215207ac9518d0b0f1e3ecc215823d0173113c72940ab886e43e40dd8037091224bc87190f7009243d4045803f2002026c07080ab081a43cc87d84f5056e4ee482340ab807e400401c90f9037600dc244892f21c643dcaf087310e765b641ec8fb280ef4e747d9404981563ecc03b8049006e11940544077817243e42148076817302ac7d9846501563ecc01b80ad007e400406d90f1008a123405c906701ee021c0558fb321ee00dc13f8105003e012402984452ab23cac85485210c56017c20795ad210e2f2c154826521c607ac12e87890e360e7c1ad90f2820b02ac7d980370151036e05582fd1f6502e60558fb30852119405c90f91ca601de795807701c6439205cc54927f902ae87b803f2002026c01e80b9210e03740e590f9090a02ac8338549232243c4269963d208e03d459d8dad0b46113c6de86c5039d02ae05c9087007e400487b80f7032a036c3a9961502c643c43b89191253e02aa06dc773020902e687b803f2002026c05c8f2b01b6043c879840d2cce0444833875102fa041c878411181723cac04d90f7021e43cc20696670e6a202439887d10e5e1f64214845d21f200fc8008549232243c4269839f275e0fdc28e83cf09022caa087c4290172117487c81af006e2f2c2468f2b21ee024c01f83b3021e419c2a48f7313fa062c0c6963d003604341388171169a0442087c3b301b600fc80087510636067c87840b9a1ee00fc800809b1c060ad41d983cd21e2134c20e9195082a09e4823810f20ce02e49bc410fa3c6174c4c9810f0c9609c4aec410f8766122c8ea83ef012600b400d810f021a13fc5918f72879b00dc20c42b5807e0ad487990f7084e10fc823803f200206f404d8e05073e10241c183cd275e120487d443fa1ee00fc800809b006e057403d804f21e248b4b7743cd89a600f43ed87df0fa220241e5851b0ac2115490a4383ac8e4744b22427982ba0e0a0e5c42908ba00fc800803d21ee026c01b8e031c0e03740cd85a91b8a072c22782790ee643c496b964521e610741e64415807e400487b8e071c0600dc1e6846121e2134c1d9848b23aa0fbc20a843f1dcd117679580db00ed10fe87c803f200243dc87884d32016127430d861513c6336c00b8c4d1966103c2d48f2b02ba421a20ac521007e400404d84f50a92411c833819d0e810f361d9848b23aa0fbca6691ab094e2c2c2e98bf727a2161c2b286a7067613f21adc0371c06106c23291ab0916129c65f8001255102666b08fb280ef43d487b803f20023cac01c809b006e12141ad8099094e101c03b872f0fb2108401b90f721e25914a4490f2813300fc80080390136113c23284611f6643c4207809886b73cac1ad85a321ee00fc8008039013643c420784d313ad04c601f90010072026c242848721ea04c4879435b97d6108401f803700b617dc24a849d06b60f9c0e08d71188d0eb6854828721c90d6e23684a70ad60f9a18dc03f200200f404d96670132113c8d58c430a4205f483342fd806e35220cfc40709160fbc01f803708c2129c30a88f107cd05f601f900101ee1cbc398825f0e7605f401b81a1033e43e4877848d126610520b1c03f200203dc04d90f702c6356c79582b584f243c2082d0e5007e400407b81950ed205f429090fb013603940e590f7232243c401f900101ee026c0828d5b0b521d3c87c87d909ea0c6c8794279875a013c2118f5282c700fc800810501c258fc3a890f921e213d48c890f30a421034ad64105832a00fc80080f7208e041479580e11a0e1d443b490f102fa041e2909190820b06f401f816f208e400407b809b05fa43c46ad80b99b261d3a01fc43f007e04147f080b9208e040421f90f121ee3bfc795840f02c5041605c9047087e43c487b803f0b46026c39a88091fc23bfc795840f0a3e10fc05c9047007e3f84080913f093a142205cc27921e6380c70380b9005e0414083827d890e4b7205cc43f21e243dc01b80b9080e103c15a40b9825a10fc01f80b920ce09f41ad8f2b00963f84094435ba10e10fc87890f7007e168c04d806f007605cc39a87752ee216147d9427d8172419c87b803f0b46026c01b8d330ec2473c40587350a36131c0b18bbf1e55058e04d827c817301841ad90f9034a0f3421f9085199e))) (q (ReplayFast.packedGroup 6 0x165c8e6410f81ee04442b4811b093e03440c2810f187e1542088c5690221046e07b8f07014615a46a9813102363e941a39333065a186c00a830d0e9643248678d55157d046e07b8f070dca15a4051920f0df2046c1b3830d002a1d2c6f541318dca15a499981310d220cc437c41318ad2028c07b84990dca354c7c193330c521aa4907832d058a090cb25801d096e26146dd847482371be4348833c8223006446e8e92821f0614a788bb88213004463541058dea1a448ef40f781ee11048e6810508820ee4230856909c5041607b8441239a165c3728105068e0cbc37a80f7088247341dc80a3087a10a412b810904da127424c80471f061a9c2df85dd0c3600540bc9229157504260488d52820b1b942b480f70882028c08286f9239a1a44a2d826d012244446a941058a92473207bc5690dca03dc37c8333266503de05185690d1e1ab473a818701ee11d4b848d6b1ac503de3478e75030e15a45dc86a90d5a028c6b29707093a1264248849f2c865bfcb81824d1bce394410d8cda814715a43728349020a36fca0690bd0146042414f40a3820a15a41a486e50df2503485e84e910be36fc07b920f041e028c084c2631aa5028e3468691069242f42b982a31356028c1a7849d093212446a98977124630dc16181090bf64d2418684f51b1a38f40098dc91cc638a431b8e6c82130054023810925861c82084c047002a2adc62c955d021233dc67c8cc918e619442f44109974622544478eb71735041607b83490ad21b942a4843b0df20d2434891112762477c24f892e81ef13a438f40ddae1e1dca06dc29d004102e635591d8816b12ac29440b38c9a33145e040ab846e004a04dc56d241d02668e28a6480f749ec41a87a505da19fc2f54077881e468486040658cfe55c2021cef720c20934831403f9fee40541278ece807b2d1cada8ba480732ed48494037846e28e2009c0090836004a004c0371e5600f48788009081e43da004c03d21e200dc0098009210e012487a803f2002026c87b922d09a627840b884f90072114c7d9844f0daa31345bf85088073026c01f803d245a400487890f709a6278401b8171026e5c4c02490f5008643e423d83a11e5600e41e587cf0f9a10cc96885210316419a021c03d21e200dc7958013007e400404d84f509da05c487b84e709a6103c4f0403d8026121c0049087007e00f40bd8042808b03dc449404397d600de8ce8036807b402c4788bae806f43dc0049087007e400404d90f109a600dc823815d237626544d84037a1ee43c4009841d006e07348548077007e4004269804921ea0e840228453007a086c1e8403d807e400407a8061009243d41d0804501161f3c10887128027004c8798009210e012487a803f2002026c01e85a30b7243dc87c804302ba3cac1f9840d1f665904b6c87df21e2202495d4043809243d404d95f71c66419c29689b2807b00248438013009243d487983a5007e400404d803723763cac01c90f707e610347d99641016a5b643ef87d121e22024a4c84d3089e1474a6985088027004c823804921ea43cc03d875908624ffc290803d21f214b48338009210e06a40d2803f200203d402490f508f2022c04d818d21ee0e0c87896d9015643942e48fb2807b43cc02490f5074a11e4823801301320fec03d8759086210d42e293ff0ebe1134b208407007a00fc80080f500ca022c01b8e0521f64dac33185ff0c5e197c0e690a900861c5c0f680b30322419a059c065009243d4045803f200203d41d280430e2e07a40049087035e11e421884350c564ffc29080b121de068c6bc838106c60c5c0c640b18672578a03dc04921ea43cc82380130132590420383a508f200f401f900101ea019400490870116026c01b8f671d7634ccb6a819321f2419c87781cd2152010c03d84350fda1c6c0f590e3126639f419c8599031901ee0248e030c5601ea04cc03f200203d402490f5074a11e404d8e030fb61f7c21891cf086a3aec69996d50c5643e483390ef00f74dac9448e7d06721c2433a403da08e43cc02490f5007e400404d8f2b007201ec01e964080f73cac879840d21ed004e01f9001208e012487a90f308f2026c227801321e2114c7d98e531e564db40228dc7007b1f7c3f091cf0e6e02c47b34013889e43cc0049087006e5b647d980131e56108c281803b8b723112009c04921ea026c1f990f680130e7402490f5007a43c4004847b0336022c01f900121ee00ec795807b20ce026429080b328f2004a059c04921ea022c01e90f1001211ec0cd839d00763cac01f900109a60e8404d8407083a201c8794099a1ee012487a8009007a43c4045847b03360e7401d8f2b07423f3c40c843107d210ca03dc0f70a5a58548198e00807b00240cd803f2002026c03d904720624b143b98099016600f204cc00900f6411c01f900101ea012487a847b0116026c11c90e480f74674795807b20ce023c0d8809921ed02ae87d82bd056e0a0c877409981c2017c02490f5001211ec0cd808b013600dc2d4813105c6319a03dcf2b01c200fc800805f009243d4004847b0336022c04d852d1c024abc12f87970ede00f60e482cb21c9002602490f5001211f487d4013807e400487b84d3037a012487a809b208e05bc07a93ad020a3eca004d0fb015643bc0cc90f7009243d4045803f20020af400490f10026) (q (ReplayFast.packedGroup 6 0x276a056c56f120901262b69168804b080c921829e801312743558009197e00947198001092a57ea004c02502d600542528049004a12740b58021001233d40569549069608844af87770582578c01f8968815b2a7455e8a1f01da2a0a004c009009216f42ab8cf502d602b430a849d02e229e45478a8903222a520b8c49d02d602b430a862302e2200c43a8c31157218d4912417182e206241e18a7714d629c40c8c42d28de2f4a0c4ca8714ce2a04286922510e620f43678a2a82e306240c8817114f63e3c53341918c6a119a0c4ca711f1e2a6a0b8c65302e20eec5354171885a05c20b5c0ad0c2a1884311849d004a2adcac9816b15762a1453a8a93153e031c1e1817197a621243fb816282df197c3678319289d05ae67a8621157d058e329956e82371adc087c65f02c5032e1c08014815b012400480ac818f2aec54f842d150902e64ff8a04815b15ac2de40098172163405681710b6a009424e80090c4202e4063858d015a1aac9c58615156e12942c7858b01ae2aec0658a4f04b22882065d5270b8a1904422884b23f620ec3dd8a4f157e49f49408da10c0a083c089834f046248647df82c4815b127401280c70c2a16346708621001202b406585f71fc205bc250862102fa0c348a240cb8012031c30a8621015a0c3406540ad894a127405684a10c424c1cb8d81cd172e351c0b080210eaa2882063c4a50b16163c24e86ab0b6a046a05cc49d004a55843558019011a02ec311807d0172000415991a68173009424e86210b1a02e430c801919c200a430a82250042266c4d18975021e267a05cc0bb0122257c00c8029044a008448140098012032406280bb003200a424e80250d5618842c686150b6a02e408d8225004102e64cd89a30cbe267a004c49d004a558435584a50c2a12542da80092716062405c816b004257e406381718b1e01243558623094a125424e80252ac216d40c48615017205f401085f7130e06449c595f902e1064673c85b50ae60d3c1c58fe12e923dfc7188c250e4a18f44f541898d561a6c03c8b97037608bc08d92a8818f1644063817189b21c8a0b5c6150b6a188455b8049004a4ce40b540098b6a012499c86210c2a009400a8ab7061a16d424a84a50c4612743558b790b1e1c8c08d817d00120b0c4a3824318de0074016803112fe062c5cc4009801218048908171039a09244b1417d82ba05e65988e1e82e3096c31e411b800231bc4978e4e81471dec8e04049893a16ec024862307b600940b881db29a605e4a068391014600940b8862300920f6c0ed94d302f202e459894d90d564e2cafc940d072217dc30a811b092a101471981d903ea2bac44d947115ee27ec88a41798dca320c159411b82e21aac9c58623009239e471680250c42549c59881db29a60f6c2fb8615041e12540bc8e1f02360acc0fa889b1f8e2f320b8c5b9094a1254024862307b617dc30a8621004a05c40be8b311c3e06240c8830d0c790646311806714ea05bc5e89541113506262f78711247e0dc41868015148a035a0bec6ab02fa012431183db02e205e41598da282f3125401295fa82e305f4355916902f205c20bed4df009105e6012951529b2279408d41718d56012431183db056600048d4416f8c4629d43378bd080931884024415d9c3e46840ae416b9576197c55f41638b8a194c456860282bb0edc2fc40498b7234e4012849d02ba38cc024415da9b254ac088c5cf0bf101263558049022208cc8d481d30b7206340c589fd28f20cc4017827d0a0504460128049093a008430a8111023716ec2dc8495093a0b9c261854e8223127455f8abb03b216e455b955d0b8a197c0888c1f181630bc329863f108a2d6cbc28f3d2b1d044632f8f2f037a043c67f8b7a821f197c35b8653114e2e4491b404980920444087849d004104461c783910d5632fc24e84950b7631ba087c6230092076c0408615156e075401286ab0146127424a85b90b764e2c11f80b9071a57ec7158beb128e032c5f88b79240a3bc403a96e08197449c869824f1eb1028e37086ab127a16ec1c64049a60e18547118315048a2faa012c49d004a17341b091e100921114928877a8093173435588b127a20ccc325403f86d24f0a012c5cd0c2a384c67a86ab007e25fc1bb88b1004a478201fc5cd007e17e430a8e13092a129477791e12e3e0124012800f125d012637186ab0aca22c49e880b915ca39e4a0f403f9fbe188431186ab0aca161c14b88b127a247bc4bf8e2d031254040d980ca806f15a401b80a3044e01242fb803e809315a401b80a3044e1aac9c5923b0c2a188400a92c7061a2adc0878237009103de35594ba807f1e3423a403781ee48ec2b480f70d564e2c01b8187105e185400a8621156e0c34311849d021e08dc0048243007e00746cb410f802a28e201fc30d048a090c61b85d123f223cc01f8e3102d60e5201bc0f70c4215a407b86ab27160c3430a8015156e29045308243006e004a07bc6e50ad203dc783810f087a4734bb68105271604448e683b902ba041408d86990d7e5dac1a2411b8c36592a088c0a31ad6046c2b486e501ee3c1c08791cd087a5db408286f927160ee42b980a30222127424c8d53058a0ca41b88f830d4e16fc0ae8905008e3bcc774887d298645d452e8a331b662aca0aec01502632aec55893571471046e07b8f07021e) (ReplayFast.packedGroup 6 0x50c9e193c5067216ac35b93071396044c4b883151e0a26e44d889a7042a3c4c446850b17de03743ab402f807e050c360930f06121aa4064802f0e920dec9e1402f8d524c3c18486c1028600fc06483472bee0244089802d003600bc085813b05f2516c57481dd04e217349a98d6b1aa60962064c11301920544016801b005e130417c827504f601fcb8881dd01aa1b8c4b884050d4e09a42e6840d08124e449a9886682a31c3c09e837b055e034405f89ad13521bf4b37808109e20eb411e403f8286044c360930f061200fcafb82070192054418d874906f60abc1cb86f10dee269420b82308637044c36082f904625c4217cc4c1005e006c1c5922c82a3044c4d482af003601fc4b881511d6a2832157c749027a02fc04083831e090326352810b2d460324ad34207868e477c45d8340807f044c360930f061207dcb8890bb1f1a051411889a9007e0b541039522807f1b0498786a90dce0d1c9d3803f23be07d424b86a7097a27f2118d569040f1e840a5c831029507de25a922d0a02164c27f414b93964ecc427414382264c3c1848a51128e37a4121976b258e091400e802d0062081c42a80c101a2035403f814b027a08c468b85ab13965c4432581431b6226a42e2865f1819010698783090d5201044a38243258e091400e802d006228f406080d101aa01fc09e84051666140c0a582310b4e2694194878a8297029c000829e80831b0498783090d52052c02082f10e5a1d940fb82f90636569c280810b055d0c6e02984c106360d2c4c2431ba61e0c2436082f10eca483c18d874906f60e5a18dd6f50a050be698783090d820bc4396831a83ef4c3c18486c105e21cb43b286a9063607dc1c6832d0a0613ec35282f8865b4c3c360830905e20e441ce8e7906590e7636085f50bee4c3c1848f3f0d52000499889bb04460a8c1cb8bad15d20b040dd8d5706fd0e469878309271a0cb66fb832c871b1b0498783090d520ca4630432d8f1626e2194c3910b6d0be635486c1261e0c241788765055e13043a4837b072e0d2c3108226855f2dacad341f785e20c6c3b280bf03ee04f4260810b16d507de19489b880831b04987830902f20e7402041799a46049420295dd096a2c0a020c6c100824c3c0bc81f7005e387a0fbd30f06121d241bd954882f30c243b286a902f204f43a4837b01a610149e1974682f339e418d40c999de04f2020c765019248b40a58063261e1aa41c0838d0f160e3c3f1831b065a0abc1268ed91d820be40d1804100a64e945bf932b04fe35fc4888ecb0ada07dc12f8b6516c24d3c5b1404187de3b5c769813501be0104229817904fe253c23e8edc871b052c98783091371054e70f86210a210326360930f06121aa48cf83ab0192034c24781530eca0e3409e84ff096a05ec18d43ad96e2269a1c6c4c109fe042c3f5935282a728f402c8bc882970e348d0930f0612588436082f11d924024802840d135a054c0a58fe91fae1d2418d85f726a50e36360930f06120e343968363135a0bc4764900902a6052c7f48fd7035631840788a4285e30bc4092438d871a0e76040807f01865c321c6c38d135a387c0178d231d9240240a9814b1fd21d247eb438d9c3e348c8018ec9081e40221c5c4e50be61eba16fc65707920b7a1c1c971029e0c6a18ac31512e10c1616b86bb0f4e20dc8b183050c0e12a4096922e86eb011ca614367a21a44d4124824d21c233747b7432f865e02aa15ec2bd2cc10d8e42989f1081e103487f436186b645848af840b1edd0d6e1ad915d081a3d921adc409081e3da21a2c55709c6011a199c01b003e0cc6223818e865f5dac1c94277a756139c35284bb1f5e2eb413b887b03fa3622196c32d27ca3d2a196c68711450ca698380f10f150c5618d8ad7062a0514369431b923e271c127824d1fe10c660218efb04923be218acad727c90bf61f88fd285e312d4ba2400daf020032173c2491e390b8e30892c6857b00b40138c6514f90ade0468c651ca50ad616b8c21118d0ace2e084cc853b17042f2821b21650a5e01b856f0a66145c1f08d0e850715ac482427d9f8e1bb410787bb218a0a7a13cc6570ac25ce2136c82d0436262212fc5150a1e2a2a12cd3072e22089c9548509072a186c12c8f1d21823eb485b8947049a42aa12cd391078a0f1c53c423d92e209a42068f2d16be3c6a076c0ed1ba90436086940884634b1c56041638aba058a034c069114100ee078803a845f156cb0940ff92da03fa112c96b008d08863728aa683eb12fc1da41ef880e27020f6c6e30dca07c4b0741eb8d6a0d5433841e985ca23aa0edd38d03150766ad78b9a83a718840e98aa883ab17dc476977a83a7185455286b30d92074c0ea8bda83a72a9435981d303ab0d3c51882bf2682550a0e9c623154a1acc0ea81d32e9e55240b2816914620afc53681d900420f042d2897083b30d2c3c9940d05ae188c47288fd04fe088c11085f72682239caa183051516235c3de81a32a12441c8768fb92202443423e8a5a83a71b241888615057e074a0ead2c7128e1b5a0e9d74f2ed6004a0e5c34903dd06ce000870d1e6a17520d8c6e118a906a62e6801f07ca3874777965125ee192406a8444833f0d241318e4e83270d241784191ad46229207fc56f01fd062610d82cd140218ca0b8c3c50cae086c75985e482d747e401040ed806e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c92b922d028a0af46b88055194a00cc1d581f5a86e18a20d8c8f11ca600e40d8854b245906c672981e12db206440d88181830229ba0d8ccad01d6360a0d4d7470809008e356802300fe02e41be4191838a005c4db40b98d5a008c03f819100a200e400097810bb25a3c2228e65017206a431440b98d5a008c03f81910046000405c88d90bb25a3c4439781088a47841158dc081730064103407f804600043568d3f0d5a1b1437084b5004626348e1807f0ace540c4ac8e4680ff230c0114051804600042ec97812d1e0144135864c80a3008c356802f06f9008e3628001096a1ab4028807f0cea1b843108023053d01fe362870d00a2188405c807f245902e600080390dc2217c57996d915dd027e000885f007250347ea407f896a1b8402886c51b0246c4a9f850100fe146404f86211ce1027e00082a5053e0fe43bb83b7119501fe017949480a312d436286e10002014400a885f013e1ab4188807e813f08c404f4051920601440d8820118ca5d9c11086c5000212d413a81f504f613fc2cf80b90b3909ee3628001027204dc01980b90b3a035c1ff84fa81730dc413180b883eb014411081b1040209d40fa8c652ece030c17a827b0002504a13dc20104ea04dc01986c500022bb41eb81530546135c27a945083eb014411081b1040209d463286c50dc200e425a86ad0a0207d41d5896715d20fac07b849683eb12d402886c50362080411086e10d5a138c4b9968b03ea0cd438642758002007ca1983f884631b14000918906d654dca96859d03ae4f12110c051036202341008221011a007c02a83f8844301440d8808d040231946d342018d8a1b8401c84b5003a00b40188c9f05ca1ebc1a18c4b0ace12ca0d8c0510d8a1b8400084b50d5a24e40e581b1011a319410092a1245908060468c65056e1b1437086ad2b860154bba8bdf28f5072e36284b50d5a19d20d8c0010545027e36284b50d5a19d48ed809f2d150516578922c813f1b84000885f1ca6023436284b50d5a2584727829f013e470c4758145026e04740b641458d5a00cc1748aed2ac50146188805081732b4c495834080a31b84000805110be1b1425a86ad00ff5ad433a89612635014667a86c50072000425a831303c20144afb8145036201fcb4781030896100c05c4145803601fe000968f1eea30ca028ccf5038a078418986c5096a540c03f80510289067e02b84c4828b245c22580c7213101fe35684b52a0633d43628039000201fc2b7942480ff07140f08313089602e484c89c900fe4efa01cc61d007102061008508807300e413d80810442000493c83111041042e99782a680730004110927904f60204189827507be0f4c1ee8dcd00021ab485e803903c226dc08580151561042e0858d8111860df2085c10b12ce072c060819e82171324b9f40399b9a09ec00b8b0f04ea0f7400090bd01020c4c1ef83d3044212d435681e1038a426c15784e11fda08c401c86c506fa2df433a80b9053e05148e183b12076042c0194231838a0784648800112ce0b4c36288c3046252a2169c3131b1640ec0a289ef13ba273c5018a090cae22da157c00104421ab437c403986ee00e213dc081005e4b7a13ac623245a09d4040887e81730c4c0f080150172071484c42758002373404083fd053e0a9c4a38e5317d64b8c017825986222faa040c4210c46385c25a975b0002206c04042078052417410342018456080444242418066259cb55423da48a1a04739892f054508866e68001096a1b8c349869b0d3e1b9437784e51c2e544403c9247044241ec15342218dc60882118c5dd1c4e1db2103c22b0549014602b805115dd07160e289bc82f3006c01682d282a7173cadc415184824c14530414f841e2bba0a5c6ed241a1e9416c82f3042a2b720a1cd6d1ade1be209dc203053d03a631894fc81bb05e417840c9896a569c0648500805f186c0174091965e0fb2040d777054d01064a38de92ed626aa017c627261e0c240208113028600bc8e28091014e48b44e581dd010208dc0a98362814f17dc02d8c79044d0246017811300a602442fb851125a50246987802f061247140a18113245a272c04082370f2603ac02994d3014e11c4a524081934e045c516402f805e044c360930f061202440409219245a23b405f813d0193042c17c40818122050c9878309005e2d744b880811396077406489a70a1e28b2064c12d0d824c3c1848b5d00021aa411b86bb0f2603241cb834f06f60bfc260810b0f521eb435384b1107a16fc9c886070be60fc41b140c9800203a43a495290036026c054409181020004360930f061200bc5ae8143022607dc18a89cb134e08dc16b86bb0f26024441c883f09621cac9c883011b5250341a785f9072e11ccbba4091a61e0c24360811303ee272c0178b5d02860c544d386bb05ae08dc040800101220e5c1a783010f5212c442740918d824c3c184802f16ba050c3c9811303ee272c074930f061218841c682fd272102069878309005e2d740a1811312e20374b888081062a0322040c09101023c1206ed22d2016452a040c9cb01025c42048d3a500361d22040c12d029e269c01fc6bb17dd00bebbd814302261b049878309007e00bc0fb80dd062a020403f956d01820074048827481bb5c44064c14b0f42545c4d34091a61e0c243608113005e07dcb8889cb007e) (q (ReplayFast.packedGroup 6 0x1a1433c80b301aa17b48c183bf0dd63f2c29b8944800b00140ac809f0a121e743c8820f29ea24940c3890a800b056407f800502060f84113410381fe1e7405b8005041e0bcc08982ed0d0a05643c88085011222bc08195cd1225040e4078791010e022c04280890a6e1bac14988b4800b03fc0658159000a0f8cb288791010a022447793cb1169001607f80110f3a03fc0ac81bf000a409c0aa40058106032c002827300660b5c043808b0226040c17981db1aca04d4780824f20d904d6065809f0c8e05ac09a41db8106032c139803302062f7c05b8381013e1b24043808506263e62002c2d70106001410081f51f2e040c0ed80328403032c041808701160224835864f020601aa0fac0cb08d2594409ac201013d00162b78083026a07d423481db0009080600b893083eb022c04490b905d6404209ac08501123ea4175813483b7032c041802d0bb6154a0dfc0ff0196020c0df86a10976154a0dfc0ff0f3a0bbc0898d9482b31e740658159131a032c1a484e924a209ac10782ed05aa479c6c481da82b3032c07f80b7013e49441c0815881ff236c0df81f5101e021c0458e8111aa238406584e901fd07d645a879d2a2e22f20dfc44f032706fc1078192837f142404f41938f3a53d445e4187810a0224b7640cb813e032c05bc0b70326027a05bc0b7030e027a0c8c09f0d6206420c9c017016e24c435a81918d9a027a0c3c61529f623da05bc8cd016e05564778017013d03569f68948816f0554436809f0d9203540c88707006e027c01094df0d564e2c9288185016e2b420c2c53d239902de1a382a30326027c01b80210d564e2c36480831cfa150c19d8185030e2ecc5ed80b701ae07541ff83bc832321b4355938b0aae027c1a386e70322217c010820f101e1e74043808b29ea24a4a418536832321b406a86ab271600243ce8571117a536c355938b08e25dea06ac79d01aa17340c888bd29ea083c7f285f88323478418386ab271618545ba81910a862f1a0c8c087010a3e6c79c8fa081ab027c355938b001203b40c881bf004247ac74f93c301aa188c5d741bf8d564e2c07681911682022c04284711f6e185447b823711790646045808501123ef423892a881db1dec076415582aa23120bcc90f101e1e743c8808701160214044820f05260bb437586550cb61a144a589410a6e4784220894482ab21b43d993ec81ff1ecca5e40b3928203fc4a1409f917a05e4466809f116a0b5c0428089059a0854147409f9202027c028809f016624040aa86a9010e022c47088db1d02204440b91fb0f764fb446291690ae222f4a7a820f095d02ce0aa80b3032223842ad88da8323240404f86bd0166155c385857302aa1aa40c8916911890646043808b27da06fc3dc8113102a3c3c254853911c102ce480809f0d7a0554043808b0e1615cc05988170a6a2382059c0b312021aa42b59169297d02ce0aa88e1010e022c46d88bd1d0220448fd85e503e9027e483819111d2027c4098847016623ec74e81f5801223ba059c19111d2027c40a80b2813f24040aa88e103ea021c0458e8111b615ac04f40b3832223a40bc8155120207d43dc8207069209ac04d80b2832305540bc88cd120e238410088bc82ab05546c0890682ab05e44668221032213a446a925111de0554480808b133a23dc9bb862711a5088646282070f661f1c3da87ab23f622f4a7a86b917aa4c420aac90102f20554474419183222404045808911f6081c3db88471d3a1914477861711ed081e0bc80870112231419288cc8323081c47d8349032224040fa920f0aca23a20c8c3490322194c46a41919202022c04481911d3a191447b861f2d1e185c4b78a6f08ae25f20c8c1910116021442487f708b62352103c349120207d42b4920e84030d54043808b1c6e24d4b1141f5846636920dfd1ed27d906462b088d482f300bc48041598d9201120a2d7811b0238ec7bc864d11860bea09ec6ad13c6399a07dcabb14425b0c527408186de22fa02ac009093a0112027c6e716350116022804f0e8a015401c813d0d15015601c804f1fc23742027c30d008a00e4027805509c24eec0df8039008a13840118001096a1ab40c88181010203ec7c2801481f73a6455f8ab1150a199c55b4081827a0164363974d02b208fc8b4897880ab013c0228023007212d47f08191023e333c1a2818100aa020462b8ab1150a471c1e28ab7228239940634081823e020400a4055a35618f40ac850323ba01f2027c04500aa008c01c804f27763f840a28a6f187203ec00b865716d9051601c93bb1fc2024c0008485094e03bc656810b054e0ecc1f7805702f200ca09ec3ab2729013e84c80551f46011401180390002013c84b8c511b06568c07782a721263c2c02b92ab212a114c56d80171882302c20795c6809f426402a8fa3008a00e4000804f1b9626fa027c3f1009e4e1c0ac80ef0ecd013e1f886ad009e138484a8cad08a603ee53780171881013e6e586f8808b00e425a922d028a011428184870361011601c84b5028a011424381f4808b0c349169257275200e4b3088f1028a559c09e8dd1007248b4b3092570316008c00084b502ea013c3d783ab09f61a64932823d01f641c489d9093227a44e481085a908f601120d8c50316ce13fa0a2d257004623c4652803918890156950808d004600e425a88f10362) (ReplayFast.packedGroup 6 0x90c310808b061a0084053c41f0025028e00e80a90215022e130808b05320962045c261130e0754111820f045a26ec30a894704f61884004862303a6029c1a588fd0d561be42ab80a32e9e55245ed8311233207440b288d711ce15c42488083031a02c40458c63154257c4087852d1e0641a4126906e821f22247b6408b837a022c2bb810f166a1bfc1b3410f8a26141c654408b8b62208c412879d10de45c404540a38d560d2c37c81d50c4609ec00480a304d6478492288d68147075416080a704f60d3c355834b0df209842fa820f045a26ec30a862104ae002431181d311fa4a543bb83691aa6320c2b889af0d4e1abc13380f126360c441fc922d0146044c1f8810f0d9a21b43ce948d1452144c51d8c5b16e62e3408d8b8e821f2adc1458ba71756043c5bd428b846e0ad2133cd8301460fe41888a4a84c308b400480a706961aacbbd85f90d421a6c37c895d1af6139c2b8422d8bee0a2a0f9d39d2ef507561a586d70546537c1a582a30d5608b2058ca290162318ca7a8d8f0f362adc5e681858f4e2fb2058cb3514ee4fe4b6240a78c461aac1a586e50df2482c13086ab06961b9437c828f1e6a0d3c00492cb008e482c13d88fd0c2a1884ab380b1263607540f98777030a0ce413381d3062215542b98a072dea5dec053820f044617d44a686af17ea13cc08982910526225453b429398c627e4909921129190a4614885130a0e2fe41ad4291912a31f455f41d58d560d2c37286f9051e3cd413d925106fd02c61a586e50d56482c004828f0df203c401d81d511ae26ec8f080b10aa90a3e311834b0dca1aac90595492e9e0024142d56701e200ec6c1960703bd09ee6c088fd11b2008c00486ab23b6127c2b842619ec21b5a0f9d5e3252a07ca12cc6e30dca320c548422d853225720e5c35505ae1f2c3d2872b26160e120a8c65b1a81035610e80d480e72d3c0398c15001230440e584cf182501ce0a880091822072c1168c13169e08dc10d86bb04fe17044a88153016612c460b80730efa1ea441c8251241255cc158835f0cd20722116c00918222b840e58c13276620d43d29517169d072e30d8c15002e185460841538d7612c43d49565241105463138bfa826f167c28296a081f70b5c5f340c799da2c941488a46815f006c36280af0ace0984b4740af847a006c00480151ee21884a938c912a5e02bc49d8d41123102be05780c701930f5c08840c78d8a12d430a8623015e1884bc0801b080a031cba28bdf14c2327c270897f2a49031e31197810c2a1014057823d1ee2006c00a84b50d8a1b84355830d245a07dc1f2914b019204dc0199309193e03ea057c4b50d8a1b8435591c31cf20544116922c803712d400d85f307ba18543108c3d02d60f841f280af07ae08f436287070396104caef8a21018e08543bc401b847a104c00d415180ae09ea051c4b90e8d006e11e977d163e006c1b5885a8037006c114862100125df430a8151047a1aac36288d91a7212d424f862301461c540be815304f609642fc427b8dc2547212cc5d10bea0fe412c401b84521884bbe823d163e007400f801b11b20fe424f8311255217d401080fa8037007400d827985d2135a13ac86915aa504211ed1e10ef641747778e3b1ef259541608d5283331bac1c48385052a06642cd4239a0f241dc2058f02800b00146c34231800a08e2115c005259d08860029282840f00143a64201800a1e5a0fac005264d076e00292d8839300143cc41bf801218a20d4cd9f148d04ee963813a83270854af941918aca161ca804187a63624cc24c8960826b0f0c3fc40d58cb217aa03bc0772cf501960c385c101aa00bc10d81910cb249ec419883510061e9409a813f00ca55c467a868505ae0b741798b8b16a2266429f82791b5a332a09ac1350436061c0c8865924f620d43d285df044e00bc18594fd217e0b345a84191826a086c2ef8227030e170406a861b14a22b1c25886bb016608dc41c8607081a42c2006c6bd0dc21aa400641878c3600bc09a80d50bbe306c58c821d044e0624166806f218e01dc5f141838cb20874a6041799f124e2209ac6bd11c604d438681bb2a0904d609a81599aa61b843549207058200044ae82a2826b33d409a400faf021b84b508f6b0352003a09ac0230269055667a81358dc200042b8920e820700bc96d40ff8a1e137206dcb59005e0c2a032c6e900c9035606a8a6b0c4e2a7a06aca6b0c46032e00b8a98816f089c28440b3846e12c410d973a81433eecaa68285217d025e002819701ea40c49418759258a1cec3b980970592072204fc10b1235022ea7a8a3881132cc473c8330810f12244c1408580123272041d53703050016002886d013e4b94041800510da064449f4083819602dc04f800510da53ec47b86c30d920e0418685d301121b8c0418087010a1c349c4952d185a3604bc08f79253a0cd4497827308a23e646d580a10b5d0226002886d013e022c04492e512390226002886d013e4b94002886d0196027c0438089127e0c9c10786d119ea24b400b85131262036c490408b800a21b40c8400581fe1ecc3c880cb013e021404493ed000a022c48793cb01aa17340bc816a8117064c00280ff0f66032c045820f016603541f09650816703fc00281930436022e22787b327da027c263880f0f3a20b4065808701160bcc17681130d06))) (q (ReplayFast.packedGroup 6 0x1ab4347805f081a0354280848900ba103c0798d731ad205ecb2482231ac503ce005806700b2017c20680d5081e1a2435686a90d1e140402e86ab19b6019c12f89e31db62bd407189f503ba36447458e5d0562059409e8dcf08ca04a474140d580ba1ab435489e309ea35d40ad8e5e80b3002c02c8d0503de0174680815b1a41016668e800b025a34ec158805f09121a2402c85b90302161c24e8d0d039e03940a48d3108fa08c494280f30316342202cc00b00ba340468e8067025a01646948d3b0562348467d86ab0d521ab402389e304be336c04e81651932343406a8af501c604f42328d31025304a423e80f3046104f635586f52eb9038e37a819e80b3002c35586890d5a1a3c02e850100b23402005cd3500be1aac356813d091e002c74283ab02ea352a005ce51027a002c1f7861103c9002e02f813d028613d46cc8ea70562127c22780e30d561aa474d83a10c5211f402f848f0bf6184418e8e190c76002c71a8c3b1ced050e03380e300be04f424785730d1200ec6eb84f51d4e36641588147028606042c381cf1d3611f494282311b6e03cc0c541438d561aa435681a7193104f603386ab0d5a050c09e41a7808e148c265415780ce1aac356813d87ce04f20a1c067027a1aac3568a7d0de6178402f86f30d121a3c24e8461028614048cb8037031d050e02f84890d1207549f0405f8d121a3c02f84fa827b1504207840d1cfd017e0db81572dca019c09e82810de61aac35681df0b4612742de83e700be103c344868f09fe01740a18d7280bf038c02f86890d1e3a9c158848309fe057c69e8e77034e1bfc2c1820083bf06dc14096e503be04f4243821f0d561aa4200421f80ce1a2435486ad0d1e101427f861103ca103c4f1805d02b635ca0f2c24d1c31077eb7286ab0d5a46841d581758e4e05d20dbd6e500ce0a0435586f50d5a394420682351c920f9c1d5817b1bce1274048821e82eb184409141579d465b9403382810d5a103c2068e871d2a121c0bd96490245050e356815b024904f6b72806702860a0437986ab0d521ab473385bd081e103409e8e5d1cbe01640ba4143850209ec0a186ad1cce055c033840f081a397472f848702f659245f54157835603c425081e502ae5c120a1c24b0286128459c80f10dea0e4c0db81de84971aac35486ad00ce050c09e849d07ce0a1c73341438de61bd4125970b02850a1e2078e5c85031a2434784ff050234d40f7cd1d0dea1aa4356805d1a020404ab592cd19fa0a9c6888287138a07bc2508066850334840ad96fe84fb38241268e4084f71a2434784fe8497056c0ab8b388247092c0918d11049a377a091c24f0245092e68e8de7049637fa11acd1d081e3912111c2491acd087e03386ad013a5b32109c05d1ad1077635586ad1a55072e5da8017099106063798be52d9d016602c8d128283345469686011a75019e0c0861b00cd026e0e586ec80cf29c4033809b14e5019e0c0862100ce29ba07cc5fb065d019e13d80670ca203e4431409b813609f207cc8312891026e07c809b0282294a04dc09b14a603e60178180813706043108a6f0dc60a0413d806701f25ce400086570136299a07cc38103021884537821b042602b40ee813f01f228a20eec9ad03c204940ee8bdd1fcd084e0c0862114de09ec03397390cae255c0028a28828306043108a6f041e28a41c085fb258e08dc009830b027e03e611b87b12b0e088c75495cf01fa0b2c168866901f202c2002c21b0d6e088c11b82d706aa0014ae787b101fa0a2c2e3400586aa0b5c35b85c12602561c4478891112e087c109879d046a1eac41d87cb0c06231c07c95db070e0e9c0a0819700090a2e07c866b0cd2050411842818302188413d806714de0acc508427d94ee31740c0427b9452060413d862114dd09ee375829c8303060413d803d142109ee53a897b1451000e130822d0036005c3648003061a28cc5568a5d08b208dc60780ab1492286cbb58243040a3a82138c6c905da363c3d289f9200d000e001822d04c1000e1308017146609ec67a8dd30c3a000c04e86c527f2083c2848c2d04e2175213dccf5002e1874001809d0da221b43d986c5149230b412b93651b41099e00b804709d5098600d801484b71424a6d8a3284b31a54755422d807a08f2111c5fd0dd20a72040cfbb01420a047e0401b8036022c040401b89b6088c00d42298d6a0c3a00dc081001202040108d8109b63b1c777801b0c2a188c4f485b30042083c5c1820904ea1acc6ec401b8036020207ac0f50461088e114854c8103020426d82290a4902463938090810336e4111936706d608a49c48f410d863604284845107524a541a58ebd0101088e6dc936706d608a4361806c84431b84256924883ab1c3424f89a08113159c25b8b311cf2022476884d4831b53d493e8b3c82370d4c000827c8163069411040a78d561fec8f0403d8c42022c0588615258e0c34053818d0236075404586150162083c3558d8f06fa00f20e9c1d305d9075604580b1031a046c310820f0d661b344368615258e0c3400982370f3a49f451241d385ae5c8a08dc08b0c2a188405892c70235063692880b10c2a4b1c310808b061a029e00a80a682370c3405340b181620a64355800112ba2bba058c62101160c3400486150c463774058810fa73a2bba058c6230c42185412d86151376) (q (ReplayFast.packedGroup 6 0x559c6f68311061a47842428acd01ae4bdc09f838101b20c5c9c58543047206546ed817e81133bbc0434015810e032c00a85cd02d60224082939b2652192a082c5f7166222bc071d5c923c1022604380150b9a05ac2fb898a802b021c06580e3002a0f8428b92b9296e293200ac015010e032c057800900ce008404485b3020a144c1049471155504160438009019600840828ded1d3d041604380150012032c0578615251e0084107808919c216cc13a8e79166204141a39479031606d40698d89080a3d32082c015010e002406580af0c2a4a3c010820f011233842d98275068e17dc2fa8d59273609da071c015010e032c05786150012030405f849f02fa03c40108e790bee3a7c0448ca52eae062c00a86970d323ae4a6483968113002c2b3938b0111032e01e8087802e006e00d805d1465006e03380870252005c4f9801b019621b43ce9391118e28ca065d19b16a5021e00b80e30196021c08285692432044c4558a3281c7032c0438017020a019c28992570226175c4da40878196019c04381910139021e0658017020a006c04380e3006e29249438ab281c715cc06580e3020a048cb998ef28247006c00b8037147e127413340cb802e28cc033801b002e04a409b809d02460b6c03286c91086038ca898ef3019610a43124137893a0412094c105093a04142b780672432005c74692010226005c00d88ab1742079c5a241058752038e00b806701c60414284820f0252144c6c78b948253005c284820f1e6d048e00b8aa2820b006c00b80e300ce04142b78123178a2e82091c0670246038c082812925960192094c51318b5048e03380e3020a15bc00b8bc51729041600b8aa3013a006c00b8ab3233621d4413886b22ea0d2c5198105113a0192082c00b1fb5038e00b801b1566038c00b8a33155e0b5c618886d10d645d4339800b0f661ac41a58049197e292403293612f120d64b4286390a55038e005834b002e006c03388811f0a32fc2b6806515661ac4546955114fd032e559944b1519026e36c809a81530b5c1aa879e80d314540334065820a002454c80cb153e186c54d806515421b640828069053a5ce424e835680d3041403480e3093a02a2071c0690c42032c0828b1d0cb204a2034c0cb01c601a460f81370016038c08286510cae30740a08c0480d3002c065810500d2048c66b86510cae337c0a08c8880d3188403441418dc600048be4069820a01a430d8cd30cae12746434069820a01a437488df15320014517406995420194034849d190a194c66a413d878e019a065c1050012032a09bc621183104a60048cd682470024082c1050c422a64082806515421b6409487a502461bb42ab8905008d048e094879d0f8e1e6c3d39175020a019455086d90246194451782d706aa1ae46d9944f2bb647c41c3838525fa120c0d282bb01ca017c002866c82531794517412381c62962082c0e314b22a5c54f80cb020a1734091862302d6019c107851327f228ba091c105008e048c01e8a16824708b4550862300ce144ca0a8a2f03d60a249fc410581c60052079c03d01da0a5c1f08517023e19f2024c00b0091038e0178a9f019600bc54f808b145e363c10a8a1681ab085c93640b79cde29fa054cc01162e196457d4087802e28ca02ec01714ba005402e8003010e15bc00586c5261a509471d85d506e225fa043c05d0006008c05b405d802e2acc02e8355002a1ad436683790e4a21ac43b87a70f960e14158848306aa18ac9b7819b01ca19b402fc7c3103e081c115806305fd017636485fb1e62005c1aa86b5002a1b34392886d10d61e748ba8aa30aee2a641a8825a80b30f24693400b8016109c02e800b2ede01646b186f513ee002a02ec06700ba002c02f8e5f0812467472e405f8016261c71e8deb001608ec124801280bb002c213898700161aac37a939d054e35ac6fa405993da002a02bd0311cd60d92005c00b0942017c02c81bb00ae035400586f30d561a3437a86a90d1e12242518499125e0414325805d061a270c717833301525c64091405d9a4238f406a80f280b3016406a827d1a49016671d869100ae1bd419f80590d121aa4347805d072e0e4c188815f0a01015e02f805700b21a24347884c80af015c06a812280af021c09480d50d561bd4995971900ae038c12697028253021c005842101aa34c4694812300b234b468e86ab0dea4cac1138cfd2e3209fc730845300ae1cf468087d3293234d2071c2131ca1021e02f81b5011e002c06a86a90946021c16280e306da5bf41868e3d01e7093400940e38016128402f848901aa0164344868f0b42140429080e3025203cc712824d1bf503ce06a80f31c9a093470a412980b23a44b8089cd1cbd03ce00580d5080e0e94b2087db0862091c72b824d1c41038e06a80591a5a34c468c8d3b028218ec21c40d581aa002c02c86890d1e04dc30e8ebf0052300c63440d58016126425084a300be122402c86f30d1a1a2434886f50d1e14040dc91972c8614bc32582c3067a1874121802d006253640c7405d8d561aa40e540598836002e005805d00b212740ab400b8016019c02c840f0d561ab402e849d07ce08d4126824f1c1a0b8c6f8405d8d12002c35686a90d1e017c0338059081a0354280805d0d56336c20780f307ce52246b980eb1db62bd4071813c81e7002c03380590d12) (ReplayFast.packedGroup 6 0x52340c882d70d72216408a80b10605007e00380531bda559c012834b01160f9c04c81270fba02742b88be90c5205d4732848517865be440e400780a602641a5808b003e001cbbd851100f2118c312834b003e014c04c808b000e5dec28880790ad2019436e820f004a011c00194c5002901e60a1809d0dca51fa003c491069611942388149013a1b94119807900ca38bc003401f804a014c1a5808b0122007cb6c8c7881330d2c045809f03e5016eba7893326350136012805300ce0d2c14889e3013209b409280751db10096965834b009a15ac93c81431166041400a805313a607c4032834b070209fc94d8681004a4e74924823f0f821e4c3f8838f055a018c21792ef0eb60722026c34b11fa022c02680eb01e25dec0858c792636144402d83f906210136045805306964b2c02680b902ca48046228d832eb218a20b2c0650d02491471784a710be08cc94d926b273a001a026d74f2a920d2c1888165009a217c34e8d94809b5d3caa48053062205940eb804d25960d2c0458a1903da080c04e8629030e5dec47684e70d2e1a84a448612830f022c0db8ded1cca4a52026d74f2a924b2c02988fd0116041490083110c52075c0268449188a5aea029c27b002a014c13282b3030e55240d581af285d061e157977b04f60054251805304ca0acc069834b028623f40c38e110352109c6bd816d06210abe15788fd0a490ace47e8c68855f022c13d80150c3a0d2c0a18557041e014c24c828b04d6000c13b85c129860a9632b822a80a7128c13d80150696050c47e808b05460a7c727805308d64e345ec427b893209ec25184930696061cba7427b8926128c47e831104f625dc1528a1884f7128c13d88fd11b10a96251849311fa25dc13187f284f70d2c2518e4f04ae128412a861d0116000c7c3862b0e0a09ea14cc61d05150a5e115856f00350a5601e8015000615bc70b803704b62dba001c00315610a4e001841e818f000c063408580060212148c0031379052e001814a83b3000c0ec41c580060712098c00302610a3e0018bb08517000c55b428980061d2a143c0030c1d0a060018f2e824f000c093427d8006315a13dc00317e109de00188c084eb000c3044271800615f2136c003072909a60018bb484cf000c4cb42618006557212fc0032a4d096e001945e84ab000c74c424b800624ea124c0031205091e001898e8477000c63f423980062dea11ac003160908c60018c0a8457000c542422980062aa2111c003144108860018b5a843f000c5c3421380062c42104c0031649081e0018ae68403000c59b41ef800624620f5c0031735079e0018ca083cb000c5d541df800633220eec00317ad07560018adc83a3000c5a541cf80062b3a0ddc00314c506d60018a4e810f000c55f405d800628e200dc0031525005e001808b1939005655d8003802a005c0e7801b007228cc02e80031566021c0da8aad17d206ea04fd39d013d073e0e78215002a005c6c78a32839f005450941cba47601920ddc01714665a7c52441b98ada0412043c615010d06de28895c8836b005413081b5002e2aca0dac1b5002e2aba0dacc3110e620f400b801b14661b3ca6840158c4600520d6ceaf00c906a60d688fe810f187404341539b5e019206ac62119ea00bc30d80d502a606a45908c2318562e520a9c6210c36035467a8a8b078e09b43be81b5044e101c15f8a5104a642ac037840d07ea09a206ac02f0a0e295c3108a8d0c3633d40da8047044e035458681531589035632c82cd262e1df403b80d4836b1094283821b151905568c38023000242f40ac81548353188467241a78786019a0d2c21b0351067e3628d811052136c0b54197a01601120cac4df12c9064615882bb04a103d68658f1d21b25dbc39680ef257e12047fc813f02d2410c07a908081bf01bc8ce872d273a03bc03e8255219604fc7d6804b02c205a406f8ff90a06410c8408c45032e168c170418f831e3c7209ac7f9026a33320c7d0d5081a435a0c5cf1f08123c8a0c0c02925660d8c4b8826911ea1d8c20482e682c70f140b1400b80160882007c00b001d05fe005897882fb002cba3417b8016389a0bac00b1df905ae005867682af002c65f41498016476a0a3c00b17fd050e0058f848283002cb574137801636ea094c00b2b75048e005895a820b002c9c540e3801645a2065c00b23b102d60059308813b002c37c40899ea2554cb3e4083803a007c2ee404d8696075c0e88977010500862b48064802b021c30a8087004200f400a806700120274001928f0d9621cc41e804d013a000c94786cb10da1e74023951717522e0c32a8a36809b287c5118a1d0d9e282a010c087007a021c30a804d2ca20054001820f00ce002404e82290d9621b43ce80cb08be021c00a8021009a274403280670012027430a82290d96173405a8088819753d45184089810e013400a802113a201940338009013a316c545404d80ce021c0048015013a185400182290d9621b43fe879d077e013403288c91516022410a80cb29ea2e22065c087002a019c004809d0b9a185411486cb077e013443687fd00ca23245458089042a14a434282708113000c62d8b12809b021c91d8021810e00540108c49010e008401e8b3101c6021c0108015007a1b240338009013a02240059329009a148430a8b0920ba0024033863d050a)))) (q (q (ReplayFast.packedGroup 6 0x2c9c07d8c268017007c0078027001a01bc00581891439002e03c80810d7a007c013800b1c760dc4313806716ae25540b885d51811003604080270c4e003c310801f001600ac00682d518e22874556957b156900ae0158081003e1af403c92db0daa12d4013800f0c4214040ad922d077e287451a80e9155900ae040862700ce003c3108227003e294402d40278102189c033800f0c42089c00f8e3b00c600a400c8027005602ec8e5807d0302070405683ec80c70204310800f1ad6020435e870b0c4e019c0078621044e007c528800b1c760dc41b98079062e020c1fa83ef091e57743f384f5001a00c496d810d066a04fc00f8a0701e203ac042806300ee41948d6904480c7018c75a888b1e423c74758901f1e4a3c5c23e8e5a80ef093403b4085a1563c4c20790b08107020435e870b0c4e019c0078621044e007c528800b1c760dc403c8d4f061604fc0418c3f140e03ac8c880851f4e3c4c85690af07e642c2042c00b1c760dcc0408621003e003c313837100ce019436e8cf51aa616cc01d85c1238e02dca614083940e0d840c7818b06c6180420790da810338ec00f80792ed6004a03fc3c500cd01e626d800a80db49f40da40518cb2088a011c6a10745003e0078023261a002c07184db03660512011c2590015003e362800b001e008c386837302b20012011c00b01c633d4011857118a6002c0718cf5004615c4baf800f06e654b406b80e3069200f400f86e101d61c2cb6b82a70a760cd4288817a807728cc11b8aac80270c34009400f807a0d2485e400b80761af4081803b0c4e019c02886bd0c42007c370930f14a2003c385807f02aa002c28081610c42089c02d400b8076188431386bd003e003c033806d0dc21c2c03f8155044e5e040288d8109a2002c74b8079273a35ac06a95a12176287a03cc03b0c4e1af400f800f00ce1884370870b00fe05541138a5100b601460368d8100761af4310801f0dc2189c0288b59096a4b6c38580ad02d601e4916953f0a0201fe0be95dc80f31b8415e817f1ae2020c13c406d805e00ea02dc0d512e1014e16c82d703a100ee00f8cb50076001c186801f00270a4c009403b80a608f401d801f093218a2029c0150d8a088c01d80530496074438e806d0441014e00f828b0d76545c3cd87a726ca482201dc01f051600ec0ee823900a602ac1868007046a545c3cd87a7038e5d82029c01f196900ee01d822d007a188c0338cf5003e02bc00d83c300b6011c14580150b8a014c0f58a472b6e082406386bb01fe5ae40c982cf058e2fbc330928480a700ec116803d015e188c00d806700a6005202dc03b045a00f4311806719ea02bc00a82150412084c029c8011b020192026c2150156073a01dc0030436000c32b801f0516527c00185e524fa074200fd367003e185401d836b0c3a019c026861b00060a240cf8d81002a019470d8833106a1fdc3d281630319013601d861b000d00ee30a801f26ce00ec30d8005063e007c30a803b0c3601349c48cf50c3a31140758003002a053ca63404d99ea095201dc01f19ea00ec112930d009900ee30e8053003e4d9c9c48cf5007637b4503403b8c360a2400f822726ce4e2401d8f1900ce1b0c3708beb00ea18343088291028218b41d78195231d014e30d830c809b186c00a800304ce531a00fc01f26ce05e467a86e10922127c30d8615125e000c61680150db619442e1804d10be0a8c02382892985013630d8615000605e42489367093e24bc61680150b861b6c30e8cf50dee01346a982470bc24d1c46e85ad00ca07bc2ac84cc809b186c0bc849126ce127c4978c2d002a1854001801f0c3a1b0c1b6952d061a01340e6808105421c140ea404d8c364d9c1b6830d05861854000822717d5007e9b38179011a186c0738d5308ca0db416182c11cca0c3445c8014800b0014029801f052a014c0038078800b014c026801f000e01fc002805b00f300f4022405b80fe30b4145803704fa2634107803d0006170412d94c2800b014c1a485d9009a30b4374828b000e0c34bb5801300c600f400186570462079c002823880a70d24026829f00a6001c1078079028a016a03cc053009a007c03c803d0116000c152808481171b640434085800630b414585c1041e0dd203cc20f00a6016e00a803d000608ac7ca801a80a71264029803d0005014e033803700ca013400f8053002a30b414585c100b6006c4c6820f0bda20cc401957f0451016e1e3801a80a7007c00d8047254d0136135803d0261007e1a480090092055c001828100ca0134135801e809b01341a480e300120a7c029938d2885014e1a481e8809b0d240ab800900061b9c93c80490fca09ac2508127002a0a04668401f8dba086c04285ea800f001c24e8007004a014c045812707ce007caa4974f143216ec06581f90fb9007e003834b11fa12542528e4f058224cc71c801f01462c5200fc34b000e1294727849500b6055c012805301320c440df816d1cca1044ae44007800e014c012834b01160f9c04c81270fba02742b88d8100a6001c00f9549050a5d3a00fc0530116001c012834b07ce026409387dd013a15c400f8e4f188a235c73e8554803f0d3c012808b00a6001c0938003003e00549c088350f4a1e0c41588410f4e45d4026813f0696036407582a32ef6095c10794a31d1211f400d805d010e) (q (ReplayFast.packedGroup 6 0xc40448e1707ae047c00c804f0dce040408984b5012e00a41728c9f0482135c07b84f704be0a2c0d6801f114e021a00fc6db003d025e70b83d7013e09247524089820257dc9968d3701a228f409083e52ca23dec35185f8809f00c41f0965101e500c60808023096a00c400080c9009e0f841e096512bee34dc6fb8d5f01a63e0423a404f809e00c40008745013e047c188834d265a0e62027c7c50192233c0808033009e08145c98bea809f0404090809f0062233c08080010016032401987450226056c09c834d009e2954106826f06fe0e62027c00b04ee097c00c814a8063027c018815b062100c604f803107c2233c08083e515da00f4b5487c50c2a022426b874507360ddc13480971f8a251c0278222812f0ddc1348fc28113008c34f940c8063385c011c0390dee138401180310bf2044435186950ba2172c04488cf17be0372044cc931f5e0fe2018c05b0dee0224018803d10c1022601e80231bf21d14270856f00b61bdc089809f098e5aa4005839b0111008e01c809f1b5213842fc805b0dee00f40118861006300b417281ff03fa3624b36402389c217e42b7803d00b61b742ab811310c200c4011825f0295008e01191e081131b742ab830d06ee09a489b8fc50296115414b40398c46187404f800b0516373401c827100060a2400c80970db2472462f8088813f189c04f921900b61884805922d2cc2036c360861b03ee04e4b36800b11e2468408394670912028204fc6c1013e040a050c07300b600aa04fc905050612d400586270d82016c2b78b5902b613fc280848f0141024e0478093013d0286ab38072813f03140154097853a079204ac0570209023625088a9005e002400380030512088c32c849d024e17c441a87a529ea017203ec0e900b90096012804480ab086c0014023890a0a6a009c6230b9a026404f86210032002c1458a550026131c0469651041e02540e980970f36079c0ee81850471004e2e68099013e188400c800b04ee004c10f821302a208ea009c62105160264005820b00aa173419b8e17004601f4b1092452432059c2ba80128047385c52a80230bee014e493808512e1008e70b862114aa008c0269602804718842e68055013e014c19b8e1707ae006452a800b04ee41741888ea5243200b45a48113019e4834177828f0f364bd42fb820d04ae0c840118086813f018c32440998c420a2c005803d0c46004c082805b004229540469651041e006404a822b012f069c0ef821f04261b640a840958032017411b94f51c1e47ec1118c6d045502362fb808d01230854111408d8032017411b8de10446545c11591fb18d9004e52a862100250196010806300c9019e2058066810b10340334083881e019a03ac07500cd0206204806680f3141c03340778a4215c2039c5210b4101962a8806480c71104032405b8ace019202bc56500c9015625e8064809f0254050404b8d76482201bc03d01d900d6370804e80574ccc2d04017802e097a00fd55304710066015801f00325a2425a8fe10d8e00d401b8dcd0022092402586e712ce048c8ff93531f39012e00f8019006a000c7f083bf005606d40258e65002a015c02a8b070445015e00c801f005606d40258e65002a00d40018fe1077e23c408982d91b6a001c111404b803e006401b85d70492004401586c7096a23c42ab92930dc6174c0948109016a30b201bc03500561b1c00f80191fc212d4b4488f105020ae437288dd1f3e38cc22185d30252048c7054035803e00647f084b500560f8446883d705022f8446e8ecc8057007c00c802b1dc60a02015c01f1ee200ac14580030b82088c0c1805c8057007c00c8027800e0152011c35900b9007e13a849d0033006412d8255008e0f844e88015096e48d4089800f0dd600dc30a81b5195e0a2c21494f323d2211200cc25504b600dc0018255008e096c37581b504361c14ac08e430029003e0058086801b46746cb804b245a002c310800d0c364674b8d8427130e007c24e802f00ce03bc037800f00e60064360930f257e14042818023004e00ac0c48af8804f32e465e816f170100665868cb7042e0b340e190c0801f002c310800d0c3646742138987260e365c00e804b003e12740178243273a019c07780190af24afc0b4803500ae08dc0318027001d015e09a967d21ad00d68808fb9211a402482683c300ad00660058621001a186c8ce971b084e261c9838d97003a012c00f849d005e090c09f8035273a019c077801900c6016c5648aff15c62cb4987823707864afc0b490e72206400c7da904b21160b44334809680b7019c8ce805b046e439c1668b69180e0f0c855405b80ce2e845bb813500b61b642b1865b0519018e5ce8b2719e2309c64a86d906aa31d200cc49d233a003430d971b084e261c6cb801900ce1884077806f078e00ac98792bf0a06163c0078723042e0aa486080f521a900ae213898700562b0c09988350f06016eb3e80de805701bc059401f9b2e0074121801f005e109c033806f0056141c5168a8d142a295c1958a8e80572a9451880b31545009e1e38fcc803f365c0258427273a4c1c4c3971b233a03bc2bc92bf02d2140c622844f1ad6436c870908321623fec86b90451f6212041cf812e801f2b2c5938171160100362138987021d002e6c080270102188471d834f00f2003c00f800b173a) (ReplayFast.packedGroup 6 0x134014971f0486014a002c00106aa03ea000c2d70cbe19a433585fb0df608dc00c83551d5256cc07e80130f521eac08981bd03361e743d987c929ea0e14107821105a2093c00b801f000a00ac0068f2d000204ea002c04106920a7c0068263000a00f4796401f965224540fa8785253e3684006874315b200a41218f2d1e4e0ce40214019802e00c400c813f046e1adc2fd86fb006e008c443824300e200840269761056a1ea43ce87b329ea007cb42889f042209740ce80a4803f008c01b801905ae1beca7a820f0422263401580212d0a013401191fd003e412402780510f0a42240708f2c803f15fc2bd81a1004e219400f80208063005c018400f85ae0d5435b830109621ea2002c00f000901460b08004809f057c00240438086093c18c402d809e014402a8f4a805300b4014801d00d609cc325405580ce44ba028c08101063d1a027cf4522560214896403f807e04f4026400f801e07ea026c00f099101160078b68807f003c59f403d801e2642001c6c1000500e60078a26806f003c6144035801e297a019c00f14ad00c60078952805f003c52e402b801e0dda013c00f184500960078b548047003c5714021801e2eda00dc5f713cd0066007830b0009005e3108002802b186c001400d801a000a007c02f000500263138002800f001c0048f5d0106455a004c08100ce3d7a003d1551eb602148a94005a61e000e0088005000e02440018005000e005c023800f1f8e06d2001c00900aa006c00780090006001404682f30f4220c4a24828b0c3a006409e880c800b06ec00282230016021c00b8026800b002c00282770032003c0da811b010d003e00a800f0cb6088a007c00f04550056007803d054a000a007c00b010e008c16c849d062e003c0018651002a1bac0108025051630b473282570852018c0d283210aee1ee43dd8815112e52b429840218046008400383530375009635b849d00460c5c00780030ca20054012802b2426223c3ce821b00d900ae0bb857300ca15dc11440258d6e008c16c849d001e000c328801506461eec44b82290bc6054c9094023801e000c32c8023002e0752011c00b000a06d2010c023001f00f400781cb0049003e00786230446195400a8009003608a403c8020804f0bdc0da4021895646cc21491e0800b00f400282610032000c2938014803f015c0714005800a2f0200bc0170012000c00f81b900ba01440058020803f005c004800b04e2007c02e8021803206ec04d8086803f005c00482710006004404680950dba008411c823b118e12ac3d0879b1062086400f828a8043002411186dd04e2000c00c8011043a008434182d700b2087a010c003043a023400c801105be006a00bc021004e0044015801704e2041403b8615013100ae005805d011600c2010c02700ba00ac1a386e7013a008436e803180323504111402b8dce009c1a3809d0042004402e82d7001600ac111826d010e08a432c813f0d7215dc001861505160854a8b8237007e1e843cd8c3500c2068c3c0917506ba5b541288701258a0b3c33481da80571b9c0138347002200ac10986590caa000c053801480571b9c0138347013a008402e88c709561b7400887a10f361e8c3c08803045e3b0c01586230006086414c402b827a2bd403c808300060854129861503b1009e02e800b05ae088c0dd808706aa2f9a012c0150caa088a011c0510005007e30e861500060a2409e85f080270b5c35c85c68023027c0128007013e00441488027004a004c18981e1008a071400f4011813e009400c80010022083c0098003007212d40118045032e262c1ea811d298e005437190bd1f06051a013c025013e009a012c013044e004200fc039013e0a1c034909a8023027c011801f0026000c24e801103c20c4c0e2821b20fd0046248849d0016027c00880190ade004c001803913160efc2308cd1002a399470f802500565afc049945c805700e4009898b057a12d42b7968718ca09cc5ec40259316118401a856f12fe0272011c01f0046408c089809f00260064001800b000e480411182770cb21622011c013013e006400f8003077e11840058007240209dc66880151cca0a2c02896d2803f027c009801f000600e4115822300fe01f200fc013013e0092009c039002623c4a038615004648646ee802b0dee00f404f801f0bee0c34111805d051608dc10a95170f421e6c3c087a704a6012c1a786df21620214a4489268057004c011921900b61bdc01e8039013e007c30a828b001623c4321812d005600c410081cf0aee3aa407c8206806300fc02e402b83d600fc1044023803e00e404f801311e20a44b10831100ea3d5c0348228803f48b4009c013004617dc70b4013804600e404f84b5003e002430a80c9051600cc70b9619007a004c186802b0362475401880c1048a01346a74031a99e4a340b9402b8186078c1554013807218540ae8039003e00f401880090046041406486150a0604ac6228009001602fc061802b00e6004caac40338062002400f8039013e0a449c38311029a3092018c09f0c2a0a2c01c83e1078229841488311007a1cb41218075009a3c6200fc0310202008c044811f1c2e0f5c00f905d017a00ca00fc0310112008c00f85d1012d007e01180310112385c1eb8139023e040425a801f011e2fcc27b80372c61007e04f80150046))) (q (ReplayFast.packedGroup 4 0x2408b8119043600342ef8a3b00721b6435b800128d60334512800f0cb219445058071146d003e0088a2b0072086ca24807b106a011c2af87cb0f2a012450582cd0331002600485c1027a3c22006c009027a170410d8012800f000411b8355289e1c0c448868321d100160088a948007086cac3835500020b5c2f2821b1d521e6c05487b109061e9c0cd82b101ca017c332866c8003002400b865f000228dc0088003000a17ec03786fb001a279c003824d005900362fd8003000a3c340378052800f01bc963822700e200ac003803f21fe021488040058bf6197c0008004800717ec32f800100060016b8f8a368007003400b80030002197c0028003041e00042fd86fb001e0094b3e8887131a090c01589df0031003e10d8003800600242fd865f0002367496386fb002e003c5cf801d0022006a00ec857027a00445c2400f802e089c2fd92c7110e01c4956802b000e215c008803e80070024001800d002e17ec3c38f23001e3c7c1218de90102007478e8011026d00667ae86011e59003e78986011e3d001610d8b9e800300040028237001d001600080030b821b6411b83051056001444140139efa53d2002c011001204f401940018cbe1bec0008005002e00dc13f82d70bf60024113804505da08dc3d0879b0f021e9c129804b00de) (q (ReplayFast.packedGroup 1 0xd2000c001000a005c0174001802e00142fd803b14660b5c000800b156500060009636800b00440048033000a001c51640058012002c00240098016) (ReplayFast.packedGroup 0 0x5c0008003002a2ab2001c005002a002c0008ab9000628d2002c001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40752 : (runProg 6 (evenMask 217) (s40752,get4 s40752 0) p40752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R Z7097 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z4884,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),Z5596,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2632,(R Z6408 u88 88),Z2632,Z2632⟩⟩,⟨⟨(R Z192 u84 84),Z3875,Z7403,(R Z192 u84 84)⟩,⟨Z1077,(R (R Z5007 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5716,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6604,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4115 u14 14) u78 78),(R Z7608 u108 108),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5263,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5958,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R Z3232 u64 64),Z6773,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z625,Z4582,Z625,Z625⟩,⟨Z1606,(R Z5467 u91 91),Z1606,Z1606⟩,⟨(R Z2423 u43 43),Z6178,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3512,Z6892,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R Z7128 u28 28),(R u65 Z25 65)⟩,⟨Z897,(R (R Z4935 u14 14) u78 78),Z897,Z897⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5631,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6446 u119 119),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z286,Z3994,(R Z7470 u108 108),Z286⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5035 u14 14) u78 78),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5752,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2961 121),(R Z6672 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4323 u91 91),(R (R Z7690 u28 28) u88 88),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),Z5292,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2295,(R Z5990 u28 28),Z2295,Z2295⟩,⟨Z3325,Z6800,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4730,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5498 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,Z6236,Z2451,Z2451⟩,⟨Z3568,(R Z6931 u119 119),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R Z7204 u88 88),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R Z4968 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,Z5661,Z1905,Z1905⟩,⟨Z2741,(R Z6498 u88 88),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4065 u14 14) u78 78),(R Z7514 u88 88),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5210 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5781,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6731,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z547,Z4379,(R Z7742 u28 28),Z547⟩,⟨Z1497,(R Z5423 u91 91),Z1497,Z1497⟩,⟨Z2326,Z6032,Z2326,Z2326⟩,⟨Z3378,(R (R Z6829 u28 28) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z768,Z4772,Z768,Z768⟩,⟨Z1714,Z5521,Z1714,Z1714⟩,⟨(R u57 Z2509 57),Z6296,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R (R Z6982 u28 28) u88 88),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7307,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R Z4987 u14 14) u78 78),Z1049,Z1049⟩,⟨(R u104 Z1951 104),Z5691,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2837,(R Z6544 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4091 u14 14) u78 78),(R (R Z7563 u108 108) u119 119),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),Z5237,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,Z5834,Z2180,Z2180⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6749,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z580,Z4492,(R (R Z7829 u108 108) u119 119),Z580⟩,⟨Z1574,(R Z5444 u91 91),Z1574,Z1574⟩,⟨(R u62 Z2362 62),Z6108,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,Z6856,Z3430,Z3430⟩⟩,⟨⟨(R Z807 u78 78),Z4839,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1755,Z5550,Z1755,Z1755⟩,⟨Z2566,Z6351,Z2566,Z2566⟩,⟨Z3651,Z7055,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R Z7103 u108 108),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),Z4903,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z5603,Z1820,Z1820⟩,⟨(R Z2638 u52 52),Z6414,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,Z7414,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,(R (R Z5013 u14 14) u78 78),Z1089,Z1089⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5730,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2949 121),Z6620,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4120 u14 14) u78 78),Z7620,(R u65 Z424 65)⟩,⟨Z1439,Z5270,Z1439,Z1439⟩,⟨Z2254,Z5966,Z2254,Z2254⟩,⟨Z3256,(R Z6782 u88 88),Z3256,Z3256⟩⟩,⟨⟨(R Z646 u78 78),Z4650,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5472 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2430,(R Z6190 u88 88),Z2430,Z2430⟩,⟨Z3521,Z6898,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R (R Z7133 u28 28) u108 108),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R (R (R Z4954 u14 14) u78 78) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z5639,Z1871,Z1871⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6454 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z295 u78 78),Z4018,(R Z7491 u28 28),(R Z295 u78 78)⟩,⟨Z1129,(R (R Z5040 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2083,Z5766,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6700 u108 108) u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4339 u91 91),(R (R Z7701 u88 88) u108 108),(R (R Z491 u78 78) u90 90)⟩,⟨Z1474,Z5299,Z1474,Z1474⟩,⟨Z2304,Z5998,Z2304,Z2304⟩,⟨Z3333,(R Z6807 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4737 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),(R Z5505 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2461,(R Z6252 u88 88),Z2461,Z2461⟩,⟨Z3574,Z6947,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,Z7218,(R u65 Z62 65)⟩,⟨(R u20 Z971 20),(R (R Z4973 u14 14) u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1921,Z5667,Z1921,Z1921⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z6506 u88 88),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4069 u14 14) u78 78),(R Z7522 u28 28),(R u71 Z326 71)⟩,⟨Z1184,(R Z5216 u91 91),Z1184,Z1184⟩,⟨Z2138,Z5788,Z2138,Z2138⟩,⟨Z3071,Z6735,Z3071,Z3071⟩⟩,⟨⟨Z553,Z4399,(R Z7751 u28 28),Z553⟩,⟨(R u126 Z1535 126),(R Z5427 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,Z6046,Z2336,Z2336⟩,⟨Z3386,(R Z6833 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R Z779 u14 14),(R Z4799 u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨(R u57 Z2522 57),(R Z6310 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3616,(R (R Z7000 u28 28) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R Z7328 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R (R Z4992 u14 14) u78 78),Z1056,Z1056⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨Z2842,(R (R Z6556 u28 28) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4095 u14 14) u78 78),(R Z7581 u88 88),(R u71 Z362 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5246,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2187,Z5841,Z2187,Z2187⟩,⟨(R u62 Z3181 62),(R Z6753 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z589,Z4510,Z589,Z589⟩,⟨Z1582,(R Z5449 u91 91),Z1582,Z1582⟩,⟨(R u126 Z2382 126),(R Z6126 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R Z6868 u119 119),Z3445,Z3445⟩⟩,⟨⟨Z811,Z4847,Z811,Z811⟩,⟨Z1760,Z5565,Z1760,Z1760⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6360 u88 88),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3661,Z7069,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7112,(R u1 Z16 1)⟩,⟨(R u26 (R u20 Z866 20) 26),(R (R Z4925 u14 14) u78 78),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5611,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u116 Z2649 116),Z6420,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R (R Z7440 u88 88) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5017 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5736,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2953 121),(R Z6638 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,Z4206,(R (R Z7639 u88 88) u108 108),Z436⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5275,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2258,Z5974,Z2258,Z2258⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z6789 u108 108),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨Z651,Z4670,Z651,Z651⟩,⟨Z1644,(R Z5486 u91 91),Z1644,Z1644⟩,⟨Z2437,Z6202,Z2437,Z2437⟩,⟨Z3528,(R Z6906 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7159 u108 108),(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z4959 u14 14) u78 78) u91 91),Z917,Z917⟩,⟨Z1888,Z5649,Z1888,Z1888⟩,⟨Z2723,Z6468,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z304 7),Z4042,(R Z7497 u108 108),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z5045 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),Z5770,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),Z6717,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4347 u91 91),(R (R Z7719 u88 88) u108 108),(R Z515 u43 43)⟩,⟨Z1479,Z5305,Z1479,Z1479⟩,⟨Z2316,Z6006,Z2316,Z2316⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4741 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5511,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6264,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3589,(R Z6955 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R Z7234 u108 108),(R u65 Z66 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4978 u14 14) u78 78),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1930,Z5680,Z1930,Z1930⟩,⟨(R u62 Z2777 62),(R (R Z6518 u88 88) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4074 u14 14) u78 78),(R (R Z7527 u28 28) u108 108),(R u71 Z330 71)⟩,⟨(R u20 Z1199 20),(R Z5221 u91 91),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2149,Z5822,Z2149,Z2149⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6739,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z561,Z4429,(R (R (R Z7765 u28 28) u108 108) u119 119),Z561⟩,⟨Z1554,(R Z5435 u91 91),Z1554,Z1554⟩,⟨Z2345,(R Z6060 u88 88),Z2345,Z2345⟩,⟨Z3413,(R Z6840 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z790,(R Z4812 u91 91),Z790,Z790⟩,⟨Z1737,Z5532,Z1737,Z1737⟩,⟨(R u121 Z2542 121),Z6320,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R (R Z7033 u108 108) u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3861,(R Z7353 u28 28),(R u20 Z157 20)⟩,⟨Z1064,(R (R Z4997 u14 14) u78 78),Z1064,Z1064⟩,⟨(R u104 Z1965 104),Z5703,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2850 u56 56),Z6572,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4100 u14 14) u78 78),(R Z7589 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5252,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2230 107),Z5856,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3199 126),Z6757,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4534,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1594,(R Z5454 u91 91),Z1594,Z1594⟩,⟨(R Z2396 u78 78),Z6136,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3470,Z6884,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z823 1),Z4861,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨(R (R Z2586 u52 52) u58 58),Z6370,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3670,Z7082,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R Z7121 u88 88),(R u65 Z20 65)⟩,⟨(R u26 (R u20 Z878 20) 26),(R (R Z4930 u14 14) u78 78),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1848,Z5626,Z1848,Z1848⟩,⟨(R u116 Z2695 116),(R Z6434 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z269 u14 14),Z3895,(R Z7447 u28 28),(R Z269 u14 14)⟩,⟨Z1108,(R (R Z5030 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5741,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2957 121),(R Z6652 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4248,(R Z7674 u108 108),(R u26 Z460 26)⟩,⟨Z1458,Z5287,Z1458,Z1458⟩,⟨Z2262,Z5982,Z2262,Z2262⟩,⟨Z3320,(R Z6796 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5490 u91 91),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2441,(R Z6218 u108 108),Z2441,Z2441⟩,⟨Z3550,(R Z6922 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,Z7189,(R u1 Z37 1)⟩,⟨Z928,(R (R (R Z4964 u14 14) u78 78) u91 91),Z928,Z928⟩,⟨Z1897,Z5656,Z1897,Z1897⟩,⟨Z2732,Z6484,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4061 u14 14) u78 78) u91 91),Z7506,(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R Z5050 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5775,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z6721 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4362 u91 91),(R Z7735 u28 28),(R u107 Z526 107)⟩,⟨Z1487,(R Z5418 u91 91),Z1487,Z1487⟩,⟨Z2321,Z6020,Z2321,Z2321⟩,⟨Z3372,(R Z6818 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4746 u14 14) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5516,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2489 104),(R Z6280 u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3595,(R Z6967 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R Z7261 u108 108),(R u65 Z70 65)⟩,⟨Z1032,(R (R Z4983 u14 14) u78 78),Z1032,Z1032⟩,⟨(R Z1946 u40 40),Z5686,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u62 Z2790 62),(R (R Z6532 u88 88) u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z334,(R (R Z4082 u14 14) u78 78),(R Z7545 u119 119),Z334⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5229,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2159 u58 58),Z5827,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6744 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z574,Z4470,(R Z7783 u108 108),Z574⟩,⟨Z1566,(R Z5439 u91 91),Z1566,Z1566⟩,⟨(R u62 Z2351 62),Z6080,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,(R (R Z6847 u28 28) u119 119),Z3424,Z3424⟩⟩,⟨⟨Z803,Z4825,Z803,Z803⟩,⟨Z1749,Z5543,Z1749,Z1749⟩,⟨(R u121 Z2550 121),(R Z6336 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,(R Z7042 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3866,(R Z7379 u108 108),(R Z188 u84 84)⟩,⟨Z1073,(R (R Z5002 u14 14) u78 78),Z1073,Z1073⟩,⟨(R u7 Z1990 7),Z5711,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z6588 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4105 u14 14) u78 78),(R Z7594 u28 28),(R u1 Z396 1)⟩,⟨Z1358,Z5258,Z1358,Z1358⟩,⟨(R u107 Z2235 107),Z5871,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6766,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z615,Z4562,Z615,Z615⟩,⟨(R Z1602 u91 91),(R Z5460 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2409,Z6160,Z2409,Z2409⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z830 1),Z4866,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1790 u43 43),Z5586,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2611 u118 118),(R Z6400 u119 119),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3703,Z7087,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,Z7099,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4887,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z5597,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2634 u52 52),(R Z6410 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z194,Z3876,(R Z7407 u108 108),Z194⟩,⟨Z1079,(R (R Z5008 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z5725,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6606,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4116 u14 14) u78 78),(R Z7611 u119 119),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5264,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2240 107) u108 108),Z5960,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R Z3233 u64 64),(R Z6775 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z637,Z4624,Z637,Z637⟩,⟨Z1614,(R Z5468 u91 91),Z1614,Z1614⟩,⟨(R Z2426 u43 43),Z6180,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3515,Z6893,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7129 u28 28),(R u65 Z26 65)⟩,⟨Z909,(R (R Z4936 u14 14) u78 78),Z909,Z909⟩,⟨(R u104 Z1857 104),Z5632,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6448 u119 119),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z289,Z4002,(R Z7475 u108 108),Z289⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5036 u14 14) u78 78),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5761,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2962 121),(R Z6690 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4326 u91 91),(R (R Z7691 u28 28) u88 88),(R Z488 u78 78)⟩,⟨(R Z1470 u30 30),Z5294,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2299,(R Z5992 u28 28),Z2299,Z2299⟩,⟨Z3326,(R Z6802 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4732,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),(R Z5501 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2454,Z6240,Z2454,Z2454⟩,⟨Z3569,(R Z6936 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,Z7207,(R u1 Z43 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4969 u14 14) u78 78),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1914,Z5664,Z1914,Z1914⟩,⟨Z2744,(R Z6500 u88 88),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4066 u14 14) u78 78),(R Z7515 u88 88),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5211 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5782,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z6732,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z548,Z4383,(R (R Z7744 u28 28) u108 108),Z548⟩,⟨Z1498,(R Z5424 u91 91),Z1498,Z1498⟩,⟨Z2330,Z6036,Z2330,Z2330⟩,⟨Z3382,(R Z6830 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z775,Z4774,Z775,Z775⟩,⟨Z1723,Z5522,Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6300,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R (R Z6988 u88 88) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7309 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R Z4989 u14 14) u78 78),Z1051,Z1051⟩,⟨(R u104 Z1952 104),Z5692,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2838,(R Z6546 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4092 u14 14) u78 78),(R Z7568 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),Z5241,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2183 u108 108),Z5837,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6750,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z583,Z4494,(R Z7837 u108 108),Z583⟩,⟨Z1577,(R Z5446 u91 91),Z1577,Z1577⟩,⟨(R u62 Z2365 62),Z6114,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3439,(R Z6859 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R Z808 u78 78),Z4842,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1756,Z5559,Z1756,Z1756⟩,⟨Z2567,Z6352,Z2567,Z2567⟩,⟨Z3654,(R Z7057 u88 88),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R Z7106 u119 119),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4922 u14 14) u78 78) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z5606,Z1822,Z1822⟩,⟨(R u116 Z2642 116),Z6416,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,Z7415,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,(R (R Z5014 u14 14) u78 78),Z1092,Z1092⟩,⟨(R u71 Z2016 71),Z5732,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2950 121),(R Z6626 u119 119),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4195 u91 91),(R Z7627 u108 108),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5271,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2255,Z5968,Z2255,Z2255⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6783 u28 28),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),Z4654,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1633,(R Z5481 u91 91),Z1633,Z1633⟩,⟨(R u107 Z2432 107),(R Z6192 u88 88),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3522,(R Z6900 u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R (R Z7136 u28 28) u119 119),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4955 u14 14) u78 78) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1873,Z5642,Z1873,Z1873⟩,⟨Z2719,(R Z6456 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z296,Z4022,Z7493,Z296⟩,⟨(R u7 Z1132 7),(R (R Z5041 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5767,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6708 u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4342 u91 91),(R Z7705 u88 88),(R (R Z492 u78 78) u90 90)⟩,⟨Z1475,Z5301,Z1475,Z1475⟩,⟨Z2308,Z6000,Z2308,Z2308⟩,⟨Z3339,(R Z6808 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4738 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z5508 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,(R Z6254 u28 28),Z2467,Z2467⟩,⟨Z3575,(R Z6949 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,Z7219,(R u65 Z63 65)⟩,⟨(R u20 Z973 20),(R (R Z4974 u14 14) u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1922,Z5668,Z1922,Z1922⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6508 u88 88),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4070 u14 14) u78 78),(R Z7523 u28 28),(R u71 Z327 71)⟩,⟨(R u20 Z1187 20),(R Z5217 u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2140,Z5817,Z2140,Z2140⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6736,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z555,Z4407,(R (R Z7753 u28 28) u119 119),Z555⟩,⟨(R u126 Z1541 126),(R Z5429 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,Z6048,Z2339,Z2339⟩,⟨Z3388,(R (R Z6835 u88 88) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z780 u14 14),(R Z4800 u91 91),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1734,Z5528,Z1734,Z1734⟩,⟨(R u121 Z2535 121),(R Z6312 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7005 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7337,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R (R Z4994 u14 14) u78 78),Z1058,Z1058⟩,⟨Z1959,Z5698,Z1959,Z1959⟩,⟨Z2843,(R Z6560 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4096 u14 14) u78 78),(R Z7582 u88 88),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u26 Z1296 26),Z5247,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2188 u108 108),Z5845,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z3191 62),(R Z6754 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z593,Z4524,Z593,Z593⟩,⟨Z1583,(R Z5450 u91 91),Z1583,Z1583⟩,⟨(R u126 Z2386 126),(R Z6128 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R Z6870 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),Z4848,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5570,Z1761,Z1761⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6362 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3663,(R Z7071 u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z7114 u108 108),(R u1 Z17 1)⟩,⟨(R u26 Z873 26),(R (R Z4926 u14 14) u78 78),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5612,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2665 u119 119),Z6424,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R Z7444 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5019 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5737,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2954 121),(R Z6640 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z440,Z4223,(R Z7646 u28 28),Z440⟩,⟨(R (R Z1445 u84 84) u91 91),Z5276,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2259,Z5976,Z2259,Z2259⟩,⟨Z3317,Z6793,Z3317,Z3317⟩⟩,⟨⟨Z705,Z4674,Z705,Z705⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5487 u91 91),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u107 Z2438 107),Z6204,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3531,(R Z6913 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R Z7167 u108 108),(R u65 Z34 65)⟩,⟨(R u20 Z919 20),(R (R (R Z4960 u14 14) u78 78) u91 91),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1893,Z5652,Z1893,Z1893⟩,⟨Z2726,Z6472,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z305 7),Z4046,(R Z7501 u88 88),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5046 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),Z5772,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3020 57),Z6718,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4350 u91 91),(R (R Z7727 u88 88) u108 108),(R Z518 u43 43)⟩,⟨Z1481,Z5308,Z1481,Z1481⟩,⟨Z2318,Z6008,Z2318,Z2318⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4743 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5513,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6268,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3591,(R Z6961 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3822,(R (R Z7244 u88 88) u108 108),(R u65 Z67 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4979 u14 14) u78 78),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1931,Z5681,Z1931,Z1931⟩,⟨(R u62 Z2780 62),(R (R Z6520 u88 88) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4075 u14 14) u78 78),(R (R Z7530 u28 28) u119 119),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),Z5222,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,Z5823,Z2151,Z2151⟩,⟨(R u116 Z3106 116),Z6740,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z564,Z4445,Z7769,Z564⟩,⟨Z1557,(R Z5436 u91 91),Z1557,Z1557⟩,⟨Z2346,Z6068,Z2346,Z2346⟩,⟨Z3415,(R Z6841 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z791,Z4813,Z791,Z791⟩,⟨Z1740,Z5536,Z1740,Z1740⟩,⟨(R u121 Z2544 121),Z6324,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,Z7038,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3862,(R (R Z7358 u28 28) u108 108),(R u20 Z160 20)⟩,⟨Z1067,(R (R Z4998 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1968,Z5707,Z1968,Z1968⟩,⟨(R u57 Z2938 57),Z6576,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,(R (R Z4101 u14 14) u78 78),(R Z7590 u28 28),Z387⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5254,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),Z5858,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3205 126),(R Z6760 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4546,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1595,(R Z5456 u91 91),Z1595,Z1595⟩,⟨Z2401,Z6138,Z2401,Z2401⟩,⟨Z3471,Z6885,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z825 1),Z4862,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1787 u43 43),Z5580,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2589 116),Z6380,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3672,Z7083,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R Z7122 u88 88),(R u65 Z21 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z4931 u14 14) u78 78),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5627,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6435 u108 108),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z270,Z3967,(R (R Z7449 u28 28) u108 108),Z270⟩,⟨Z1110,(R (R Z5031 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u104 Z2069 104),Z5742,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2958 121),(R Z6658 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4314 u91 91),(R Z7682 u108 108),(R Z462 u14 14)⟩,⟨Z1459,Z5288,Z1459,Z1459⟩,⟨(R Z2264 u43 43),Z5984,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3321,Z6797,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),Z4704,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5492 u91 91),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2443,(R Z6220 u108 108),Z2443,Z2443⟩,⟨Z3563,Z6925,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R Z7192 u28 28),(R u1 Z39 1)⟩,⟨Z943,(R (R (R Z4965 u14 14) u78 78) u91 91),Z943,Z943⟩,⟨Z1899,Z5657,Z1899,Z1899⟩,⟨Z2735,(R Z6492 u119 119),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4062 u14 14) u78 78) u91 91),(R Z7508 u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z5052 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5777,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6723,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4364 u91 91),(R (R Z7737 u28 28) u108 108),(R u107 Z532 107)⟩,⟨Z1490,(R Z5419 u91 91),Z1490,Z1490⟩,⟨Z2322,(R Z6026 u119 119),Z2322,Z2322⟩,⟨Z3373,(R Z6819 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4747 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5517,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2495 104),Z6284,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3596,(R Z6972 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7279 u108 108),(R u65 Z71 65)⟩,⟨Z1044,(R (R Z4984 u14 14) u78 78),Z1044,Z1044⟩,⟨(R Z1948 u40 40),Z5687,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2792 62),(R Z6536 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4083 u14 14) u78 78),(R Z7548 u108 108),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5231,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2161 u58 58),Z5828,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6745,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z575,Z4476,(R Z7791 u108 108),Z575⟩,⟨Z1568,(R Z5441 u91 91),Z1568,Z1568⟩,⟨(R u62 Z2354 62),Z6092,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z6848,Z3425,Z3425⟩⟩,⟨⟨Z804,Z4828,Z804,Z804⟩,⟨Z1750,Z5544,Z1750,Z1750⟩,⟨(R u121 Z2551 121),Z6340,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,(R Z7043 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z189,Z3868,Z7398,Z189⟩,⟨Z1074,(R (R Z5004 u14 14) u78 78),Z1074,Z1074⟩,⟨(R u7 Z1992 7),Z5712,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),Z6592,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4107 u14 14) u78 78),(R (R Z7596 u28 28) u119 119),(R u1 Z398 1)⟩,⟨Z1359,Z5260,Z1359,Z1359⟩,⟨(R (R u107 Z2236 107) u108 108),Z5875,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3211,(R Z6768 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z620 u14 14),Z4566,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1603,(R Z5462 u91 91),Z1603,Z1603⟩,⟨Z2411,(R Z6168 u119 119),Z2411,Z2411⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4867,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),Z5588,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,Z6402,Z2613,Z2613⟩,⟨Z3707,(R Z7091 u108 108),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,Z7100,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4899,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5600,Z1814,Z1814⟩,⟨(R Z2635 u52 52),(R Z6411 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R Z7412 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5010 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5726,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2947 57),(R Z6614 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4118 u14 14) u78 78),(R Z7614 u108 108),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5266,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2241 107),Z5962,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3234 u64 64),Z6779,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z641,Z4636,Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5469 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),Z6184,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3517,Z6894,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7130 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4952 u14 14) u78 78) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1860 116),Z5636,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2706 116),(R Z6450 u88 88),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z292,Z4006,Z7489,Z292⟩,⟨(R Z1127 u118 118),(R (R Z5037 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5762,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2963 121),(R Z6692 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4327 u91 91),(R (R (R Z7693 u28 28) u88 88) u108 108),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1471 u30 30),Z5296,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2300,Z5994,Z2300,Z2300⟩,⟨Z3328,(R Z6805 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4734 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5502 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2455,Z6244,Z2455,Z2455⟩,⟨Z3570,(R Z6942 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,(R Z7211 u108 108),(R u1 Z44 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4971 u14 14) u78 78),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1919,Z5665,Z1919,Z1919⟩,⟨Z2745,(R Z6502 u88 88),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4067 u14 14) u78 78),(R Z7516 u88 88),(R u71 Z324 71)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5212 u91 91),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u121 Z2128 121),Z5784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6733,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z550,Z4391,(R (R Z7747 u28 28) u119 119),Z550⟩,⟨Z1499,(R Z5425 u91 91),Z1499,Z1499⟩,⟨Z2332,Z6040,Z2332,Z2332⟩,⟨Z3384,(R Z6831 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z777,Z4777,Z777,Z777⟩,⟨Z1724,Z5524,Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6304,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z6992 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R Z7316 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R (R Z4990 u14 14) u78 78),Z1053,Z1053⟩,⟨(R u104 Z1954 104),Z5693,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2839,(R Z6548 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4093 u14 14) u78 78),(R (R Z7578 u28 28) u88 88),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5243,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u108 108),Z5838,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6751,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z584,Z4496,(R (R Z7839 u108 108) u119 119),Z584⟩,⟨Z1579,(R Z5447 u91 91),Z1579,Z1579⟩,⟨(R u126 Z2377 126),Z6116,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z6862 u119 119),Z3441,Z3441⟩⟩,⟨⟨Z809,Z4843,Z809,Z809⟩,⟨Z1758,Z5561,Z1758,Z1758⟩,⟨Z2570,Z6356,Z2570,Z2570⟩,⟨Z3656,(R Z7064 u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R Z7107 u88 88),(R u1 Z13 1)⟩,⟨Z859,(R (R Z4923 u14 14) u78 78),Z859,Z859⟩,⟨Z1827,Z5609,Z1827,Z1827⟩,⟨(R u116 Z2643 116),Z6418,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R Z7419 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,(R (R Z5015 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u71 Z2018 71),Z5733,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z6628 u119 119),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4197,(R (R Z7629 u108 108) u119 119),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5272,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2256,Z5970,Z2256,Z2256⟩,⟨(R (R Z3259 u119 119) u128 128),Z6785,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R Z649 u78 78),Z4666,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1635,(R Z5483 u91 91),Z1635,Z1635⟩,⟨(R u107 Z2433 107),(R Z6194 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3524,Z6903,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R Z7141 u108 108),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4956 u14 14) u78 78) u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1879,Z5646,Z1879,Z1879⟩,⟨Z2720,Z6460,Z2720,Z2720⟩⟩,⟨⟨(R Z297 u78 78),Z4026,Z7494,(R Z297 u78 78)⟩,⟨(R u7 Z1135 7),(R (R Z5042 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),Z5768,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6713,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,(R Z4343 u91 91),(R (R Z7708 u88 88) u108 108),Z493⟩,⟨Z1476,Z5302,Z1476,Z1476⟩,⟨Z2310,Z6002,Z2310,Z2310⟩,⟨Z3341,Z6809,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4739 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5509,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6256 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3577,Z6951,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R Z7223 u108 108),(R u65 Z64 65)⟩,⟨(R u20 Z976 20),(R (R Z4975 u14 14) u78 78),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1923,Z5670,Z1923,Z1923⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6510 u88 88),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4071 u14 14) u78 78),(R Z7524 u28 28),(R u71 Z328 71)⟩,⟨(R u20 Z1193 20),(R Z5218 u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2141,Z5819,Z2141,Z2141⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6737 u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4418,(R (R Z7755 u28 28) u108 108),Z557⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5431 u91 91),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2342,Z6052,Z2342,Z2342⟩,⟨Z3390,(R (R Z6838 u88 88) u119 119),Z3390,Z3390⟩⟩,⟨⟨(R Z782 u14 14),(R Z4809 u91 91),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1735,Z5530,Z1735,Z1735⟩,⟨(R u121 Z2538 121),Z6316,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,(R Z7012 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R Z7347 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R (R Z4995 u14 14) u78 78),Z1060,Z1060⟩,⟨(R u104 Z1961 104),Z5700,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2848 u56 56),(R (R Z6566 u28 28) u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4097 u14 14) u78 78),(R (R Z7584 u88 88) u108 108),(R u71 Z365 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5248,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z5848,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6755,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),Z4528,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1588,(R Z5452 u91 91),Z1588,Z1588⟩,⟨(R u126 Z2388 126),(R Z6130 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,(R Z6878 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z819 1),Z4849,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1762,Z5576,Z1762,Z1762⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6364 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3665,(R Z7072 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R (R Z7118 u28 28) u88 88),(R u1 Z18 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R Z4927 u14 14) u78 78),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u104 Z1845 104),Z5615,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6426,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z247,Z3885,(R Z7445 u28 28),Z247⟩,⟨(R Z1102 u30 30),(R (R Z5020 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5738,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2955 121),Z6642,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4229,(R (R Z7648 u28 28) u108 108),(R u26 Z450 26)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5285,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2260,Z5978,Z2260,Z2260⟩,⟨Z3318,Z6794,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),Z4686,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u128 128),(R Z5488 u91 91),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u107 Z2439 107),Z6208,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3534,Z6919,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z7175,Z35⟩,⟨(R u20 Z922 20),(R (R (R Z4961 u14 14) u78 78) u91 91),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1894,Z5653,Z1894,Z1894⟩,⟨Z2729,(R Z6478 u108 108),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4055 u14 14) u78 78),(R Z7502 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5047 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5773,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),Z6719,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4355 u91 91),(R (R (R Z7729 u88 88) u108 108) u119 119),(R Z519 u43 43)⟩,⟨Z1484,Z5309,Z1484,Z1484⟩,⟨Z2319,(R Z6014 u108 108),Z2319,Z2319⟩,⟨Z3355,(R Z6814 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4744 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5514,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2482 104),Z6272,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3593,Z6963,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7248 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z4980 u14 14) u78 78),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1943,Z5683,Z1943,Z1943⟩,⟨(R u62 Z2781 62),(R Z6524 u88 88),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4079 u14 14) u78 78),Z7539,(R u71 Z332 71)⟩,⟨Z1235,Z5224,Z1235,Z1235⟩,⟨Z2154,Z5824,Z2154,Z2154⟩,⟨(R (R Z3120 u108 108) u128 128),Z6741,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),Z4452,(R Z7772 u108 108),(R Z569 u28 28)⟩,⟨Z1560,(R Z5437 u91 91),Z1560,Z1560⟩,⟨Z2347,Z6072,Z2347,Z2347⟩,⟨Z3417,(R Z6842 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z794,Z4814,Z794,Z794⟩,⟨Z1743,Z5538,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6328,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3637,Z7039,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3863,(R Z7366 u108 108),(R u20 Z161 20)⟩,⟨Z1070,(R (R Z5000 u14 14) u78 78),Z1070,Z1070⟩,⟨(R Z1975 u118 118),Z5709,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4102 u14 14) u78 78),(R Z7591 u28 28),(R u1 Z389 1)⟩,⟨Z1352,Z5256,Z1352,Z1352⟩,⟨(R u107 Z2233 107),Z5859,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3206 126),Z6764,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4548,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1600 u91 91),(R Z5457 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2403,Z6142,Z2403,Z2403⟩,⟨Z3472,Z6886,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z827 1),Z4863,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z5582,Z1788,Z1788⟩,⟨(R u116 Z2590 116),(R Z6386 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3675,(R Z7084 u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R (R Z7124 u88 88) u108 108),(R u65 Z22 65)⟩,⟨(R u26 Z882 26),(R (R Z4932 u14 14) u78 78),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u104 Z1851 104),Z5628,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6436 u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z3974 u14 14) u78 78),(R Z7457 u108 108),(R Z272 u14 14)⟩,⟨Z1119,(R (R Z5032 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5748,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2959 121),(R Z6660 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z470,(R Z4315 u91 91),(R (R Z7688 u28 28) u88 88),Z470⟩,⟨Z1461,Z5290,Z1461,Z1461⟩,⟨(R Z2266 u43 43),(R Z5986 u88 88),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3322,Z6798,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z4706,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5494 u91 91),Z1659,Z1659⟩,⟨(R u107 Z2444 107),Z6224,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3564,Z6926,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R Z7198 u108 108),(R u1 Z40 1)⟩,⟨Z956,(R (R Z4966 u14 14) u78 78),Z956,Z956⟩,⟨Z1902,Z5658,Z1902,Z1902⟩,⟨Z2738,(R (R Z6494 u28 28) u88 88),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4063 u14 14) u78 78) u91 91),(R Z7511 u119 119),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5053 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5778,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3045 121),Z6724,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4366 u91 91),(R Z7738 u28 28),(R Z540 u91 91)⟩,⟨Z1495,(R Z5420 u91 91),Z1495,Z1495⟩,⟨Z2323,(R Z6028 u119 119),Z2323,Z2323⟩,⟨Z3375,Z6822,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z4749 u14 14) u78 78),Z758,Z758⟩,⟨Z1706,Z5519,Z1706,Z1706⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6292 u119 119),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3608,Z6976,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7294,Z88⟩,⟨Z1046,(R (R Z4985 u14 14) u78 78),Z1046,Z1046⟩,⟨Z1949,Z5688,Z1949,Z1949⟩,⟨(R Z2795 u56 56),(R Z6538 u28 28),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4084 u14 14) u78 78),(R Z7553 u108 108),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5233,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2162 u58 58),Z5831,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6747 u119 119),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z577,Z4482,(R Z7802 u119 119),Z577⟩,⟨Z1571,(R Z5442 u91 91),Z1571,Z1571⟩,⟨(R u62 Z2356 62),(R Z6100 u119 119),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z6849,Z3427,Z3427⟩⟩,⟨⟨(R Z805 u78 78),Z4836,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1752,Z5547,Z1752,Z1752⟩,⟨Z2556,(R Z6348 u119 119),Z2556,Z2556⟩,⟨Z3645,Z7044,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3873,(R Z7400 u88 88),(R Z190 u84 84)⟩,⟨Z1075,(R (R Z5005 u14 14) u78 78),Z1075,Z1075⟩,⟨(R u7 Z1993 7),Z5713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),(R Z6600 u119 119),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4108 u14 14) u78 78),(R Z7601 u108 108),(R u1 Z402 1)⟩,⟨Z1360,Z5261,Z1360,Z1360⟩,⟨(R (R u107 Z2237 107) u108 108),Z5954,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3229,(R Z6769 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R Z621 u14 14),Z4567,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1604 u91 91),(R Z5463 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2415,Z6172,Z2415,Z2415⟩,⟨Z3509,(R Z6890 u88 88),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z843 65),Z4879,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1799 107),Z5591,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2625,Z6404,Z2625,Z2625⟩,⟨Z3708,Z7095,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,Z7101,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4900,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,⟨(R Z2637 u52 52),(R Z6412 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R Z7413 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5011 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5727,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6618,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4119 u14 14) u78 78),(R Z7619 u108 108),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),Z5267,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2253,Z5964,Z2253,Z2253⟩,⟨(R Z3235 u64 64),Z6780,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z644,Z4645,Z644,Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5471 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),Z6188,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,(R Z6897 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7131 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4953 u14 14) u78 78) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5638,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6452 u88 88),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4010,(R Z7490 u88 88),(R Z294 u78 78)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5038 u14 14) u78 78),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u104 Z2078 104),Z5763,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2964 121),(R (R Z6698 u108 108) u119 119),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4330 u91 91),(R (R (R Z7696 u28 28) u88 88) u119 119),(R Z490 u90 90)⟩,⟨(R Z1472 u30 30),Z5298,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2302,Z5996,Z2302,Z2302⟩,⟨Z3331,Z6806,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R Z5504 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2458,Z6248,Z2458,Z2458⟩,⟨Z3572,Z6946,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R Z7217 u28 28),(R u1 Z45 1)⟩,⟨(R Z969 u91 91),(R (R Z4972 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1920,Z5666,Z1920,Z1920⟩,⟨Z2764,(R Z6504 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4068 u14 14) u78 78),(R (R Z7518 u88 88) u108 108),(R u71 Z325 71)⟩,⟨(R u20 Z1183 20),(R Z5214 u91 91),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2136,Z5785,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6734,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z551,Z4392,(R (R Z7750 u28 28) u108 108),Z551⟩,⟨(R u126 Z1530 126),(R Z5426 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z6044,Z2334,Z2334⟩,⟨Z3385,(R Z6832 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z778,Z4782,Z778,Z778⟩,⟨Z1726,Z5525,Z1726,Z1726⟩,⟨(R u57 Z2521 57),(R Z6308 u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3615,(R (R Z6997 u28 28) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R Z7322 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z4991 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1955,Z5694,Z1955,Z1955⟩,⟨Z2840,(R (R Z6554 u28 28) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4094 u14 14) u78 78),(R Z7580 u88 88),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z5245,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u108 108),Z5839,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6752,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z586,Z4506,Z586,Z586⟩,⟨Z1581,(R Z5448 u91 91),Z1581,Z1581⟩,⟨(R u126 Z2380 126),Z6118,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z6865 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z810 u78 78),Z4845,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1759,Z5562,Z1759,Z1759⟩,⟨Z2579,(R Z6358 u88 88),Z2579,Z2579⟩,⟨Z3658,Z7068,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7108 u28 28),(R u1 Z15 1)⟩,⟨Z864,(R (R Z4924 u14 14) u78 78),Z864,Z864⟩,⟨Z1833,Z5610,Z1833,Z1833⟩,⟨(R u116 Z2647 116),Z6419,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R Z7430 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5016 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),Z5734,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z6632,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4199,(R (R Z7633 u28 28) u88 88),(R u65 Z431 65)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5273,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2257,Z5972,Z2257,Z2257⟩,⟨(R Z3260 u128 128),Z6786,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4668,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1638,(R Z5484 u91 91),Z1638,Z1638⟩,⟨(R u107 Z2434 107),Z6200,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3525,Z6905,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R Z7154 u108 108),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4958 u14 14) u78 78) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1885,Z5648,Z1885,Z1885⟩,⟨Z2722,Z6464,Z2722,Z2722⟩⟩,⟨⟨(R Z298 u78 78),Z4030,Z7495,(R Z298 u78 78)⟩,⟨(R u7 Z1137 7),(R (R Z5043 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z5769,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,Z6716,Z3018,Z3018⟩⟩,⟨⟨Z514,(R Z4346 u91 91),(R (R Z7714 u88 88) u108 108),Z514⟩,⟨Z1478,Z5303,Z1478,Z1478⟩,⟨Z2313,Z6004,Z2313,Z2313⟩,⟨Z3351,Z6810,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4740 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5510,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2477 u64 64),Z6260,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,Z6953,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R Z7227 u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z982 20),(R (R Z4977 u14 14) u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨(R Z2771 u119 119),(R Z6512 u88 88),(R Z2771 u119 119),(R Z2771 u119 119)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4072 u14 14) u78 78),(R Z7525 u28 28),(R u71 Z329 71)⟩,⟨(R u20 Z1194 20),(R Z5220 u91 91),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2143,Z5821,Z2143,Z2143⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6738 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z559,Z4420,(R (R Z7763 u28 28) u108 108),Z559⟩,⟨Z1553,(R Z5433 u91 91),Z1553,Z1553⟩,⟨Z2344,Z6056,Z2344,Z2344⟩,⟨Z3412,(R Z6839 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z783,(R Z4811 u91 91),Z783,Z783⟩,⟨Z1736,Z5531,Z1736,Z1736⟩,⟨(R u121 Z2541 121),Z6318,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7031 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R (R Z7349 u88 88) u108 108),Z141⟩,⟨Z1062,(R (R Z4996 u14 14) u78 78),Z1062,Z1062⟩,⟨(R u104 Z1963 104),Z5701,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2849 u56 56),(R (R Z6568 u28 28) u119 119),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4099 u14 14) u78 78),(R Z7588 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5251,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2228 107),Z5852,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3198 126),Z6756,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4531,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1589,(R Z5453 u91 91),Z1589,Z1589⟩,⟨(R u126 Z2391 126),(R Z6132 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R (R Z6880 u108 108) u119 119),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z821 1),Z4857,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1764,Z5577,Z1764,Z1764⟩,⟨(R Z2585 u58 58),Z6368,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3668,(R Z7078 u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7120 u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z877 20),(R (R Z4929 u14 14) u78 78),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u116 Z1847 116),Z5616,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2694 116),Z6428,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3886,(R Z7446 u28 28),(R Z268 u14 14)⟩,⟨Z1107,(R (R Z5029 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u104 Z2067 104),Z5739,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2956 121),Z6644,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4238,(R Z7656 u108 108),(R u26 Z456 26)⟩,⟨Z1447,Z5286,Z1447,Z1447⟩,⟨Z2261,Z5980,Z2261,Z2261⟩,⟨Z3319,(R Z6795 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),Z4688,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5489 u91 91),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u107 Z2440 107),Z6212,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3545,Z6920,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R Z7184 u108 108),(R u1 Z36 1)⟩,⟨(R u20 Z926 20),(R (R (R Z4962 u14 14) u78 78) u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1895,Z5655,Z1895,Z1895⟩,⟨Z2731,(R Z6480 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4056 u14 14) u78 78),Z7504,(R u7 Z313 7)⟩,⟨(R u7 Z1145 7),(R (R Z5049 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z5774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),(R Z6720 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4356 u91 91),(R Z7733 u28 28),(R u107 Z523 107)⟩,⟨Z1485,Z5312,Z1485,Z1485⟩,⟨Z2320,(R Z6016 u108 108),Z2320,Z2320⟩,⟨Z3359,(R Z6817 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4745 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5515,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,(R Z6278 u108 108),Z2484,Z2484⟩,⟨Z3594,Z6965,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R (R Z7253 u28 28) u108 108),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z4981 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1945 u40 40),Z5685,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2789 62),(R (R Z6530 u88 88) u119 119),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4080 u14 14) u78 78),(R Z7542 u108 108),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5227,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2157 u58 58),Z5826,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3124,Z6742,Z3124,Z3124⟩⟩,⟨⟨Z573,Z4469,(R Z7778 u108 108),Z573⟩,⟨Z1562,(R Z5438 u91 91),Z1562,Z1562⟩,⟨Z2348,Z6076,Z2348,Z2348⟩,⟨Z3422,(R (R Z6844 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z801,Z4816,Z801,Z801⟩,⟨Z1746,Z5540,Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z6334 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7040,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z163,Z3864,(R Z7373 u108 108),Z163⟩,⟨Z1072,(R (R Z5001 u14 14) u78 78),Z1072,Z1072⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z6586 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4103 u14 14) u78 78),(R (R Z7593 u28 28) u108 108),(R u1 Z392 1)⟩,⟨Z1353,Z5257,Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z5862,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3209 126),Z6765,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,Z4558,Z599,Z599⟩,⟨(R Z1601 u91 91),(R Z5458 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2404,Z6148,Z2404,Z2404⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z828 1),Z4864,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1789 u43 43),Z5583,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2602 116),Z6392,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3677,(R Z7085 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7127 u88 88) u119 119),(R u65 Z23 65)⟩,⟨(R u26 Z884 26),(R (R Z4933 u14 14) u78 78),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u116 Z1854 116),Z5630,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2700 116),Z6440,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z285,(R Z3990 u91 91),(R Z7464 u108 108),Z285⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5034 u14 14) u78 78),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5749,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z481,(R Z4322 u91 91),(R (R Z7689 u28 28) u88 88),Z481⟩,⟨Z1464,Z5291,Z1464,Z1464⟩,⟨(R Z2267 u43 43),(R Z5988 u88 88),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3323,Z6799,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),Z4716,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5495 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2446 107),(R Z6232 u119 119),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3566,(R Z6928 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,Z7203,(R u1 Z41 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4967 u14 14) u78 78),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1903,Z5659,Z1903,Z1903⟩,⟨Z2740,(R (R Z6496 u28 28) u88 88),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4064 u14 14) u78 78) u91 91),(R (R Z7512 u28 28) u88 88),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5056 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5779,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6727 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z546,(R Z4367 u91 91),(R Z7741 u28 28),Z546⟩,⟨Z1496,(R Z5421 u91 91),Z1496,Z1496⟩,⟨Z2325,Z6030,Z2325,Z2325⟩,⟨Z3376,(R Z6825 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z764,(R (R Z4750 u14 14) u78 78),Z764,Z764⟩,⟨Z1712,Z5520,Z1712,Z1712⟩,⟨Z2507,Z6294,Z2507,Z2507⟩,⟨Z3610,(R Z6978 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R Z7303 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R (R Z4986 u14 14) u78 78),Z1047,Z1047⟩,⟨(R Z1950 u40 40),Z5689,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2836,(R Z6542 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4089 u14 14) u78 78),(R Z7561 u108 108),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5234,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z5833,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6748,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z578,Z4490,(R (R Z7814 u108 108) u119 119),Z578⟩,⟨Z1572,(R Z5443 u91 91),Z1572,Z1572⟩,⟨(R u62 Z2360 62),Z6104,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,(R Z6852 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z806 u78 78),Z4837,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1753,Z5549,Z1753,Z1753⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3647,(R Z7049 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3874,(R Z7401 u28 28),(R Z191 u84 84)⟩,⟨Z1076,(R (R Z5006 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),Z6602,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4114 u14 14) u78 78),Z7605,(R u1 Z405 1)⟩,⟨(R Z1362 u28 28),Z5262,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5956,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3231,Z6772,Z3231,Z3231⟩⟩,⟨⟨(R Z623 u14 14),Z4570,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1605 u91 91),(R Z5466 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2417,Z6176,Z2417,Z2417⟩,⟨Z3510,(R Z6891 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z845 65),Z4881,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1802 107),Z5592,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2630,(R Z6406 u88 88),Z2630,Z2630⟩,⟨Z3710,(R Z7096 u88 88),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40752 ok40752)
