import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30243 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1106004) (lf 7305766419586253045782) (lf 90117)) (node (lf 10847144907794593103878) (lf 15033172040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569923) (lf 126450951569480) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 972854494452875272) (lf 2007277) (lf 2007277))) (node (node (lf 106507) (lf 112159246352456) (lf 130856380121120) (lf 106507)) (node (lf 11745452199) (lf 9150449846254446313516) (lf 11745452199) (lf 11745452199)) (node (lf 1013431976714764496) (lf 1130480481410842632) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244321) (lf 118759604944904) (lf 3244321) (lf 3244321))) (node (node (lf 46732801122309) (lf 8043555118842196099096) (lf 7453340386469849055280) (lf 46732801122309)) (node (lf 105565935583406) (lf 5772050484) (lf 105565935583406) (lf 105565935583406)) (node (lf 8121032777) (lf 1130531059751780372) (lf 8121032777) (lf 8121032777)) (node (lf 3457357) (lf 6493992581253686394892) (lf 3457357) (lf 3457357))) (node (node (lf 156132597465100) (lf 981870487788011548) (lf 1044949476047650886) (lf 156132597465100)) (node (lf 126457193447558) (lf 123151745466422) (lf 126457193447558) (lf 126457193447558)) (node (lf 679987) (lf 1130512369530224682) (lf 679987) (lf 679987)) (node (lf 3473789) (lf 999880487445200916) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204359) (lf 1026915279751708683) (lf 999917874599149590) (lf 1204359)) (node (lf 102816082665643) (lf 15301640276) (lf 102816082665643) (lf 102816082665643)) (node (lf 136354476007576) (lf 1008918473831350348) (lf 136354476007576) (lf 136354476007576)) (node (lf 3187075) (lf 972859992011096072) (lf 3187075) (lf 3187075))) (node (node (lf 918828891648401540) (lf 5772050443) (lf 1044949473765949476) (lf 918828891648401540)) (node (lf 105564995960976) (lf 1026915279752052780) (lf 105564995960976) (lf 105564995960976)) (node (lf 57731139264581) (lf 1103489669972656136) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375405) (lf 7453376393276635529224) (lf 3375405) (lf 3375405))) (node (node (lf 47832446984211) (lf 981868287690965016) (lf 891817192172601406) (lf 47832446984211)) (node (lf 140750441922736) (lf 119853881704500) (lf 140750441922736) (lf 140750441922736)) (node (lf 13355929156955920744490) (lf 1130531059885998102) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3490139) (lf 8781415867995595816972) (lf 3490139) (lf 3490139))) (node (node (lf 14966579351) (lf 442420) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 7527136375461634375738) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 107764488511556) (lf 1728691) (lf 1728691)) (node (lf 112159246352395) (lf 882806691967041556) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 4630683653) (lf 9060286518) (lf 1044926379994693664) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 126458870415456) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14832853197) (lf 123152416637012) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 6272631650169745866760) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 136348502523990) (lf 972885282792177702) (lf 1187857)) (node (lf 34638307581975) (lf 105557411676212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892455) (lf 1103463281961631756) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 8781695088973470040072) (lf 3408183) (lf 3408183))) (node (node (lf 1261025489527685140) (lf 10469670940) (lf 122059750834270) (lf 1261025489527685140)) (node (lf 14161633475) (lf 1035930175722176566) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 134705744511008) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 8191210129628363997196) (lf 3408231) (lf 3408231))) (node (node (lf 3422855203) (lf 13690830902) (lf 3422855203) (lf 3422855203)) (node (lf 121509793849541) (lf 918839882737614912) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798679) (lf 1130525565414785092) (lf 7986798679) (lf 7986798679)) (node (lf 981868287690473483) (lf 118761215655956) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 581639) (lf 102260219002891) (lf 891817184522125344) (lf 581639)) (node (lf 1062946280693858444) (lf 837764092583657516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123160269373598) (lf 8412724223781565628506) (lf 123160269373598) (lf 123160269373598)) (node (lf 3227925) (lf 828755799051681800) (lf 3227925) (lf 3227925))) (node (node (lf 5570207763) (lf 702645111867277336) (lf 7453340383171314171946) (lf 5570207763)) (node (lf 105015911276715) (lf 1116998268757737524) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407143526599) (lf 137998641659924) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 8781316788803793485836) (lf 3547567) (lf 3547567))) (node (node (lf 12550660253) (lf 864776894657511452) (lf 999917877283504190) (lf 12550660253)) (node (lf 125357547602052) (lf 123151745351734) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976881) (lf 1103478676869480486) (lf 7449976881) (lf 7449976881)) (node (lf 3424627) (lf 999913475881549836) (lf 3424627) (lf 3424627))) (node (node (lf 55528894275589) (lf 12483117114) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989323) (lf 1026926275271098432) (lf 6375989323) (lf 6375989323)) (node (lf 141303956054201) (lf 134705745363048) (lf 141303956054201) (lf 141303956054201)) (node (lf 85770967367708) (lf 828753600967917590) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 286727) (lf 15301927012) (lf 972885281718435862) (lf 286727)) (node (lf 95668720124038) (lf 16643981384) (lf 95668720124038) (lf 95668720124038)) (node (lf 1531287650685304852) (lf 1008918473160163404) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986864223) (lf 6124985639985762959368) (lf 7986864223) (lf 7986864223))) (node (node (lf 42334217707533) (lf 125353386082376) (lf 828759099465662500) (lf 42334217707533)) (node (lf 16040452263) (lf 918828887621337132) (lf 16040452263) (lf 16040452263)) (node (lf 1153045214430691536) (lf 1130485978969063432) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227941) (lf 7231979435594699227144) (lf 3227941) (lf 3227941))) (node (node (lf 86321931657349) (lf 1035911484024455192) (lf 936856486444302384) (lf 86321931657349)) (node (lf 105015844126878) (lf 126450682986548) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638249700) (lf 1130494776001740822) (lf 15638249700) (lf 15638249700)) (node (lf 3424597) (lf 828753600296828940) (lf 3424597) (lf 3424597))) (node (node (lf 120956816359564) (lf 102266124582956) (lf 1044949476316086346) (lf 120956816359564)) (node (lf 40136939708425) (lf 136347495612470) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 1103509463463952426) (lf 2007267) (lf 2007267)) (node (lf 3383707) (lf 972867689397911572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 4832264203) (lf 765702099425329184) (lf 1597587)) (node (lf 95669055742114) (lf 14630469718) (lf 95669055742114) (lf 95669055742114)) (node (lf 1558297154224275530) (lf 1035940071595622476) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 747672307484590088) (lf 3260675) (lf 3260675))) (node (node (lf 647185) (lf 125351037141003) (lf 828759099599880230) (lf 647185)) (node (lf 3959857203) (lf 8412697176895033917484) (lf 3959857203) (lf 3959857203)) (node (lf 107598678076773038304280612) (lf 1103492968507588616) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178801) (lf 8560181037701221892104) (lf 3178801) (lf 3178801))) (node (node (lf 84023517546408279848181766) (lf 981868287690981400) (lf 1044939579503476798) (lf 84023517546408279848181766)) (node (lf 5033730115) (lf 1117015860944044084) (lf 5033730115) (lf 5033730115)) (node (lf 7315742797) (lf 138000118136864) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 936845488911941644) (lf 3408225) (lf 3408225))) (node (node (lf 53330676293661) (lf 13690830900) (lf 53330676293661) (lf 53330676293661)) (node (lf 14631403723) (lf 8412580091001303466042) (lf 14631403723) (lf 14631403723)) (node (lf 958549) (lf 134705745166440) (lf 958549) (lf 958549)) (node (lf 702645113813434392) (lf 1071957876316946452) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 11074084997) (lf 9060401206) (lf 882802288551657504) (lf 11074084997)) (node (lf 130304007577771) (lf 15301689444) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832738461) (lf 126450951569492) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 8560027915313891016712) (lf 3244301) (lf 3244301))) (node (node (lf 2214731785) (lf 1117012562409111559) (lf 972886382303821862) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 5771804724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 56631493189671) (lf 1130493675819008012) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440955) (lf 6124985642184786214924) (lf 3440955) (lf 3440955))) (node (node (lf 119307280507017) (lf 125354795368476) (lf 127557845844072) (lf 119307280507017)) (node (lf 46734143692867) (lf 918839882200645686) (lf 46734143692867) (lf 46734143692867)) (node (lf 909415) (lf 1103478676735262756) (lf 909415) (lf 909415)) (node (lf 3441003) (lf 936856484028383244) (lf 3441003) (lf 3441003))) (node (node (lf 11476967587) (lf 15033172022) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301381) (lf 105558888316992) (lf 121510062301381) (lf 121510062301381)) (node (lf 16645021926) (lf 1130514570432561222) (lf 16645021926) (lf 16645021926)) (node (lf 1116976279532273688) (lf 1044953870738718740) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1630343) (lf 102261695397899) (lf 118760409694240) (lf 1630343)) (node (lf 4228259887) (lf 981879282806997036) (lf 4228259887) (lf 4228259887)) (node (lf 1843297) (lf 1026940568922259546) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 972870987127537672) (lf 3227927) (lf 3227927))) (node (node (lf 1220755) (lf 10200989720) (lf 8560172049193664806954) (lf 1220755)) (node (lf 1126004372998078634) (lf 119852807815220) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266394310) (lf 1103478675661520916) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 936831195260567564) (lf 3260743) (lf 3260743))) (node (node (lf 14698373277) (lf 1008892084880850972) (lf 972886384317087812) (lf 14698373277)) (node (lf 43435608825923) (lf 1008918473160097846) (lf 43435608825923) (lf 43435608825923)) (node (lf 1657385143260479536) (lf 1130507971215212582) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3408249) (lf 8781650055176219508748) (lf 3408249) (lf 3408249))) (node (node (lf 125905692565667) (lf 12885590080) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 5772050504) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812229816) (lf 1130534363252768862) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 85769020735499) (lf 972870988067061782) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 972886381230080022) (lf 286739)) (node (lf 1035923583015338118) (lf 123158993305676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232641372183) (lf 981896874993303628) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 936830095480487944) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 81000834017453136398098442) (lf 112159246434380) (lf 114361558663204) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 9150503889449974857772) (lf 4362477613) (lf 4362477613)) (node (lf 7181492323) (lf 1103473177297993736) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 972881982243979272) (lf 3227943) (lf 3227943))) (node (node (lf 83572884127876) (lf 1008889885857595416) (lf 936857585955946544) (lf 83572884127876)) (node (lf 175926223028256) (lf 123151745466420) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930565173323) (lf 1103489670912180246) (lf 59930565173323) (lf 59930565173323)) (node (lf 3359063) (lf 972868788372684812) (lf 3359063) (lf 3359063))) (node (node (lf 6375612447) (lf 11543412780) (lf 1044957173300133982) (lf 6375612447)) (node (lf 1477237857281687560) (lf 119853881704502) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 2023651) (lf 1130512369932877872) (lf 2023651) (lf 2023651)) (node (lf 3506559) (lf 7231871355800711905300) (lf 3506559) (lf 3506559)))) (node (node (node (lf 872488965) (lf 5771788299) (lf 114360215437344) (lf 872488965)) (node (lf 1417261) (lf 868438) (lf 1417261) (lf 1417261)) (node (lf 1558297154224275530) (lf 126450683002964) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 855758700152094728) (lf 3449251) (lf 3449251))) (node (node (lf 81605370723245044590002182) (lf 119852807929867) (lf 891813892429758502) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8412724198492798189612) (lf 12550824099) (lf 12550824099)) (node (lf 128108474425541) (lf 134704671031304) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309873) (lf 118761215557640) (lf 3309873) (lf 3309873))) (node (node (lf 83573018345606) (lf 8412697165899917639704) (lf 118760410644548) (lf 83573018345606)) (node (lf 6644359235) (lf 136347495776308) (lf 6644359235) (lf 6644359235)) (node (lf 892973) (lf 108859503460384) (lf 892973) (lf 892973)) (node (lf 3539297) (lf 855785093665898508) (lf 3539297) (lf 3539297))) (node (node (lf 87046200935750735069642768) (lf 15033172020) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1495254455082893380) (lf 1026922976333430842) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2023543) (lf 138003206357054) (lf 2023543) (lf 2023543)) (node (lf 774702701744422923) (lf 8191237155624174780436) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 13221601413) (lf 123154362794038) (lf 104465953177632) (lf 13221601413)) (node (lf 97318390243469) (lf 16643981418) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332690001999) (lf 1035947767908483158) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162383) (lf 7010510420318724866056) (lf 3162383) (lf 3162383))) (node (node (lf 11879456909) (lf 123152416636939) (lf 1044949473900167206) (lf 11879456909)) (node (lf 16644513944) (lf 7113982004) (lf 16644513944) (lf 16644513944)) (node (lf 108203214782563847118798886) (lf 1130507969470382092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 7010429357724455305228) (lf 3244351) (lf 3244351))) (node (node (lf 119309428007061) (lf 774704904928591900) (lf 972885284402790462) (lf 119309428007061)) (node (lf 55531042054213) (lf 1008911876090232886) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960495) (lf 1130512369127571492) (lf 7449960495) (lf 7449960495)) (node (lf 3285391) (lf 936857583540027404) (lf 3285391) (lf 3285391))) (node (node (lf 12013854883) (lf 16643981366) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 981890277923536960) (lf 130306155323533) (lf 130306155323533)) (node (lf 206716307161204) (lf 1130525565549002822) (lf 206716307161204) (lf 206716307161204)) (node (lf 85765396856843) (lf 891795194289324054) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 79791760533807327459983364) (lf 105562176667712) (lf 114362497417248) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 94565113970732) (lf 7449468971) (lf 7449468971)) (node (lf 23623114784) (lf 1026943867457142880) (lf 23623114784) (lf 23623114784)) (node (lf 3408153) (lf 7305703361494888349704) (lf 3408153) (lf 3408153))) (node (node (lf 1466515) (lf 10201235480) (lf 855785096081817648) (lf 1466515)) (node (lf 35738356211759) (lf 136347495497780) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870068535266164902) (lf 1103489670777962516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424585) (lf 792710503452639244) (lf 3424585) (lf 3424585))) (node (node (lf 119859250970780) (lf 8412553052910864777244) (lf 999913479639646276) (lf 119859250970780)) (node (lf 56630151028807) (lf 1117004865827602486) (lf 56630151028807) (lf 56630151028807)) (node (lf 974965) (lf 1130514568285077542) (lf 974965) (lf 974965)) (node (lf 3506553) (lf 972859992816402452) (lf 3506553) (lf 3506553))) (node (node (lf 1026915284114751620) (lf 125357211287616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027423888) (lf 123151745466440) (lf 14027423888) (lf 14027423888)) (node (lf 2056379) (lf 630578716770140168) (lf 2056379) (lf 2056379)) (node (lf 425995) (lf 855785094336987158) (lf 425995) (lf 425995))))) (node (node (node (node (lf 1106053) (lf 864785690750451723) (lf 972888580253368342) (lf 1106053)) (node (lf 58827831894059) (lf 136353133035596) (lf 58827831894059) (lf 58827831894059)) (node (lf 136904298930329) (lf 8265123241897275113548) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249018049) (lf 828744803935240200) (lf 17249018049) (lf 17249018049))) (node (node (lf 112711552835717) (lf 1026932874287022156) (lf 936857585150640164) (lf 112711552835717)) (node (lf 106114751766673) (lf 1035922479140995116) (lf 106114751766673) (lf 106114751766673)) (node (lf 15369789603) (lf 1130500272620437512) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 936856483759947784) (lf 3162411) (lf 3162411))) (node (node (lf 30238247673875) (lf 83568655663128) (lf 1044949474571255856) (lf 30238247673875)) (node (lf 141300197695665) (lf 136347495612468) (lf 141300197695665) (lf 141300197695665)) (node (lf 58830516477995) (lf 1130514567211335702) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359067) (lf 7010528436916257636364) (lf 3359067) (lf 3359067))) (node (node (lf 1302679) (lf 125355869110316) (lf 1302679) (lf 1302679)) (node (lf 58829979639883) (lf 125351439925302) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 1130525564072607792) (lf 2056403) (lf 2056403)) (node (lf 9060122635) (lf 8191120062033862934548) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 1409392645) (lf 136347495333895) (lf 101166210138144) (lf 1409392645)) (node (lf 59926403964965) (lf 126458467762266) (lf 59926403964965) (lf 59926403964965)) (node (lf 14967070923) (lf 1026940568519524436) (lf 14967070923) (lf 14967070923)) (node (lf 3178761) (lf 114358336356360) (lf 3178761) (lf 3178761))) (node (node (lf 1302663) (lf 125351037157387) (lf 999900283486847014) (lf 1302663)) (node (lf 1387172460461703188) (lf 9150611975841031946284) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9003074085041039229092) (lf 1103509461182251016) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 999917873659625480) (lf 3473717) (lf 3473717))) (node (node (lf 18143619768341) (lf 10469408796) (lf 118760544862278) (lf 18143619768341)) (node (lf 15235326147) (lf 102260219002934) (lf 15235326147) (lf 15235326147)) (node (lf 15906676941) (lf 16443375648) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 1044936278015803404) (lf 3457381) (lf 3457381))) (node (node (lf 87046201075363972785569808) (lf 16643981364) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 114912724082885) (lf 1116994970223198266) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 1130534361105285182) (lf 8121147447) (lf 8121147447)) (node (lf 918817891967762443) (lf 8191246162823429537812) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 1105927) (lf 136348502523958) (lf 14497021984) (lf 1105927)) (node (lf 792728653582860428) (lf 1008900880973856812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376087631) (lf 123152416637014) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 936839991085285384) (lf 3293455) (lf 3293455))) (node (node (lf 14027202705) (lf 702645108377616408) (lf 8560289140584953397286) (lf 14027202705)) (node (lf 1414164371814629418) (lf 105558753935412) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407277777063) (lf 1130525561656688652) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408193) (lf 936830095748923404) (lf 3408193) (lf 3408193))) (node (node (lf 972878684850667668) (lf 1035913683047710748) (lf 972886383914434622) (lf 972878684850667668)) (node (lf 125907840311429) (lf 1116998268757737526) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040902830) (lf 1130525563267301412) (lf 16040902830) (lf 16040902830)) (node (lf 3457393) (lf 8781541968785162420236) (lf 3457393) (lf 3457393))) (node (node (lf 8338730055520019054755) (lf 12482953274) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 981890278997311552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905775456473) (lf 1130525565817438282) (lf 136905775456473) (lf 136905775456473)) (node (lf 85766739034123) (lf 7231862349700968775702) (lf 85766739034123) (lf 85766739034123)))) (node (node (node (lf 684626317392527492) (lf 1008911876090232843) (lf 14497218592) (lf 684626317392527492)) (node (lf 11879702699) (lf 864785691287486508) (lf 11879702699) (lf 11879702699)) (node (lf 141302345490649) (lf 1117018059967381604) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490077) (lf 855785093397463048) (lf 3490077) (lf 3490077))) (node (node (lf 29139004497941) (lf 125354526933016) (lf 999900284157935664) (lf 29139004497941)) (node (lf 96111964126363120197550110) (lf 1026932871938015284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121032807) (lf 114359142359060) (lf 8121032807) (lf 8121032807)) (node (lf 3244363) (lf 118756651302924) (lf 3244363) (lf 3244363))) (node (node (lf 18143888187405) (lf 1116978477548601372) (lf 1044953873959944260) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 126450682986550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974931) (lf 1130534359494672422) (lf 974931) (lf 974931)) (node (lf 3375485) (lf 882786895388737556) (lf 3375485) (lf 3375485))) (node (node (lf 30239724199971) (lf 13690830920) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107603027) (lf 1008926169741606984) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 7231754255613330292744) (lf 2056413) (lf 2056413)) (node (lf 12885426187) (lf 118759605059606) (lf 12885426187) (lf 12885426187)))))) (node (node (node (node (node (lf 155653) (lf 688139) (lf 972881983183503382) (lf 155653)) (node (lf 10847144912193109417990) (lf 15301640264) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119860928987282) (lf 136347495776328) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007261) (lf 8190984947447971807240) (lf 2007261) (lf 2007261))) (node (node (lf 352267) (lf 119852807815179) (lf 828753601907441700) (lf 352267)) (node (lf 12819226795) (lf 94563771940908) (lf 12819226795) (lf 12819226795)) (node (lf 1153045214564942040) (lf 1103463281693196296) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277089) (lf 999900281473581064) (lf 3277089) (lf 3277089))) (node (node (lf 83417800140907063963435012) (lf 8486276976612030644248) (lf 936853187909369904) (lf 83417800140907063963435012)) (node (lf 105565935583390) (lf 119852807913524) (lf 105565935583390) (lf 105565935583390)) (node (lf 136904835916005) (lf 1130534358286712852) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490125) (lf 828752500785184780) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305586188) (lf 1026906484061798428) (lf 999917877820375110) (lf 1279039888305586188)) (node (lf 15436669062) (lf 125351037157430) (lf 15436669062) (lf 15436669062)) (node (lf 13651122103079349665842) (lf 1130514568553513002) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3506557) (lf 1044916484389994516) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335431) (lf 3624304651) (lf 1044953870872936470) (lf 1335431)) (node (lf 102815948431523) (lf 15435874388) (lf 102815948431523) (lf 102815948431523)) (node (lf 136354476007576) (lf 9150593979034708475980) (lf 136354476007576) (lf 136354476007576)) (node (lf 3195139) (lf 8191029983444245594120) (lf 3195139) (lf 3195139))) (node (node (lf 918828892453707908) (lf 119855827861588) (lf 999917875538673700) (lf 918828892453707908)) (node (lf 105564995944592) (lf 1035922479141011500) (lf 105564995944592) (lf 105564995944592)) (node (lf 59930162520133) (lf 1130511267736879112) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440941) (lf 936857583271591944) (lf 3440941) (lf 3440941))) (node (node (lf 47832447049751) (lf 1035911484024717336) (lf 114361961480254) (lf 47832447049751)) (node (lf 140750441873584) (lf 1117012562409111604) (lf 140750441873584) (lf 140750441873584)) (node (lf 1941613) (lf 1130534358420930582) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 828759097855049740) (lf 3539291) (lf 3539291))) (node (node (lf 14966841503) (lf 12482723892) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 864793388674187322) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 134703329247300) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 9060384779) (lf 891813891221798932) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 4630814725) (lf 112155286749195) (lf 891806189405683744) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 15033253984) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832853149) (lf 1117015860944044116) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 6493992579054663139336) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 8191237165519779430438) (lf 1140957193)) (node (lf 65424633159703) (lf 4832280628) (lf 65424633159703) (lf 65424633159703)) (node (lf 61029942616135) (lf 1130484879725854732) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424567) (lf 5534689831825006821388) (lf 3424567) (lf 3424567))) (node (node (lf 1261021641035644936) (lf 10469687324) (lf 127557308973160) (lf 1261021641035644936)) (node (lf 15235375299) (lf 102261695397942) (lf 15235375299) (lf 15235375299)) (node (lf 7449960551) (lf 138004682096672) (lf 7449960551) (lf 7449960551)) (node (lf 3424615) (lf 8781505939988143390732) (lf 3424615) (lf 3424615))) (node (node (lf 6644080675) (lf 688182) (lf 6644080675) (lf 6644080675)) (node (lf 130305886871749) (lf 8043699256020504772672) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798647) (lf 1103509465208782916) (lf 7986798647) (lf 7986798647)) (node (lf 1026904286984699928) (lf 999913476418420756) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1122439) (lf 102260353220619) (lf 1044939574134423584) (lf 1122439)) (node (lf 1433647) (lf 94562832269356) (lf 1433647) (lf 1433647)) (node (lf 123160269373598) (lf 8486511200076538052698) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277077) (lf 7305676339897124077576) (lf 3277077) (lf 3277077))) (node (node (lf 3422740499) (lf 9150287705672744402968) (lf 936853187506716714) (lf 3422740499)) (node (lf 12819325107) (lf 112155286896692) (lf 12819325107) (lf 12819325107)) (node (lf 135805726941383) (lf 1103472078591655956) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162439) (lf 6272568601973985820684) (lf 3162439) (lf 3162439))) (node (node (lf 14698143901) (lf 85767544553500) (lf 1044953873557291070) (lf 14698143901)) (node (lf 1026932878448541828) (lf 7114129462) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944113) (lf 1130500274633703462) (lf 7449944113) (lf 7449944113)) (node (lf 3506547) (lf 1044949472155336716) (lf 3506547) (lf 3506547))) (node (node (lf 10773132750418740527108) (lf 136351925076026) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449731147) (lf 1035933474525855808) (lf 7449731147) (lf 7449731147)) (node (lf 136904835801273) (lf 134706148016238) (lf 136904835801273) (lf 136904835801273)) (node (lf 85767678558219) (lf 936839992024809494) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 155659) (lf 15436144742) (lf 8191237156723686408214) (lf 155659)) (node (lf 1035923583015338118) (lf 13690896460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308434414017740820) (lf 1035940071327039564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986733119) (lf 828743704423596040) (lf 7986733119) (lf 7986733119))) (node (node (lf 80999653353768227677749252) (lf 136348502523976) (lf 7231916400593078714404) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 8265060173910305767468) (lf 16040583343) (lf 16040583343)) (node (lf 1859683) (lf 134699301470216) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 7305766411889671651336) (lf 3309861) (lf 3309861))) (node (node (lf 702645114753925252) (lf 83569997676568) (lf 972885283463266352) (lf 702645114753925252)) (node (lf 1581121) (lf 7114227764) (lf 1581121) (lf 1581121)) (node (lf 136355080093924) (lf 1130496975025029142) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473749) (lf 7010510422517748121612) (lf 3473749) (lf 3473749))) (node (node (lf 1302559) (lf 105564659515436) (lf 122060287901790) (lf 1302559)) (node (lf 57729259986953) (lf 1008926169741606966) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007251) (lf 1130534359763107882) (lf 2007251) (lf 2007251)) (node (lf 3408255) (lf 8191093040436098662420) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 112155286732811) (lf 792723697592205344) (lf 1597603)) (node (lf 102266259734699) (lf 15033172054) (lf 102266259734699) (lf 102266259734699)) (node (lf 190221820584018) (lf 1117004865827848268) (lf 190221820584018) (lf 190221820584018)) (node (lf 3285391) (lf 765686706262507528) (lf 3285391) (lf 3285391))) (node (node (lf 385035) (lf 126452897726548) (lf 936845490656772134) (lf 385035)) (node (lf 3959873587) (lf 8486484153190006341676) (lf 3959873587) (lf 3959873587)) (node (lf 107598678076771388835266596) (lf 1130514566271811592) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211569) (lf 936859782294880264) (lf 3211569) (lf 3211569))) (node (node (lf 84023517546408279781031942) (lf 1035911484024733720) (lf 1071961177267748926) (lf 84023517546408279781031942)) (node (lf 6644342851) (lf 1035953265466703924) (lf 6644342851) (lf 6644342851)) (node (lf 7315742765) (lf 138000520839200) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 972874285930905612) (lf 3440993) (lf 3440993))) (node (node (lf 35736342700049) (lf 688180) (lf 35736342700049) (lf 35736342700049)) (node (lf 14631395522) (lf 8486367067296275890234) (lf 14631395522) (lf 14631395522)) (node (lf 958517) (lf 138004682702958) (lf 958517) (lf 958517)) (node (lf 702645106632753163) (lf 7305793440084505690132) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 13221568645) (lf 5771804683) (lf 891809487940616224) (lf 13221568645)) (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1826911) (lf 136347495776340) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 6272640657369000624136) (lf 3260685) (lf 3260685))) (node (node (lf 3288473609) (lf 1117012562409111563) (lf 936859784308146214) (lf 3288473609)) (node (lf 136902151184537) (lf 119852807667764) (lf 136902151184537) (lf 136902151184537)) (node (lf 61029808136231) (lf 747674511809495052) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473723) (lf 6272559594774731063308) (lf 3473723) (lf 3473723))) (node (node (lf 119309428007063) (lf 126454307012636) (lf 130856380727406) (lf 119309428007063)) (node (lf 55531042021443) (lf 105558753935414) (lf 55531042021443) (lf 55531042021443)) (node (lf 909359) (lf 1130507971080994852) (lf 909359) (lf 909359)) (node (lf 3457387) (lf 972885281047347212) (lf 3457387) (lf 3457387))) (node (node (lf 12013838499) (lf 15301640246) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323589) (lf 981890277923520576) (lf 130306155323589) (lf 130306155323589)) (node (lf 2039929) (lf 134704134668358) (lf 2039929) (lf 2039929)) (node (lf 10469212171) (lf 8560289130689348747284) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1122313) (lf 105562176553024) (lf 999906875724562464) (lf 1122313)) (node (lf 7449485359) (lf 1008900880973873196) (lf 7449485359) (lf 7449485359)) (node (lf 23623114846) (lf 9150612001129799385178) (lf 23623114846) (lf 23623114846)) (node (lf 3277079) (lf 8560054936911655288840) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 102264782405656) (lf 936857585553293354) (lf 12013707411)) (node (lf 1564735) (lf 123151745351732) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 1130500273425743892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 972859992279531532) (lf 3293511) (lf 3293511))) (node (node (lf 14698373267) (lf 1035913683047727132) (lf 972888583340376132) (lf 14698373267)) (node (lf 47833655337027) (lf 1026932871938015286) (lf 47833655337027) (lf 47833655337027)) (node (lf 202317522370608) (lf 1103489671985922086) (lf 202317522370608) (lf 202317522370608)) (node (lf 3424633) (lf 828744804740546580) (lf 3424633) (lf 3424633))) (node (node (lf 125905692565637) (lf 12885606464) (lf 125905692565637) (lf 125905692565637)) (node (lf 123709085556881) (lf 7114227784) (lf 123709085556881) (lf 123709085556881)) (node (lf 9187586568371679461560) (lf 1071984262515638376) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 11543085063) (lf 828759098526138390) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 8191246163922941165590) (lf 548883)) (node (lf 1400875) (lf 125358016593996) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672326) (lf 1008918473160179788) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 210014640521278) (lf 972858892499451912) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 95118293082253) (lf 112155958018059) (lf 936853187104063524) (lf 95118293082253)) (node (lf 4362477585) (lf 94563772039212) (lf 4362477585) (lf 4362477585)) (node (lf 6913024067) (lf 1130494775062216712) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 8191210127429340741640) (lf 3260711) (lf 3260711))) (node (node (lf 85771907383428) (lf 1035911484024471576) (lf 972886382974910512) (lf 85771907383428)) (node (lf 106115691389105) (lf 125351037157428) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930564976683) (lf 1130511268676403222) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408215) (lf 8191102043237306908684) (lf 3408215) (lf 3408215))) (node (node (lf 4228112407) (lf 11543429164) (lf 1071978771064406110) (lf 4228112407)) (node (lf 1663051) (lf 1117012562409111606) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 1130514568956166192) (lf 2023635) (lf 2023635)) (node (lf 3539327) (lf 7305658332095684329492) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1409359877) (lf 119852807651339) (lf 118758261948448) (lf 1409359877)) (node (lf 26941055131685) (lf 16643981398) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832853195) (lf 7114244180) (lf 14832853195) (lf 14832853195)) (node (lf 3482023) (lf 882780298318970888) (lf 3482023) (lf 3482023))) (node (node (lf 1187975) (lf 123154362794070) (lf 909828290939273254) (lf 1187975)) (node (lf 12550824083) (lf 1008900881645305900) (lf 12550824083) (lf 12550824083)) (node (lf 130307766132933) (lf 138003205914632) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 999913475613114376) (lf 3375413) (lf 3375413))) (node (node (lf 86871620378758) (lf 981868288764755992) (lf 999906881764573252) (lf 86871620378758)) (node (lf 13356277955) (lf 864793387331960886) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 134703462531104) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 882806691430170636) (lf 3375461) (lf 3375461))) (node (node (lf 87046201075363972919820312) (lf 15301640244) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1495254455082893324) (lf 1035930175722389562) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 991351) (lf 1130525565012131902) (lf 991351) (lf 991351)) (node (lf 83571943833624) (lf 8560172037099036901396) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 11074183301) (lf 123151745204235) (lf 107764488110112) (lf 11074183301)) (node (lf 130304007577765) (lf 918828887084269612) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510338135) (lf 119853881704534) (lf 6510338135) (lf 6510338135)) (node (lf 3211535) (lf 7231871349203642138632) (lf 3211535) (lf 3211535))) (node (node (lf 14026940557) (lf 1117015860944044043) (lf 999917875672891430) (lf 14026940557)) (node (lf 136352328261784) (lf 136347495350324) (lf 136352328261784) (lf 136352328261784)) (node (lf 128108608643271) (lf 1103490769752735756) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309887) (lf 7231790286609372577804) (lf 3309887) (lf 3309887))) (node (node (lf 119309428007049) (lf 85766739230748) (lf 8191237178713918963774) (lf 119309428007049)) (node (lf 55531042086981) (lf 1026926274868150326) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927759) (lf 1130514568150859812) (lf 7449927759) (lf 7449927759)) (node (lf 3375473) (lf 972886380558991372) (lf 3375473) (lf 3375473))) (node (node (lf 15235080355) (lf 105565599039546) (lf 15235080355) (lf 15235080355)) (node (lf 121509793800333) (lf 105560230510656) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303956300009) (lf 1103509465343000646) (lf 141303956300009) (lf 141303956300009)) (node (lf 85765531074571) (lf 114359275880470) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 9740205138888510980100) (lf 105558888153099) (lf 118760543928352) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1116987273641377836) (lf 4228243495) (lf 4228243495)) (node (lf 123710025212121) (lf 9150612004428334268512) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375389) (lf 7453277314084833198088) (lf 3375389) (lf 3375389))) (node (node (lf 1728659) (lf 10201251864) (lf 891813893100847152) (lf 1728659)) (node (lf 4362592311) (lf 112155823800372) (lf 4362592311) (lf 4362592311)) (node (lf 9076870067985174806694) (lf 1103490770289606676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457353) (lf 891789696731185164) (lf 3457353) (lf 3457353))) (node (node (lf 119859250954386) (lf 981870486714220572) (lf 1044949475913433156) (lf 119859250954386)) (node (lf 56630687899719) (lf 5772050486) (lf 56630687899719) (lf 56630687899719)) (node (lf 958563) (lf 134704134406182) (lf 958563) (lf 958563)) (node (lf 3539321) (lf 8191029990041315360788) (lf 3539321) (lf 3539321))) (node (node (lf 125355399856260) (lf 126456722931776) (lf 125355399856260) (lf 125355399856260)) (node (lf 123159329734800) (lf 126450683002952) (lf 123159329734800) (lf 123159329734800)) (node (lf 25502318700) (lf 6124949611188743929864) (lf 25502318700) (lf 25502318700)) (node (lf 1105974) (lf 882806692101259286) (lf 1105974) (lf 1105974))))) (node (node (node (node (lf 1204357) (lf 94567060389932) (lf 118761215672342) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 704596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16644833497) (lf 8486484170782192386124) (lf 16644833497) (lf 16644833497)) (node (lf 17248821441) (lf 7231799291609604079624) (lf 17248821441) (lf 17248821441))) (node (node (lf 112711552966797) (lf 112157300195335) (lf 972886382169604132) (lf 112711552966797)) (node (lf 864788446912544912) (lf 94565114216492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15504007363) (lf 134702523547656) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 972885280778911752) (lf 3195179) (lf 3195179))) (node (node (lf 47830433718291) (lf 83569997840408) (lf 1071971072335527984) (lf 47830433718291)) (node (lf 106115624272048) (lf 1008926169741606964) (lf 106115624272048) (lf 106115624272048)) (node (lf 13355938164705535475786) (lf 138003206029334) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391835) (lf 7305676342096147333132) (lf 3391835) (lf 3391835))) (node (node (lf 1564831) (lf 126455380754476) (lf 1564831) (lf 1564831)) (node (lf 99739700883462732043010058) (lf 126450951569462) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 1103509463866605616) (lf 2056371) (lf 2056371)) (node (lf 9060139019) (lf 7231916391796985692180) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 2483134469) (lf 136347495333899) (lf 882796790993436704) (lf 2483134469)) (node (lf 26941055082509) (lf 14630600794) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569931) (lf 1035947767908483156) (lf 14698569931) (lf 14698569931)) (node (lf 3211529) (lf 118756382867464) (lf 3211529) (lf 3211529))) (node (node (lf 1433735) (lf 126452897726550) (lf 1044936279760633894) (lf 1433735)) (node (lf 11363716796102272647188) (lf 1035922479409578028) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003056068993060733092) (lf 1130531058946473992) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506485) (lf 1044953869933412360) (lf 3506485) (lf 3506485))) (node (node (lf 13745439023113) (lf 10469425180) (lf 999907981276201030) (lf 13745439023113)) (node (lf 13624729795) (lf 102260353220662) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 16846028832) (lf 15906676909) (lf 15906676909)) (node (lf 3506533) (lf 7305766414088694906892) (lf 3506533) (lf 3506533))) (node (node (lf 1335331) (lf 12482723894) (lf 1335331) (lf 1335331)) (node (lf 121510062301387) (lf 105558888218688) (lf 121510062301387) (lf 121510062301387)) (node (lf 974951) (lf 1103490773510832196) (lf 974951) (lf 974951)) (node (lf 83571944095768) (lf 8560181044298291658772) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 73735) (lf 864793387331960843) (lf 122058139484192) (lf 73735)) (node (lf 1062946280693907620) (lf 1026915279751774252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376054863) (lf 1117015860944044118) (lf 6376054863) (lf 6376054863)) (node (lf 3326223) (lf 972868788104249352) (lf 3326223) (lf 3326223))) (node (node (lf 936845489248239752) (lf 702645109585575960) (lf 828759099868315690) (lf 936845489248239752)) (node (lf 172627486793778) (lf 981890277923356724) (lf 172627486793778) (lf 172627486793778)) (node (lf 135805324288199) (lf 1103509461450686476) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440961) (lf 972858892767887372) (lf 3440961) (lf 3440961))) (node (node (lf 7969822186296669536392) (lf 85769020932124) (lf 8560181067388035842110) (lf 7969822186296669536392)) (node (lf 125358017388738) (lf 5637734454) (lf 125358017388738) (lf 125358017388738)) (node (lf 1958062) (lf 1103509463061299236) (lf 1958062) (lf 1958062)) (node (lf 3482023) (lf 8191264172823892541452) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 9150566950839874437184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905775325369) (lf 1103509465611436106) (lf 136905775325369) (lf 136905775325369)) (node (lf 918820090991050763) (lf 936838892513165334) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 79174032212100) (lf 1026926274868150283) (lf 127557308317728) (lf 79174032212100)) (node (lf 11879702695) (lf 864785692092792876) (lf 11879702695) (lf 11879702695)) (node (lf 141302345490641) (lf 1117019159479009382) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522845) (lf 882806691161735176) (lf 3522845) (lf 3522845))) (node (node (lf 46731190542357) (lf 126454038577176) (lf 1044936280431722544) (lf 46731190542357)) (node (lf 106115691405487) (lf 1035940071326974004) (lf 106115691405487) (lf 106115691405487)) (node (lf 7047274569) (lf 138003206012948) (lf 7047274569) (lf 7047274569)) (node (lf 3293515) (lf 999876089398689804) (lf 3293515) (lf 3293515))) (node (node (lf 1279039888305586188) (lf 1035913683047989276) (lf 8781695121958818873412) (lf 1279039888305586188)) (node (lf 98531217821732469624815622) (lf 7114227766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974899) (lf 1103478677137915946) (lf 974899) (lf 974899)) (node (lf 3391869) (lf 891794094777696276) (lf 3391869) (lf 3391869))) (node (node (lf 56628540137507) (lf 688200) (lf 56628540137507) (lf 56628540137507)) (node (lf 5704933443) (lf 119853881704520) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 7305541231908302716936) (lf 2105589) (lf 2105589)) (node (lf 1105992) (lf 999900282413105174) (lf 1105992) (lf 1105992)))))) (node (node (node (node (node (lf 286725) (lf 1106006) (lf 7305793441184017317910) (lf 286725)) (node (lf 88859811120685952352403462) (lf 15435874376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734814781461) (lf 112155958083660) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 5534689829625983565832) (lf 1941725) (lf 1941725))) (node (node (lf 614411) (lf 123154362794056) (lf 828755800930730020) (lf 614411)) (node (lf 16040452267) (lf 981879282807144492) (lf 16040452267) (lf 16040452267)) (node (lf 1153045214564942032) (lf 1130484879457419272) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 1044936277747367944) (lf 3178789) (lf 3178789))) (node (node (lf 83418980732527781374738436) (lf 83567715975192) (lf 972881984928333872) (lf 83418980732527781374738436)) (node (lf 864796144299262110) (lf 123151745450036) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136355080093924) (lf 137998775877654) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375445) (lf 7453223273088327909388) (lf 3375445) (lf 3375445))) (node (node (lf 10537312397) (lf 11543150636) (lf 1044953874094161990) (lf 10537312397)) (node (lf 126457193447558) (lf 126450683002934) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023669) (lf 138002669322282) (lf 2023669) (lf 2023669)) (node (lf 3539325) (lf 828752501322055700) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597575) (lf 102258474123275) (lf 1071975468637208598) (lf 1597575)) (node (lf 102816082649251) (lf 868436) (lf 102816082649251) (lf 102816082649251)) (node (lf 1794139) (lf 1026932872340865100) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 8559964864919107715080) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 119852807913483) (lf 8781695104366632828964) (lf 253969)) (node (lf 1466419) (lf 94565114232876) (lf 1466419) (lf 1466419)) (node (lf 57731139018789) (lf 1103490769484300296) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 972886380290555912) (lf 3457325) (lf 3457325))) (node (node (lf 84022336846697872777953286) (lf 83569997938712) (lf 118760007991358) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 1035951066443415604) (lf 1597507) (lf 1597507)) (node (lf 893035) (lf 137999715434528) (lf 893035) (lf 893035)) (node (lf 3318163) (lf 7231916387398939181068) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732825) (lf 12885426228) (lf 35736342732825) (lf 35736342732825)) (node (lf 119860459299010) (lf 864793388808405050) (lf 119860459299010) (lf 119860459299010)) (node (lf 991349) (lf 13960151157) (lf 991349) (lf 991349)) (node (lf 9060401163) (lf 114361558532116) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 9463472261) (lf 9060384822) (lf 1044928579017981984) (lf 9463472261)) (node (lf 97318390292645) (lf 136354475212896) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101305037) (lf 125351439925332) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 7453223270889304653832) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 1026940568519524363) (lf 8560172046994641551398) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 112155286749236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61029942616103) (lf 1130485979237498892) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359035) (lf 666609712812425228) (lf 3359035) (lf 3359035))) (node (node (lf 101715094462613) (lf 119857237147676) (lf 130855843856494) (lf 101715094462613)) (node (lf 1613893) (lf 1116994970222805046) (lf 1613893) (lf 1613893)) (node (lf 909419) (lf 1130494776941264932) (lf 909419) (lf 909419)) (node (lf 3359083) (lf 7305793435686459179020) (lf 3359083) (lf 3359083))) (node (node (lf 2886000675) (lf 704566) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 1130531062973005892) (lf 7986667575) (lf 7986667575)) (node (lf 1035911486239457304) (lf 1044949472692207636) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1237127) (lf 981886979388424203) (lf 891820483057057824) (lf 1237127)) (node (lf 3288719403) (lf 94563637575724) (lf 3288719403) (lf 3288719403)) (node (lf 15034212510) (lf 1008926170412744794) (lf 15034212510) (lf 15034212510)) (node (lf 3162391) (lf 7453250292487068925960) (lf 3162391) (lf 3162391))) (node (node (lf 5570224147) (lf 94568200896536) (lf 8191210146121038413866) (lf 5570224147)) (node (lf 12819325099) (lf 5637734452) (lf 12819325099) (lf 12819325099)) (node (lf 135805726941351) (lf 1130494775867523092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211591) (lf 7231799293808627335180) (lf 3211591) (lf 3211591))) (node (node (lf 12550643859) (lf 85767678771228) (lf 1071975471321563198) (lf 12550643859)) (node (lf 125358017388676) (lf 112155823800374) (lf 125358017388676) (lf 125358017388676)) (node (lf 7315726385) (lf 134702523793446) (lf 7315726385) (lf 7315726385)) (node (lf 3252619) (lf 999917873928060940) (lf 3252619) (lf 3252619))) (node (node (lf 10773348923200854310916) (lf 12885491776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 1116998268758081600) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360920) (lf 134705745428584) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 981870486713761803) (lf 972868789043773462) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 286731) (lf 15435874315) (lf 8560172038198548529174) (lf 286731)) (node (lf 126455045701766) (lf 13690912844) (lf 126455045701766) (lf 126455045701766)) (node (lf 1531287650685190164) (lf 112157300260940) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 7449862207) (lf 7231790284410349322248) (lf 7449862207) (lf 7449862207))) (node (node (lf 81000833945388945089052676) (lf 112159246417996) (lf 936845490522554404) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 8412634126500250615852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6913040483) (lf 137997836353544) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 7453340364479616499720) (lf 3162407) (lf 3162407))) (node (node (lf 702645114753925252) (lf 1116976278525083672) (lf 8191237171017337569328) (lf 702645114753925252)) (node (lf 35738356162593) (lf 136347495596084) (lf 35738356162593) (lf 35738356162593)) (node (lf 16644907238) (lf 1130500273559961622) (lf 16644907238) (lf 16644907238)) (node (lf 3490133) (lf 7231871351402665394188) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 11543314476) (lf 127557846040680) (lf 2214846487)) (node (lf 57729259970569) (lf 1026940568519524406) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 1130507971886301232) (lf 2007219) (lf 2007219)) (node (lf 3441023) (lf 8560027921910960783380) (lf 3441023) (lf 3441023)))) (node (node (node (lf 873787397950718084) (lf 9060384820) (lf 855774093314916384) (lf 873787397950718084)) (node (lf 102266125508770) (lf 15301640278) (lf 102266125508770) (lf 102266125508770)) (node (lf 190221820584010) (lf 119852807929940) (lf 190221820584010) (lf 190221820584010)) (node (lf 3293443) (lf 792708304429383688) (lf 3293443) (lf 3293443))) (node (node (lf 385055) (lf 7114227723) (lf 855785095410728998) (lf 385055)) (node (lf 3691405347) (lf 981879283881033772) (lf 3691405347) (lf 3691405347)) (node (lf 107598678076773038304034852) (lf 134704134160392) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244337) (lf 972888579313844232) (lf 3244337) (lf 3244337))) (node (node (lf 711652314142883974) (lf 83569997955096) (lf 891820490707484740) (lf 711652314142883974)) (node (lf 5033746499) (lf 125351439925300) (lf 5033746499) (lf 5033746499)) (node (lf 893029) (lf 138001460477984) (lf 893029) (lf 893029)) (node (lf 3490145) (lf 8191147079233580695564) (lf 3490145) (lf 3490145))) (node (node (lf 53330676293657) (lf 704564) (lf 53330676293657) (lf 53330676293657)) (node (lf 1679437) (lf 9150449853951027707962) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 1130512370872401982) (lf 2040053) (lf 2040053)) (node (lf 10201653272) (lf 936856484565254164) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 10000375941) (lf 119855827861558) (lf 114361020842016) (lf 10000375941)) (node (lf 130303739125925) (lf 15435907174) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332690034775) (lf 1008926169741606998) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 6494001586253917896712) (lf 3293453) (lf 3293453))) (node (node (lf 3288604689) (lf 1026943867054456843) (lf 118761215803430) (lf 3288604689)) (node (lf 12886417560) (lf 125351036895284) (lf 12886417560) (lf 12886417560)) (node (lf 65427854647335) (lf 1130494775330652172) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506491) (lf 6493920523659648335884) (lf 3506491) (lf 3506491))) (node (node (lf 101715094446217) (lf 10469851164) (lf 1044957171689521246) (lf 101715094446217)) (node (lf 46734412161093) (lf 105558888153142) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960551) (lf 1103489671851704356) (lf 7449960551) (lf 7449960551)) (node (lf 3506539) (lf 8560172032700990390284) (lf 3506539) (lf 3506539))) (node (node (lf 15235063971) (lf 15435874358) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 1035933474257272896) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264583272) (lf 138002669551686) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 774704900767711243) (lf 101165136347158) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 40133852209157) (lf 918839882200645643) (lf 1044942872669356064) (lf 40133852209157)) (node (lf 3154468903) (lf 1026915279751790636) (lf 3154468903) (lf 3154468903)) (node (lf 193520556818464) (lf 1035947768177016922) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293463) (lf 7010555456314998652936) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 10201137176) (lf 8560181056392919564330) (lf 14161191059)) (node (lf 35738356244535) (lf 125351037042740) (lf 35738356244535) (lf 35738356244535)) (node (lf 8781695141208057757862) (lf 134702523645972) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 8781325796003048243212) (lf 3342663) (lf 3342663))) (node (node (lf 102265185861778) (lf 85769020948508) (lf 8560199085085080240196) (lf 102265185861778)) (node (lf 56629748359235) (lf 1035940071326974006) (lf 56629748359235) (lf 56629748359235)) (node (lf 202317522337840) (lf 1130511269750145062) (lf 202317522337840) (lf 202317522337840)) (node (lf 3449251) (lf 7231799298206673846292) (lf 3449251) (lf 3449251))) (node (node (lf 94569074278532) (lf 119859653066816) (lf 94569074278532) (lf 94569074278532)) (node (lf 15034097868) (lf 136347495596104) (lf 15034097868) (lf 15034097868)) (node (lf 9445854496202495295672) (lf 1103512766159634536) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 11543085067) (lf 936845489583030294) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548899) (lf 94561624227851) (lf 8560181045397803286550) (lf 548899)) (node (lf 58827026571307) (lf 126457528238156) (lf 58827026571307) (lf 58827026571307)) (node (lf 12618104422856248672278) (lf 112157300277324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 210014103650366) (lf 8191020976244990836744) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 112710479126669) (lf 981896874993221643) (lf 936856485638996004) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 981879282807242796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15504023779) (lf 1130496974085505032) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 8560145008904202862600) (lf 3309863) (lf 3309863))) (node (node (lf 85772108734596) (lf 83569997692952) (lf 936859784979234864) (lf 85772108734596)) (node (lf 141300197744825) (lf 126450683002932) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076801099) (lf 1103490770423824406) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424599) (lf 8560036924712169029644) (lf 3424599) (lf 3424599))) (node (node (lf 6375596055) (lf 119858310889516) (lf 1044957173837004894) (lf 6375596055)) (node (lf 58829174317131) (lf 123152416636982) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023603) (lf 134704134488112) (lf 2023603) (lf 2023603)) (node (lf 83571943604235) (lf 936839991890591764) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 2483101701) (lf 125351036878859) (lf 1044925280483049504) (lf 2483101701)) (node (lf 26941055131661) (lf 123159932829786) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610245066955) (lf 136347495612500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 891787497707929608) (lf 3514795) (lf 3514795))) (node (node (lf 1302673) (lf 123151745466379) (lf 114361558679590) (lf 1302673)) (node (lf 102266595197074) (lf 9150593961442522431532) (lf 102266595197074) (lf 102266595197074)) (node (lf 128108474179749) (lf 1103503963624030216) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391797) (lf 1044949471886901256) (lf 3391797) (lf 3391797))) (node (node (lf 86871553228934) (lf 8486511163792654336024) (lf 909835988728627270) (lf 86871553228934)) (node (lf 13624713411) (lf 102259413696566) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 138001997414432) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 891813890684928012) (lf 3391845) (lf 3391845))) (node (node (lf 87046201075363972919820304) (lf 15435874356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12249124496039062568972) (lf 102261695627322) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147495) (lf 1044939575007182910) (lf 8121147495) (lf 8121147495)) (node (lf 837753097467133963) (lf 936857584076898324) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 13221666949) (lf 126452897726518) (lf 108863999754272) (lf 13221666949)) (node (lf 130304007577741) (lf 94563637559340) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510338079) (lf 1117012562409111638) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 7305658325498614562824) (lf 3244303) (lf 3244303))) (node (node (lf 11879456905) (lf 125351439925259) (lf 1044953871946678310) (lf 11879456905)) (node (lf 1531963) (lf 864793387331960884) (lf 1531963) (lf 1531963)) (node (lf 135805726957799) (lf 1130512367516958732) (lf 135805726957799) (lf 135805726957799)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 85767544537116) (lf 8560172060188781084734) (lf 828746454143238280)) (node (lf 55531042021381) (lf 1035933474257109046) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449927727) (lf 134704134389796) (lf 7449927727) (lf 7449927727)) (node (lf 3408241) (lf 8191246158425383026700) (lf 3408241) (lf 3408241))) (node (node (lf 12013887651) (lf 12482838586) (lf 12013887651) (lf 12013887651)) (node (lf 130305886822541) (lf 8265123235300205346880) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956299993) (lf 1130534361642156102) (lf 141303956299993) (lf 141303956299993)) (node (lf 837755296490422283) (lf 118757322391574) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 9740205143287027277830) (lf 981890277923356683) (lf 1044943972181000224) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 7084387488397454164012) (lf 7449468967) (lf 7449468967)) (node (lf 123710025212113) (lf 1035951066711900256) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440925) (lf 936845488643506184) (lf 3440925) (lf 3440925))) (node (node (lf 1220629) (lf 119856968712216) (lf 114361558761520) (lf 1220629)) (node (lf 4228341815) (lf 981896874993221684) (lf 4228341815) (lf 4228341815)) (node (lf 1908841) (lf 1130512368053829652) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 909804095509102604) (lf 3162443) (lf 3162443))) (node (node (lf 119859250970770) (lf 1035913683047972892) (lf 1071971073677705284) (lf 119859250970770)) (node (lf 56630687883331) (lf 119852807913526) (lf 56630687883331) (lf 56630687883331)) (node (lf 958547) (lf 1130525563401519142) (lf 958547) (lf 958547)) (node (lf 3187075) (lf 8559964871516177481748) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 12885770304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15034097808) (lf 7114244168) (lf 15034097808) (lf 15034097808)) (node (lf 2105595) (lf 6493884492663606050824) (lf 2105595) (lf 2105595)) (node (lf 442379) (lf 891813891356016662) (lf 442379) (lf 442379))))) (node (node (node (node (lf 1335429) (lf 94563771711499) (lf 999913476552638486) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 14630469716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15034163352) (lf 981896876067078220) (lf 15034163352) (lf 15034163352)) (node (lf 141303889002688) (lf 7305586267904576503816) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 774704907479523460) (lf 112157300195339) (lf 8560199067492894195748) (lf 774704907479523460)) (node (lf 105564995961004) (lf 1116987273641623596) (lf 105564995961004) (lf 105564995961004)) (node (lf 15504007331) (lf 138001058430984) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 8191237149027105013768) (lf 3244331) (lf 3244331))) (node (node (lf 30238650343447) (lf 918817892505059352) (lf 999917876343980080) (lf 30238650343447)) (node (lf 1153027620231119024) (lf 1026940568519524404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13355938164705535475754) (lf 1130525562327777302) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3440987) (lf 7453250294686092181516) (lf 3440987) (lf 3440987))) (node (node (lf 1826975) (lf 11543593004) (lf 1826975) (lf 1826975)) (node (lf 99740291179273090748661770) (lf 136347495776310) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 1130534360165761072) (lf 1859795) (lf 1859795)) (node (lf 102263641554955) (lf 936845489448812564) (lf 102263641554955) (lf 102263641554955)))) (node (node (node (lf 4630618117) (lf 102258474139659) (lf 891803990382395424) (lf 4630618117)) (node (lf 59926672416805) (lf 136354072559706) (lf 59926672416805) (lf 59926672416805)) (node (lf 9224371956933029675210) (lf 119853881704532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 999873890375434248) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 126450683002891) (lf 1071957877524906022) (lf 1433759)) (node (lf 1387172460461588500) (lf 1116987273641803820) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003074083391570215076) (lf 1130534357481406472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 1071975467697684488) (lf 3522869) (lf 3522869))) (node (node (lf 18143619768329) (lf 105563585773596) (lf 1044943977549987910) (lf 18143619768329)) (node (lf 14161600707) (lf 981886979388424246) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 16846094368) (lf 15906480301) (lf 15906480301)) (node (lf 3539301) (lf 7453340366678639755276) (lf 3539301) (lf 3539301))) (node (node (lf 2617548835) (lf 12885426230) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323595) (lf 981890277923422272) (lf 130306155323595) (lf 130306155323595)) (node (lf 974935) (lf 134704134651972) (lf 974935) (lf 974935)) (node (lf 83568521052171) (lf 936859783100186644) (lf 83568521052171) (lf 83568521052171)))) (node (node (node (lf 188423) (lf 102259413696523) (lf 127555697704992) (lf 188423)) (node (lf 1062946280693907596) (lf 94565113954348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123710025195679) (lf 125351439925334) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 8560036922513145774088) (lf 3178773) (lf 3178773))) (node (node (lf 1204243) (lf 8043483061248158040088) (lf 7305703380186586021930) (lf 1204243)) (node (lf 172627486793770) (lf 1008911876090232884) (lf 172627486793770) (lf 172627486793770)) (node (lf 135805324288167) (lf 1130534357749841932) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506497) (lf 8191020978444014092300) (lf 3506497) (lf 3506497))) (node (node (lf 972878684850667656) (lf 1116978477548339228) (lf 118761216000062) (lf 972878684850667656)) (node (lf 112163408068740) (lf 5771952182) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040902830) (lf 1130534359360454692) (lf 16040902830) (lf 16040902830)) (node (lf 3359091) (lf 8560199054298754662412) (lf 3359091) (lf 3359091))) (node (node (lf 29140078338083) (lf 123157785346106) (lf 29140078338083) (lf 29140078338083)) (node (lf 8707854109071898083468) (lf 8412724209487914467392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303956185305) (lf 1130534361910591562) (lf 141303956185305) (lf 141303956185305)) (node (lf 85770967351324) (lf 972867689532129302) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 83572078723204) (lf 1035933476472012864) (lf 122060286967840) (lf 83572078723204)) (node (lf 12819243183) (lf 8043645201829859950636) (lf 12819243183) (lf 12819243183)) (node (lf 123709890961617) (lf 137997837049864) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178785) (lf 891813890416492552) (lf 3178785) (lf 3178785))) (node (node (lf 46732801155093) (lf 10201415704) (lf 1071957878195994672) (lf 46732801155093)) (node (lf 106115691405471) (lf 112157300195380) (lf 106115691405471) (lf 106115691405471)) (node (lf 8121032805) (lf 1130525562193559572) (lf 8121032805) (lf 8121032805)) (node (lf 3342667) (lf 1071933684510359564) (lf 3342667) (lf 3342667))) (node (node (lf 156132798865428) (lf 8265123215508996046876) (lf 8560199086184591867974) (lf 156132798865428)) (node (lf 98531217821735768159698950) (lf 136347495596086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 1130500274902138922) (lf 811091) (lf 811091)) (node (lf 3416479) (lf 114359141662740) (lf 3416479) (lf 3416479))) (node (node (lf 56628540203047) (lf 704584) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933395) (lf 1117012562409111624) (lf 5704933395) (lf 5704933395)) (node (lf 2105581) (lf 7453115184498247565320) (lf 2105581) (lf 2105581)) (node (lf 13690830855) (lf 1044936278686892054) (lf 13690830855) (lf 13690830855)))))) (node (node (node (node (node (lf 548869) (lf 15033491552) (lf 936856484699471894) (lf 548869)) (node (lf 127005338427555) (lf 868424) (lf 127005338427555) (lf 127005338427555)) (node (lf 1531287650685304900) (lf 981896874993287244) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1153058959936815324) (lf 666607513789169672) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1155085) (lf 123151745351691) (lf 972870989006585892) (lf 1155085)) (node (lf 12819226791) (lf 94565114118188) (lf 12819226791) (lf 12819226791)) (node (lf 1153045214564909264) (lf 1103464381204840456) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195173) (lf 1071957875511640072) (lf 3195173) (lf 3195173))) (node (node (lf 86321931657363) (lf 1026904284635496472) (lf 8560145030894435418160) (lf 86321931657363)) (node (lf 105565935485086) (lf 125351037141044) (lf 105565935485086) (lf 105565935485086)) (node (lf 136355080093924) (lf 1130493676490096662) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391829) (lf 936838891842076684) (lf 3391829) (lf 3391829))) (node (node (lf 121506572181645) (lf 11543167020) (lf 8781695123058330501190) (lf 121506572181645)) (node (lf 57729259987013) (lf 7114244150) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056437) (lf 1130525563669954602) (lf 2056437) (lf 2056437)) (node (lf 3359103) (lf 936838892378947604) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 105557411659787) (lf 747687700647411744) (lf 1335443)) (node (lf 837765199746654370) (lf 16643981396) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 52232909905995) (lf 9150611993433217990732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 738665108095631368) (lf 3252619) (lf 3252619))) (node (node (lf 385041) (lf 125353386082388) (lf 828755801064947750) (lf 385041)) (node (lf 3691421747) (lf 8265123224305089069100) (lf 3691421747) (lf 3691421747)) (node (lf 107598678076773038304280644) (lf 1130512367248523272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522861) (lf 8191246156226359771144) (lf 3522861) (lf 3522861))) (node (node (lf 84023517438318590189256710) (lf 1116976278525345816) (lf 999903583229689918) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 123152416636980) (lf 4765294659) (lf 4765294659)) (node (lf 7315742821) (lf 137999849668640) (lf 7315742821) (lf 7315742821)) (node (lf 3375457) (lf 7453277316283856453644) (lf 3375457) (lf 3375457))) (node (node (lf 53328528777241) (lf 589876) (lf 53328528777241) (lf 53328528777241)) (node (lf 13691871426) (lf 8043645209526441345082) (lf 13691871426) (lf 13691871426)) (node (lf 958565) (lf 16846028984) (lf 958565) (lf 958565)) (node (lf 136348502523915) (lf 999900282278887444) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 10000343173) (lf 5637586955) (lf 101166881308704) (lf 10000343173)) (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101304989) (lf 1117018059967332436) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 972867688592605192) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 119853881704459) (lf 936857585284857894) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 5637586996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 57731273252903) (lf 137998104789004) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 6051198665889813790732) (lf 3391803) (lf 3391803))) (node (node (lf 119307280507029) (lf 123155772080156) (lf 122060287705182) (lf 119307280507029)) (node (lf 42336097181763) (lf 105557948629046) (lf 42336097181763) (lf 42336097181763)) (node (lf 7449960527) (lf 1130496975964553252) (lf 7449960527) (lf 7449960527)) (node (lf 3391851) (lf 7453367388276404027404) (lf 3391851) (lf 3391851))) (node (node (lf 11208532131) (lf 14630469686) (lf 11208532131) (lf 11208532131)) (node (lf 130305886871693) (lf 918839884214009920) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 1130534361507938372) (lf 16712130791) (lf 16712130791)) (node (lf 83571944275992) (lf 999917874464931860) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 1368199) (lf 1026922976333217803) (lf 114362363183136) (lf 1368199)) (node (lf 3288719399) (lf 94563771793452) (lf 3288719399) (lf 3288719399)) (node (lf 14967062686) (lf 9150593986731289870426) (lf 14967062686) (lf 14967062686)) (node (lf 3211543) (lf 936842190108573704) (lf 3211543) (lf 3211543))) (node (node (lf 10134659219) (lf 10200973336) (lf 972885283060613162) (lf 10134659219)) (node (lf 12550824107) (lf 5771952180) (lf 12550824107) (lf 12550824107)) (node (lf 131407143297191) (lf 1130496974890811412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 7453160222693544607756) (lf 3227975) (lf 3227975))) (node (node (lf 14698127507) (lf 981870486713974812) (lf 936857587298123844) (lf 14698127507)) (node (lf 1630279) (lf 981896874993221686) (lf 1630279) (lf 1630279)) (node (lf 202317522370664) (lf 138001058676774) (lf 202317522370664) (lf 202317522370664)) (node (lf 3375481) (lf 1044953870201847820) (lf 3375481) (lf 3375481))) (node (node (lf 10773348927598900822020) (lf 112163071557696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731143) (lf 1117004865827602504) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812360888) (lf 1103509466953613406) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 1008892084880637963) (lf 936842191048097814) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 548875) (lf 868363) (lf 936857584211116054) (lf 548875)) (node (lf 126455515504774) (lf 119860458373196) (lf 126455515504774) (lf 126455515504774)) (node (lf 52232641470487) (lf 1117004865827668044) (lf 52232641470487) (lf 52232641470487)) (node (lf 210014640652382) (lf 7305577260705321746440) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 81000834017446539126980612) (lf 112155823800331) (lf 8560081973902582349860) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 918828889097732140) (lf 1450033) (lf 1450033)) (node (lf 7181475939) (lf 1130493675550572552) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 936853185225015304) (lf 3211559) (lf 3211559))) (node (node (lf 85772108734610) (lf 83568655515672) (lf 8560172052492199690288) (lf 85772108734610)) (node (lf 175926223028272) (lf 119852807929908) (lf 175926223028272) (lf 175926223028272)) (node (lf 16644907236) (lf 1130507970141470742) (lf 16644907236) (lf 16644907236)) (node (lf 3539285) (lf 7453232280287582666764) (lf 3539285) (lf 3539285))) (node (node (lf 4228128799) (lf 112161729380396) (lf 130856380924014) (lf 4228128799)) (node (lf 1477237857281687620) (lf 1035947767908483126) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2056439) (lf 1103489672657010736) (lf 2056439) (lf 2056439)) (node (lf 3473791) (lf 828753600833699860) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1089541) (lf 5637570571) (lf 891802890870751264) (lf 1089541)) (node (lf 102266259726498) (lf 15435874390) (lf 102266259726498) (lf 102266259726498)) (node (lf 190221619183690) (lf 123151745466452) (lf 190221619183690) (lf 190221619183690)) (node (lf 3318163) (lf 101164196823048) (lf 3318163) (lf 3318163))) (node (node (lf 647215) (lf 119855827861590) (lf 882806693175001126) (lf 647215)) (node (lf 3691405331) (lf 9150566939844758159404) (lf 3691405331) (lf 3691405331)) (node (lf 130307766132963) (lf 138002669043720) (lf 130307766132963) (lf 130307766132963)) (node (lf 3260721) (lf 8560199052099731406856) (lf 3260721) (lf 3260721))) (node (node (lf 711652314142883974) (lf 8265123213309972791320) (lf 114362364133444) (lf 711652314142883974)) (node (lf 5570617411) (lf 126450951569460) (lf 5570617411) (lf 5570617411)) (node (lf 893005) (lf 134703328296992) (lf 893005) (lf 893005)) (node (lf 3514795) (lf 8560081960708442816524) (lf 3514795) (lf 3514795))) (node (node (lf 87045020344130017658339344) (lf 14630469684) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 42336231399437) (lf 981886979388637242) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 1130514569895690302) (lf 2007269) (lf 2007269)) (node (lf 10200743947) (lf 972885281584218132) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 11074117765) (lf 119852807667723) (lf 1044931877552914464) (lf 11074117765)) (node (lf 130303739125901) (lf 136354877866086) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510338139) (lf 1026940568519524438) (lf 6510338139) (lf 6510338139)) (node (lf 3326221) (lf 828753600028393480) (lf 3326221) (lf 3326221))) (node (node (lf 9731940489) (lf 1035951068658057312) (lf 999913477626380326) (lf 9731940489)) (node (lf 16644571321) (lf 126450682740788) (lf 16644571321) (lf 16644571321)) (node (lf 108203214782563847118798918) (lf 1130496974353940492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 828743704692031500) (lf 3522875) (lf 3522875))) (node (node (lf 119307280490633) (lf 136349911810076) (lf 7305793463174249873470) (lf 119307280490633)) (node (lf 55530505183301) (lf 981890277923356726) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960527) (lf 1130511269615927332) (lf 7449960527) (lf 7449960527)) (node (lf 3539307) (lf 7453376395475658784780) (lf 3539307) (lf 3539307))) (node (node (lf 11476983971) (lf 868406) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 105560230494272) (lf 121510062301325) (lf 121510062301325)) (node (lf 1693419988264583272) (lf 134704671539270) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 85770967089180) (lf 882787994900365334) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 9739988966106397196292) (lf 105558753935371) (lf 909835981346619424) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 1035922479140749356) (lf 4228243499) (lf 4228243499)) (node (lf 193520556818464) (lf 1117012562409242714) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326231) (lf 7231916385199915925512) (lf 3326231) (lf 3326231))) (node (node (lf 1237139) (lf 112160387203096) (lf 1044949474168602666) (lf 1237139)) (node (lf 4362592315) (lf 7114129460) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 1130507970007253012) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408201) (lf 747674506507845644) (lf 3408201) (lf 3408201))) (node (node (lf 119857371906194) (lf 7084387479601361141788) (lf 118761216049220) (lf 119857371906194)) (node (lf 47834058006599) (lf 112157300195382) (lf 47834058006599) (lf 47834058006599)) (node (lf 202317388120112) (lf 1130512369261789222) (lf 202317388120112) (lf 202317388120112)) (node (lf 3473785) (lf 936831195797438484) (lf 3473785) (lf 3473785))) (node (node (lf 125355869642914) (lf 123158187999296) (lf 125355869642914) (lf 125355869642914)) (node (lf 123159329734800) (lf 119852807929928) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056411) (lf 5460866824533992112136) (lf 2056411) (lf 2056411)) (node (lf 1105972) (lf 972874286601994262) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764092583575563) (lf 936859783234404374) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 13691076684) (lf 58827831877675) (lf 58827831877675)) (node (lf 12618104419007622332438) (lf 1117004865827684428) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018081) (lf 8559955857719852957704) (lf 17249018081) (lf 17249018081))) (node (node (lf 112710479093893) (lf 1008918473160097803) (lf 8560172045895129923620) (lf 112710479093893)) (node (lf 106114751783085) (lf 1026915279752036396) (lf 106114751783085) (lf 106114751783085)) (node (lf 15369789635) (lf 1103478674856214536) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 7453367386077380771848) (lf 3326247) (lf 3326247))) (node (node (lf 1237015) (lf 8486340027006813945880) (lf 118761215885360) (lf 1237015)) (node (lf 141300197744817) (lf 7114244148) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076604459) (lf 1130512368188047382) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490135) (lf 828755799320117260) (lf 3490135) (lf 3490135))) (node (node (lf 6375858207) (lf 123156845821996) (lf 1071978771601277022) (lf 6375858207)) (node (lf 58829979623499) (lf 1117015860944044086) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 138003206242352) (lf 2056419) (lf 2056419)) (node (lf 1105931) (lf 972868788909555732) (lf 1105931) (lf 1105931)))) (node (node (node (lf 4630585349) (lf 126452897726516) (lf 792724797103849504) (lf 4630585349)) (node (lf 24741897609229) (lf 125358956118106) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967070931) (lf 1008926169741606996) (lf 14967070931) (lf 14967070931)) (node (lf 3383707) (lf 909801896485847048) (lf 3383707) (lf 3383707))) (node (node (lf 1433745) (lf 125353386082390) (lf 118759605190694) (lf 1433745)) (node (lf 1387172460461703204) (lf 1026915280154820652) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9003074085041039229124) (lf 1130525561388253192) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 1071971069651173384) (lf 3424565) (lf 3424565))) (node (node (lf 1253401) (lf 94568469331996) (lf 114362498351174) (lf 1253401)) (node (lf 14161584323) (lf 918836583665713206) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 138002265882656) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 114361558466572) (lf 3424613) (lf 3424613))) (node (node (lf 87046201075363972919787536) (lf 868404) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1495254455082844172) (lf 1035930175990972474) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8121147479) (lf 1103509464806129726) (lf 8121147479) (lf 8121147479)) (node (lf 83571943997464) (lf 972886381095862292) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 13221798021) (lf 7113981963) (lf 13960151072) (lf 13221798021)) (node (lf 130303739076749) (lf 981879282806980652) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376087639) (lf 1026943867054456918) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 7453232278088559411208) (lf 3260687) (lf 3260687))) (node (node (lf 14026940553) (lf 85772107743256) (lf 1071975469710950438) (lf 14026940553)) (node (lf 34638576115755) (lf 918839882200645684) (lf 34638576115755) (lf 34638576115755)) (node (lf 131407277777095) (lf 1130514566540247052) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375425) (lf 7453151215494289850380) (lf 3375425) (lf 3375425))) (node (node (lf 972861642219094152) (lf 981870486713958428) (lf 936857586895470654) (lf 972861642219094152)) (node (lf 125907840311491) (lf 105560230330422) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958118) (lf 134704671260708) (lf 1958118) (lf 1958118)) (node (lf 3441009) (lf 8560181039900245147660) (lf 3441009) (lf 3441009))) (node (node (lf 15235113123) (lf 12482936890) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132676) (lf 8486484164185122619456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303956299961) (lf 138003206455370) (lf 141303956299961) (lf 141303956299961)) (node (lf 864776894657298443) (lf 1044917583901622294) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 684626317392527492) (lf 1008911878707740736) (lf 114362765885472) (lf 684626317392527492)) (node (lf 7449600047) (lf 837764095804915756) (lf 7449600047) (lf 7449600047)) (node (lf 123710025179345) (lf 1117015860944126048) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473693) (lf 972874285662470152) (lf 3473693) (lf 3473693))) (node (node (lf 46732801122323) (lf 123155503644696) (lf 118759605272624) (lf 46732801122323)) (node (lf 4228309039) (lf 1008918473160097844) (lf 4228309039) (lf 4228309039)) (node (lf 7047274597) (lf 1130514567077117972) (lf 7047274597) (lf 7047274597)) (node (lf 3195211) (lf 114358604791820) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 85769021194268) (lf 999917877686157380) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 123151745450038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974947) (lf 1103509463195516966) (lf 974947) (lf 974947)) (node (lf 3219847) (lf 101165002129428) (lf 3219847) (lf 3219847))) (node (node (lf 125355869642884) (lf 136352327729216) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839167571) (lf 136347495612488) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 828739306377019400) (lf 2056429) (lf 2056429)) (node (lf 12482723851) (lf 114361558548502) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 1597573) (lf 1008900880973791243) (lf 1044949472826425366) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 15033172052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16644776088) (lf 9150566957436944203852) (lf 16644776088) (lf 16644776088)) (node (lf 3162371) (lf 936831194992132104) (lf 3162371) (lf 3162371))) (node (node (lf 918820095555379332) (lf 9060401236) (lf 999913477492162596) (lf 918820095555379332)) (node (lf 97318457409680) (lf 981879282807259180) (lf 97318457409680) (lf 97318457409680)) (node (lf 1876069) (lf 1130507969201946632) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 8560172030501967134728) (lf 3309867) (lf 3309867))) (node (node (lf 47832447000599) (lf 8043699234030272217112) (lf 1071975470382039088) (lf 47832447000599)) (node (lf 140750441922744) (lf 1035947767908483124) (lf 140750441922744) (lf 140750441922744)) (node (lf 13355938164705535279146) (lf 1103509462121775126) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3473755) (lf 8191120057635816423436) (lf 3473755) (lf 3473755))) (node (node (lf 12819095703) (lf 136350985551916) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385855918090) (lf 864793387868880954) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 138001461477438) (lf 1859763) (lf 1859763)) (node (lf 105562176487435) (lf 855785094202769428) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 2483200005) (lf 105557411676171) (lf 114360349671456) (lf 2483200005)) (node (lf 11068532859376786292772) (lf 125359358771296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101305051) (lf 1117012562409111636) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 1044909887320227848) (lf 3260681) (lf 3260681))) (node (node (lf 95668115996806) (lf 7114244107) (lf 936856485773213734) (lf 95668115996806)) (node (lf 30239992635415) (lf 102258474139700) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003074085041038983332) (lf 666609718516678668) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359031) (lf 8560289124092278980616) (lf 3359031) (lf 3359031))) (node (node (lf 18143619751945) (lf 10469572636) (lf 14497218744) (lf 18143619751945)) (node (lf 15235342531) (lf 1026922976333217846) (lf 15235342531) (lf 15235342531)) (node (lf 130307430383788) (lf 138003608223776) (lf 130307430383788) (lf 130307430383788)) (node (lf 3359079) (lf 972881982512414732) (lf 3359079) (lf 3359079))) (node (node (lf 2885984291) (lf 589878) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082829) (lf 105560230395968) (lf 114912724082829) (lf 114912724082829)) (node (lf 974903) (lf 134704671522884) (lf 974903) (lf 974903)) (node (lf 83571944112152) (lf 8191264177221939052564) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 319495) (lf 918836583665713163) (lf 130854232637472) (lf 319495)) (node (lf 1062944631225090188) (lf 1116987273641361452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034212570) (lf 136347495776342) (lf 15034212570) (lf 15034212570)) (node (lf 3195157) (lf 6494019600652427411464) (lf 3195157) (lf 3195157))) (node (node (lf 1543675923) (lf 8486204919017992585240) (lf 891813892698193962) (lf 1543675923)) (node (lf 172627285393450) (lf 105560230330420) (lf 172627285393450) (lf 172627285393450)) (node (lf 128108608413863) (lf 1130485979774369812) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522881) (lf 8559955859918876213260) (lf 3522881) (lf 3522881))) (node (node (lf 972878684850651272) (lf 837755296490635292) (lf 999913479236993086) (lf 972878684850651272)) (node (lf 1026932878448541828) (lf 119852807815222) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040902830) (lf 1130496976098770982) (lf 16040902830) (lf 16040902830)) (node (lf 3391859) (lf 8781559983183671934988) (lf 3391859) (lf 3391859))) (node (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 1008911876761583680) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185273) (lf 16443441360) (lf 141303956185273) (lf 141303956185273)) (node (lf 85767544340491) (lf 8560027923010472411158) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 83572548509830) (lf 105560230330379) (lf 127557845188640) (lf 83572548509830)) (node (lf 16040468655) (lf 864785693569187884) (lf 16040468655) (lf 16040468655)) (node (lf 141302345441489) (lf 1103458883646619656) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211553) (lf 114361558433800) (lf 3211553) (lf 3211553))) (node (node (lf 46732801187861) (lf 136349643374616) (lf 7305766433879904206896) (lf 46732801187861)) (node (lf 864796144299262110) (lf 1117004865827602484) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7047258185) (lf 1103509461987557396) (lf 7047258185) (lf 7047258185)) (node (lf 3375437) (lf 6125057699778824273932) (lf 3375437) (lf 3375437))) (node (node (lf 156132798865420) (lf 8486484144393913319452) (lf 118761216065606) (lf 156132798865420)) (node (lf 13356253318) (lf 119852807929910) (lf 13356253318) (lf 13356253318)) (node (lf 811059) (lf 1130507971483648042) (lf 811059) (lf 811059)) (node (lf 3441021) (lf 118757188173844) (lf 3441021) (lf 3441021))) (node (node (lf 10846928735012479320070) (lf 14630469704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107619411) (lf 1117018059967332424) (lf 6107619411) (lf 6107619411)) (node (lf 2105565) (lf 936825697433911304) (lf 2105565) (lf 2105565)) (node (lf 13690830859) (lf 1071957876451164182) (lf 13690830859) (lf 13690830859)))))))
set_option maxRecDepth 524288 in
private def p30243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24964c19f248d4a660668d26801349542f8800924da357a6a2c0cf00f5002692a8d0900ba07dc964826b0be2020c1098d27019a063405886510c4219f4180923106164a640048ccd046208cc6a2804f252602746498177259704f40d752c98bde0f8c1f392c79ae247a46b752c580ba02c4941812aa58717bc20884671ae937363c486c499ab17bc8f483a919aa0efc6e652c1819a032c6464cc98466332295fc03300dd4af66b884cb1b914aee3bb8646a36b160c2f991b50eb94ae631b8612a467160c9198732a56f013c04e52b58eee1a6a940d2810d214ace02f92a2a56319443ba8644976f17c42a28bb6a55f0f8c1f38dc88c5f1a3434a86210c5e18e43758006a55b195405852ab8162194432a86210c4e18e43738007800e01ca954c7650dcd4a9e34a87250dd54a960dd822ea547071410047eb8bde1faa950c32d08220df294fc5ef08cd4a76013822ea5370a0c1174d918bde0f8c1f38d9323d2364294cc083046a031c00452978cd2049294ac06f00060492949c04923954a4604582950c8e4a3e3bb86aaa51b011c03b528b83360c22944d283016149fe93f80b0a50f1d9433452858a8a27d2941c66925031d9432a527f8cae134c09246b18c5e1ac2003c00706f1002613585ef052a48e4354800900ba01843108d0b1a2e1a648f4821d0a2e346293ec7750cc949ee02e8035019204f4357c06f01621abc31c5255a4aa49e6143927780ce08226a7cd4f191e0e246a85275861606ba6d5c5f106260c020fbc1f71b3a17c46d583009b8f09f492b41f79b8e07dc2fb85f1051e096c936c28324d949be133805f0be249d26e3d26f03ee08c42f8824b04a2362c6ce808304ca371c0c581a3033e37a46918d43246e01740669275a4720c2c180524f850e0c22920d24f0d19371e6e3817724bd371e6a1925701760a1c6bc8dc7197a49d409b805f24de07dc1288d9d019a49041258d8b04ca020c2f885ef06020c2c0d7867d0c42194405892372479371e93781f70496362c92b82871af2071405d82511b3a099404185f106020c2c6e35275a4de013c9188076a4e71dd4346527180c601da937c19b03ee49a413e85f11b560c12936d255045d49ae09b81aea4d317dc2f8825d04c20a0c0e4822ea4cf1dd437152658eee194a931c67d036149860d780b10d5e19f292fc5f10bde05c292ec30904fa0c8a92dc02101720c0a92cc0b5053507de0fb819b24af17c41845255804e33760cd830283ef07dc9228d8b017a09f46ce8233046a357466e804f03da009c1814dc79b8e04dc09f813d1a06348c073812c9b8f0334920805f035e19f434086210c4e1944346863d0162080403a806f09820dc401b8dd52382371a929c66b0ea21a4a928c12500de1994927c7750c71493633f865f8eee197a919c7890eb936ae1898daa8fd70efc1d447478c5e1a520fbc5ef132a07dc0d192331bd107de2f881f7060118ae3c582198efa1d1a0fbcdab061626742f88989248a362c10c87eb0fda07dc1898d430c563672925c27d01a20a7a924c695016218bc32c52478be217bc91d52458be2490e141822a83ef49046a141ef83de00740fb5241831617c42f7818d2476348a91fc1c503fd48f62338de8a47703bc0ba5239852a02c435486af8eea1942315c5f10bde033414a86a90d5e188431586510d0602c491b8de908c611a40da817702e148de2f783e507c237548f48ddca46b48b46ae523388ae264a918c5f1016a02dc184522f80ce0a1c916c1c7041148ae3c787598ad218ce3198758a45316cc3089227a3561732912c01f005607b2911c04b237d48862dd87878c2218de3c386370ef31de42f951f581aa0a7a181c5f10bde05d2180c303017a0c020e9c50123e907460e881d30b4518d631a8770a43f02541ee521d8ed21ad63be86b4a43716a41fb8408a43317041b984128dbb1b7418852178b7e184a90ac6d70d7f1e2435f46b788d61c1c3be87288c631adc18886310db5484e3c387890d65484615c91df8be6477c35b45d18b4a1742907c11f058d1d863b08582a41b19d4384c76d0e11482e38287198f121c62904c6310d860b1a903c413240b1c14388c7890e21480e33a92018eda1ada8ffc5c523fb047c20a51fb8506089a8fcc281045147de30785670f0e1e243a951f58b9a47ce235876b0eda1caa8f8c5bf05e60b128f7c5a907ee101a8f6c01b00520d7203ec06300f947ae19d83a4a3d30cec1d545ed8c2e17b28f3c7750d51134e3a8866a870301a41c084d309b6168a8f2c1a10269478e29685a7095a47862f9873723bf1db43bf41cd839607342d151dd80d20dfa8edc6190bd947660148112a3af113c23751d5888a0f728e9c53d0c0d47462d685eca39f143c28485c70bd217d42d151cd80c6035403d51cb80c601ea8e4c27f0ab9471e23d84750c0d47161fa91c3816a118a8dec335237947060348333070146fe03180d700f501e603180d700f146f61dc83a4a37717cc187877b0efa1b628dcc4490c0d46de2f98719236b1e243bc51b3850a08aa8d8c1cf044d1cd63be8734a35f1114303445988b210c41f1860ea35b0e5c21751ab8ece46a63c48786a34f16942db85d0a34b0a2410451a38b4a16e42e851a18a620a442b7519f85560bb416c519d839e0a04108519b889a0ffc214423f852214c411f45cd8b4a17328ccc373071d) (ReplayFast.packedGroup 6 0x2e46878d21245a016c03585ef1aa647a41d58d51064a0cd42088d4f06ed34d632c8d131a8d34866878d058cb2001c0cd818b017a02e42f7820900560eac69b8daf1b06020c6824d0f8cb2001c96a819b0316021468785171afe34a413b8d1324f6351a689c0bd017248b2687c007017a02e402d8d0f1a2613049508d2109ce48b46a84d21817a02e491a4d13817a02e4108855f038e3572687c0850cb2001c0cd818b017a343c2af80850cb2016c26092a109ce36b469a8d051b01343e6dc8d431b163416137927a800f18f496a819d0336491c0c5805b1a1234146878d1d0cb2032496e8d0b010609bc05886510caa1dd43b286390dce344c68c8517000e348a689c0bd0172016c2f791e90756345c0158325066a084468984c107120de2003c0bd00b6157c2738cd10982345c690838b000d334605e866589b2157a31ed2fd00d6199431e864d81924b04695463d99a20674923818b00b617bc2f8863d04e64944989813d19c234fc97180e9198e05cc0408177254a1a54392864ca54b02f42f8923f03fe4a94694525180b64a54392869503fe004400292508ccb33440ce818b017a016c2f8863d04e64d1c3328d3f027a4a543928695247e07fc9528d86a52b016c320866d25294d1e31e827319a2062c05e805b0192030c66392e3266a3384694813b01be48fc92981248ccb18f41398cd1031602f402d86650ea2195c34981ff0406003426080b10abe4c6e1f492368ccb18f4668866526924c6a940d28104054c6e05e931a8ccb33442f789c68c7b33440cd819d0316016c2f785f125ca34b46d980c9027a01bc31c863d0eea1d943328681024a04a406e8453268d4d2e2f785f105de2cf29a4c6830cd6062c02d85ef0be204f4092812901ba11349a3c17302ee06c29a1c18b00b617bc2f8813d024a06bc06e934299a3334497ed2470336343c05e92fca68b08c414d52dd8bde0f841f28d1923d2345a668c19b017a016c2f785f105824b9469680c9027a01bc31c863b0eea1ddc32886650c8e4b74055826704da36346bf92e9266a08bc1188cd1004e022c9a1c17702e54b760cd8d2d027a03240ce8db30316016c2f792dd19de037c09384111b5a47a46d7808507c202c296ec19b1a5a03240ce8db30316016c2f785f125c603a46688173010205dc05883e107ca4b746d753419b1a0b046865275831602d405e85f704be349493a829aa67f17c413e928aa4cb005c05892650c451a7e392869ea67b039c99dc065034204ba99cc1c904b904b6073812c8263019409846ed8daa1bb299bc31305414cd62f8824704554cce0738110a66309fc2ad52b1a56202c2997c04f04964cb60e481eca657194c05853298192349a993c0df248e3422992c0d105354c4e09d9312a6474b440d75321a59e192298fc3ff089a10aa97dc06725f54c4605e93108437020c10d52f98b4a4be298ec30301d20622981c5f90bde17c400d8053009e4c0a32cc5f112b5193632c864d01620f841f292dd1a6d4c6e30693198ab6350a98bc78b0d8f1df4363531580b603240c681af024a4a1c3405313827e3412988c0b505414c3e034833306fd4c360298110a6171a7c392864ca56f09ec15041d38b66113c0e9497781a2094495b495b839e0a0411748e191c2242c58580fb12b5238647080f901fa25da470c92501fe238297ed24725f94c2613d82088b9f173c983c5f30ed21df43bd530580360114981c18902e54c062f182d0a51b02d405c928ca5ff01940738130a5fb067468e860d0ab6348a31ac6350e194bee13d922ca5f316cc2e752f78f161c6e3be871a8ed71db43b552f58cb202c2979d2471a1d4b562f889e125aa0bd44e747178e2e1cbc3c852d58be227842f78a3b146216f422b86130f161df436392d48e0f1df438352f18b560aa415c51e7875636ba34cc69923ce0a52977c5f114ee0bbc53f52ed8b7a114c30952eb85520ada974c5f1045a08ac01392e7817a0c0a923c199248d4b8e2f785f125c54b962f785f1006200cc6688cef25c703a40c28172a5af0aac17a82daa5ab0b6c15489b68d8b169415482db0d8a1e243b385cea58f0f941f092c6a59303a466e4cd599aa49be145855a825b01940cf812ca4db34dc0c68d18a463062c694818d248e342a66ad2d703ed332610e80b124ca1a6a346c7750d31002634680088f5f4b546648cce8d1b018c918807e8c4f033c03b4621809201f2004d26f03ee002496486210c4e0f8c1f392cc8c4f07dc00492c924de18840668627192a020c96946278be249b2310c5f124da033402f87af0c4e0f8c1f392df0d1a188431c8cd51a3204f42a788fc99ab17bc8f48cd51a2e00c4970c13d00dd4b7e2f78d8323d236023d7c0830f5e04f46854627819a017c13580b10ca2195431086270c721a449698d0b027a01bc47e80050a9a0802969c05f04d602c432a86270d224b7a937c00903ee49542f785970b1e4b4c960926f1a6e47a42798d35099629362a28a4ca4df017c135808507c602c432a86270d224b8469482830be208ac118926ea5c3017c13592df8a924a8a96ec5ef075233541d6803101194b6e3b28690a5b304ec09252d78a8a267296ac23b046a351a969c06325a601dc06b8d3aa5a7006c66e52d18d024b3e3b2863c8d1b017c13586510d1a02c42a992a2a59b17bc65591e9194d4afe02f92be8013)) (q (ReplayFast.packedGroup 6 0xa40ba466b9a0a4cc45a780070bde4c5423382790bde17c4003817501d2037492392d500b6065c6a18d2925be35c468c8cf7038a0b0409d81250cd61d443498543040934a62f785f1000e05d407480dd248e4b5402d808507c6145c6af8ce71a1604ec16081250cd61d4432b80b1019234a26a1c1970bde17c4003817501d20374923805b1b1637a499a8083263619ac3a886571a8602c2682c0070bde119c00385ef1a0a4d1e1d58029060534169988367169e4b540038ccd262a09e46a880831a0a35e62f785f1000e05d406e9247032e348c6a98d7905824b146a1c0c91a854c562fc85ef0be24c529a1c08325894cd602d8d231a064b646bc53298326348c68c93278a2e342a96cc2c125b14c662088d3ea62b497c0ba802101d202fc0688188a627499c31c529d800e17bc2f88d7f253a05d20cbc193032e491c68e464d8dc6193297ec5ef0bea36bc1908d43061a27b26c8cd911b394b9603384df07054b861d683f09b3336642088d0c9a4b0cb46925281a50202c296ec26d247d371e0038dc69b67119c6d952c781b24aaa957c6e50def1ddc37b52ab84f202fa952c0d1017d4a5e02d80b10ca21dd431c8073000a1d7a941c0b12506049a93ac5ef07554926033827b017d357602d8d5ca46f0a242ad5235800e4a7a6eac2c124a1374613482731ac5370616092c49b7317148da4d859b0a0eaa6d7c1f71b71083e033820e9b5b00c4047469da59e1a72687c0cb07ca131c6874d6d8be208bc01185f70be208ac11780bf039235b26c2c025017d35be1198cd49adb034c1304d5d89821d7a6acc2850ab5354e6f484111a4534163068d049aa3361c3068d8a8cb7196c0584d478a8a07da69fc13b024d34ee02d813d024d34de05a80bd053d349628b83a09a2709bc6a34d0f8716016c9554ce18a2e479a66cc13d262933369578dd507be3772663c65101612e9e69a82691afd2d3e5a7827504ee35a25a7cd7904e636e23afd24904011ba63be875f0b051b9e17789ba8dc70bcc9a5464d8bde17c45a782f5174d191e199835c8c7b0544085421180b608421bdc0bd0ab50bc696786ac80eb016c03a4211806a01ba105c13d0192099c9284007831602f42f785f10336067431e80070422082c9948d691aea349c6a786e71abe4ba41178231004e00ac0b983ab02ee35c404282f1061a4d2c6b19349266a1d44666864b01150bc609e8d4f265206bc98a8683264e1d44672864b25c6022c666420b817a196417882151a1e082a10ac083010202146678d830fd63612105c6590422001c0cd818b00b6082c6bf8d29019204f41bd80b10caa08543b28003252d0dee32c80bd04ee156c6c54215800e1964694813d0192066c6bf82f10422062c05a80bd00b617bc2f886510caa1dd43b286450cfa19a4092934301ba0c2c18681731afa05dc14d8d130462022a105c0070336491c0c5805b0bde17c41bd820b262604f46968cc719c209bc01880e9016205cc32881770eea19140458231046e191c692420b86f60844003819b0316016c105800325ca0494137928884170dec1788211000e066c0c580bd0172016c2f785f1042a05cc013802901ba0eac092866b0ea2195c37480b104de09c41058daf1b72130427392a11b590dee06186e2842b01ac10a864d0336085469a817705e20844003818b00b602c432886551a261dd43b2837b0cfa19a411a812919b234aa69ac26f04ca363210ac17705e2066c0c580bd00b608543718d13016209bc138855b1b71344e10880070316016c32886550eea1d9433e8669024a04a406f8cc719b3114c0d84cc7998e4b8c67046e3a5aa02f40648d3b198e1fac69a8d36842b05dc32c92d50316016c04380c306f608c410a8237016219443ba867d24ea191e0e3930303d90dee06182f10422001c0cd818b0172016c04586490c8e1d943bb86690ca604a4058841104de09c46d68db909ce0e0a178c6590422001c0ce819b031602d405e805b0bde17c46d98d3f1b0e032409e808304de0bc405886510caa1dd43b286450cfa19a49a1812506160c3406e800301be36640b98cfd053605dc971823101163362178c19d017a17bc6a58dd923d237441f3855b1bd10846003863d033a066c0c580bd0172016c2f782f11aea36cc69f8659019204f46c3808304de344c6ac8035037e49ec03786390eea1b8c30f8d4b1bb247a41d58dd100560c9419a8211002e3704260812107120dea6a5c0bd07be0f8c6e88de909ce157a682c5171bb10bc6003863d0336062c05e805b0bde17c468293291ad2349c09e8d211a9e1b9c6af92e9045e08c4013802b02e60eac0bb8d71010a0bc43bb86470116333499a8d63061a09a491c42f18ca619fc05882f1035d1b9e31e8d21033635a499492d5031602f402d808304de02c432a87650dce352c6b885170ab635e26a7c031006633349718ce49a9718f4690800700b617bc8f483ab1ade0c9419a841106ee0e246b64d218bde4b1a682c0bd1a0a343e1f4855b246d3416003819b00b6343c37187750c72348401a8d051a9634b2682cd21006a343c37187750c721964003805b1a0a34a46a5c0c925c1351e13b8d8a9a0b348468786e70eca195496a818b017a016c041826f016203246828d358a2e4c62690cd0f0dce1d9432a819b0316016c6898d351a963494041826f019202c2687c007017a) (ReplayFast.packedGroup 6 0x339c03dc06305ae02d403d42d799ce018c2fc85ef0be2497c0ba80e905ad02c604080c7047600ec0454077800e33840038ccd0dc60e6432c8ba70bea0c840588d0300ee04dc0a986270a2602f40ce864d1a7a064c6cb80cd061a1462326c3e11a95146602e80850bde17c4104817302ee4982104c067004e0822289c6e30bea0c8432c8ba70162339c03385f924be0b5e6a2818881630214923800719324b046448c8d00ba064c18682d7190a037c09c8513033a32dc1f080b10ca219543ba87650cfa19a40db8127089a1932289c007248e322402e80850bde497c0bb81af0d061d4432b80b107c2119c65b42d7800e325464c8c7d0bde17dc2f892e301d2320412e8303046a4bbc53e819d14ea144c28c82d7196d0e66003839919c3327c6818ceb00ed0e660038399199b32ac681807702a6375a1ccd2470bea1b8c190864d1ba24b546708085073233f46818077026e054c313819319ca02d40608ccd0161339637185f5064233f467391ca999b491c67085ef0be2497c0ba817701ba064c32886550eea1d9433e8669024a0b046b18d2725323332313d2471a3501de67380630bf201dc31380b519c9340e074814d251a0c0a67ec64d25aa0e640428dd1248e338400385ef0be2324c64c92c1191232341608193061a02c432886550eea1d9433e866919ee32140748173059a05dc9354cf781be04e40924cf581a20a82677c19d117932760038c9c8dc71b8c0038c9f19ce018c06a80771b3e001c64f8ceb82a636c2371c6e300c6035403d8ce7808e17e42f785f1260933960c4925e99c3017402f8d088dc74b5400385f119564cc465e8517192a09e41178027060606743714cdf80ce48b2662c1c7051249da03cc04b00f132be2df91b48abf0a142af4bb7819e01148e54b4f8cae02c24b7c023003a01ea45ec0d9017d1b8e3068cb68d2b4ac4047466392be0bcc4b742d78c160b5c94e4547800e32ba0cbc27f0541001e00385ef0be234140cb80070bde17c40ba80272536491c0cb86950a8e07da329c7510cc5151e2a392d52462145c93645478ca6151a348c5ef268d151e0cb80070be2493c0cb8547267e337a2a3c197000e17c42a382630611151e348819725aa1a542a381f68d2b49bc0cb4691832e1a541418691010602146c14691a5aa1a440cb869505060a2c45e81f700b602c432887750c72338428b92d31ae11a562f880070612065a348cdc7032d19ae13e8308832f001c2f785f1032e05d401491e7032e17bc2f8800702ea008401392d50cd635a432c8d7f0a2e46946d7466b832e4bcc335818d1a5919ae33581971b1a4bcc2f785f1000e05d40748cef0276337c95f86390eea1944133808500b602c41f08db2832f065c329c5ef000e4d1a1bfc0290755065e96a8695032e19649239329032e17bc2f8800702ea00a432986911b92019c1bf46918d2a065c32c85ef0be2001c0ba80e9005219ac66f92471a26194c02d80850d2202c41f083e324791a4696a865919ea019c348851706fe3602348c6510eea18e402d8d0300661b8a0cbc0070bde065c3358695169e17bc2f8800702ea03a466f9247247e1a545a7866b25aa2edc3488d9107c60e6497e4691a5d202142f785f1000e05d407480dd19be491c02d80b10ca219543ba87650c7219a499a8ce70d22353c6848ce50dc704ec0374691810a016c05886550eca1a4432887750c8a08c496a92390a861b8c3af8203072e00140de82c1011e341c1258cc499cf016c6868ceb25b2358a5dbcd29246a350a329c6950cd64b543298659248e337c9948d13246a2eda666c30d035d2ede2f785f1000e05d407480dd248e0d9c66692d500b62edc04280b10caa1d943348cf519ce145c6a98d3f1a05339e02d8ce72632361a67ad3271a452ede02d8d831a3233dc6ec80830276104494148bd9b2635f428b8d9c8ca734ac2f7800708ce1a545a7866b248e337c2f785f1000e05d406e80e906ce333402d88bd016219543b286691a6a1a543358b4f248e22f42f785f1000e05d406e8cdf06ce33343298cf525d208c45db48bd8b1e0d9c2cb84f3010a377468c8dd9257a104445e4bb786ce163c2cb84f300b635e491c84cb176e0bb49404cf59b264d046868d99010a4b12329ccdf06ce333402d86531aa2350c04181c5257a1d7a34ad2371a56001c2f784670cd6491c0038cdf0bde17c40ba80e90ab60a146e8805b0d2a357c6a78d0919ca35d4041813b1a421aba34ac66b24a2491c0038cdf0bde17c40ba802101d2156c14280291ba2342c67a83850d2a37a267acd171b1633d234ac1c50106016c2608d5d25460f8434a8d1d19fa1c94160813b2529342e6738d8b1a154a7621391b4a4a348dc9238d2b0cd6337c2f785f1000e05d40748dd10ab60a14329923f9ae237a668c8cf71b170b0409d92509a57001c2f7819788ce065a66fc0c9019634aa329c32d07be02146e885ef0be2001c0ba80e901ba491c02d80b10ca2194c32a87750eee1d9431c86230cd21a446708cdf1a6b342467292c31a7d337e2f785f1000e05d407480dd248e016c0e280170066337c160923e99c317bc2f8800702ea03a49238ce71a1633846af4ba79a6a2e9c6be4ce182764afa335d2d5000e17bc2f893310cd636bc0ba802919c219ac94e82791afd19ae003866b04f64c52335c0070bde17c43358d058756))) (q (q (ReplayFast.packedGroup 6 0x16ac3b1435b86b6007c1b253298ec618cc2b7532781a60282991c5e50b2212e298dc2a70d7a0ada98cc70d0efd4c563838735094e15f4203443188ae10c2985c3f70e0e101a28fc5250a3d4c2617782dca54714bc95142c7854e0bcc16353058ec61d1429046a18e7e1a8228fc5450a3d4bf639f86fea5e71c1c22992ef8e5211aa975c499005910b6227842ca5c71c343b885d0a5bf021494a83f90e3a4b763848408a5b316cc2e852d385060c12968c7690ba14b3629783b2a587126424b802c84830a4412052bf81fe060295ec7450ec50b7e3bc82a91b9a0b7a958c2a905bd4a9e0e48228a547021404083b2a5434c1c2e8417f810206a40bf529d8e3a4a663b585d0a52b0fe4217529185060b94945528f8e0219da375c05f0dd64aa43a3928da55a00341005281810a0f8c37a527b803607b26c3c1af1b0e022a936c051013d49ae02981f2a4c70cb41c5926186f24c4c039525f80720174062924f0eda494693e8644a49f05e404542f984d20c3417c52418b5e07ca91fc03701960e34039523d818e0ebc01e8694a46b111c0c45231806e0e241bc931300e1442e1c4910a890f14f41ed4481890e17fc240522d8116361c0d851e781aa012c8e551e5861a063c34d51db83260b0409251d9816a0a7a271c0d9053d138601a807281db109423040eb805203ac076838509c2138c2d151a5867e0cf42d1519da48208026f4c27d0626375a69dc2551a75377618c86069bb306f4108924103fd375e06c82a09ba301940cf80be9b9300c40374dc7a64202326d9d215061d36c606a8d449b5f49f49314d45808e35126d6c27f053d367e06c83f09b3b09c49564d9984fa0a8217ec2fd017d22f613e81a311791b560d186d49b2f039c09a4d93833e019436a4d91825e363601491dc9b1706c40468d87a57619fa6c0c6610c9135fe96881b09a3b08dc68e4d7d85520b626bcc02b03e535d615b86b50db20c3a314c12709a618a26b8c2570c0d35a62f18d63898214326afc3150c0d35766e6877886bf00ac1af4d53882204aa6a8c6f524c5353e145855c9a9711dc1fa4d45829a49c2329c6530c51350e01181ec839b07340fa4d3f8c5a1aca69ec04924e134ee1e880a09a6b47842554d2d836234ae234841a9a53067c0994d27a59e01ba692c0d3079a0282691c33306c1087634f821c9a431a740374d1d807606fc045930b04391a660418233037e1a6268cc5f31a2f1b7c188433986720cdc2d14d13809e095c1ea80a09a1f08c404e4d0d85160c1a685c6370c1d342602392709a0f1dfc681c72d08d533f613380c7007608ec3c24cf787621c0c3bf4ceb81ce04ba673c3f9069a101a663c5e30a191e2695383788d33099434c478581024a4234ac0810d291d7e02f875e8f07017c94046c58b721b123c0c05523b11df61338d0e8c5f0184317477b831a49ea1c0c33b07011dde0428d248eeb0f84950476d831a33da3b2c06911791d860c68d3a84170634105475b810236b23a8c06523c901ce02d807280df016c037407180b601c2255c5a7095507fe02f81fe811f0204047421d810608721bcc06106f1022e040808a873b02141ce437780c20dda1bec06106f9081602f82048403017c100420380be080a095c05d0255049e02e812682530174094412580ba04921cdc08507350e7e042839e811b020404640918102024215dc5ab05750ae62d582b8857b16ac15e440d8b521032205c5a9081510262d48408856f16ac15b421f8106087a1d0c0850741101e2d48406895b169c25644a78b4e129a254c5a709511d2e3b687608e871db43a147158eda1c52378c76d0de11b0e3b686c28e6f1db439b472f8efa1dea312c7650c491a263b286888cc31d9433046f58eea331a30fc7750c3d1b863ba86f48dbf1b8436f46cf8dc21b3a35ec6e10d791a9e37086a68cf71b8433d472d8e5e1cb2390c72f0e411c36397870c8e071cbc38146798e5e19e23a2c75b0e951c063ad87008de71d6c37947398eb61ce2316c7890c591cfe3c487448e4b1e2439f468b8e4a1a2a341c7510d05188e3bb86228d0f1ddc34345f38f0a17ca3bfc7830be51dee3bd85f28ec71e042f9475d8efe17ca2c1c7630b0518b63ae8582802f18b400b46298c52005a312c625002d188e31180168c3f187c00b469b8192016c34d4ce580be4b72067c0cf008a49c2670c067261133362d592ea8bdb16b42f64cbd8b5a476a65dc0d707e912e62d784b8841b019c10645e58b5a179221ec5ef087904d6032813480ff018c03f412f80ca04ba25bc5af096d12fe2d784be897716bc25d44bd8b5e12f22f3c5ad0bcd17ae2d685ea8bd316b42f442e98be20ba21c1c0690705144e1c98512828b001c966412d828a04b265bc33b23b932ce02491cc9957035c9494ca780ce4672651c0071979327e0038cb29933001c6554c95800e329a649c0071945323e0038c98991b001c64a4c89800e324a642c007191d32060038c8c98fb001c6444ba7800e321253ac00719011bf60038c9e8dc7001c65d46d5851602fa34cc69904391b4e29c86068da3051497f46a5826e4bfa34dd32300dd19a61e683f08cb31d6c352465781964afa099c0650265195613480cd061a0a52328d28f0d350e1603483848c9b4a1c36846278bc6108228cc7250da5144e99f80768733114c54f42d78daa1bf203bc077193a) (ReplayFast.packedGroup 6 0x13c42c884eca6cf02cc034936707ea3ed29b3c4c326cd33c601280190b5e0d8467854699fe604f482954679ff204f482c5465a26e518e1c4912ea6cf20449b38800a85312d4a1454619a4e19226c0c1791b01517e03480651fa204ec7bd5289858209cc944545d8a7a026c1ee545b8986106aa2cc1510841515e196839aa8ab02e401091b902dd514e1fc84070e0a1c6421554518ed21ad415b544f858249fa6c0c08d1b020412a26c015000a498290cc3f72431512e1b98fa29f9b063437a411d80ca018c7e64119823a04649325449804a00642598360a88f14ec303544581fa1032a1ec13d20e550de108863903fa1bd26bac2a71ae948c61939230898750dc2615033a79a0ada424cfdd1c8e04f481944c3a87a130c0329021288a0b2c42454458986019c8698065204202ec05c87f305820c1c8b054439bae4472a20c0631d7150fe15f8d74a87b130c8a39437817211927e6ce231f9a382c0328063284b04e470c4fcd80ca388c749c0631c5d388e711813d027e3daa711cf7702763f32467c20524a604aa45dce1f02723842442c0210032044243ec13d20b521ae09d813d1f01215603280631c460b0474944c38986178c404c0b908ca5092261c4c30bb62022420c5bf286d130e45d84c310822152261c8bb0172119405d943f110a0c1c893887d10d6170c1b984c290d70bcc435487d85e621f245dc0bb00d2019c2e3855b09e1221605c8465287e4fa42e388851167186418f44c38172119403388b3117611ac39391a90c1e132c26190d8910b0bac44288cf06e650f445948cfa87a233a442d43d110950fe034913aa87b16c4a1dcd030c2550e62a4860ea86f183c681cd030f2150d6179921728670c3ca18c6df0f2507d600c80230a7214f40fa542f8d6a0ae2a16c13d027e3dba395d2010e551f1640583608f871f1440587c28f9f02ec05982a08f671f3c3d954278886181a9dbd3b725e121463e287b706e61efa424c7ad100a047c3f9484580ca018c7fb8e7f027a415a420c84110a22124a138844901701a4033942a901301a40338807100a1fec40083f708d61ca439587070e2a47bc90c835110162024a15c49509dd50a600c802303e5509e1fb921908d61c443935425a282508e05983f4a8430fdca0f920523fd507e07e921a877700941dd843307490be60c782f8a83b099c3af462f8c5e0802a0dc443031150660de941784ea0802a0ac26b018e4ab221bc43702e9504e0e89276a823020c1728e6686870d0c2d1540f887247aaa06c26d0409502e02a8362a81348d40748174a80f1d8c3a2851a8fbb1d1438f44a18b4e1acc35e862d0ee612842e647bb80ca018c0ab47b38f521eec07f87b28f9f501c3e780fd0fb9501e07d80f91059501603380bea80717c430354018c36181a998c04700f912ae1a89331081615f42c084ab279a0ae2998c70b0e1e1ce435e9330a7ff0d449fec48f094d4eee2bc857b27754fee2238484a6c3149422793610afa15e428d93f98c56183a9b0c44f0a4a4d8421444058afa101425553f78e061cea9fac7630e020eda214c44f08514fce2a184910a354fc629e809b04b94fbe1798310a78f16ac9e353ed9c9e42bc1c490b08eaf1cdc3ab53eb8b8e4fa630c85e6a7cf1d7490082b6a33b46740394feb9fd642a416090f0a7cb169495053e38e0a1c4420a53e181f6486a9efc5c3092246d29eec2ab05ea4e5a78bc23b1e2d4f6e24685a723694f668d48610a7af160c9eac70d080d4f4e22483d8a7a317443b485310e5d4f3e15c86bd0ee617429e6c7390d714f2e15380f905714f2615382b8a67f4cfc2f953c7a3be33329e2c48f09514f0e9db93c187f210229dfc5c5241d4ef635d870d08114eee20493b985724ede35e870ea76b112c21553b38ec618cc2b347598eb21d8a9d8c7630e72129a9d7c7450a39498e1ef9262a75b4af428e53ab8ec618cc2b55209a4121e329cfc6bd273d4ea61969370a74f32cc19147718ee2468a9d2c44f08554e8e3a5878ca5bb4b743ae53a1a632101a2e7c5a50b9d4e7e3b985cca73b0144050539b9442282c1a789faa73314ac2a69220a72f14ac10b87791b9a0b620eac1d503ae168a9cac465016a0fca1d0c3df065a0df495783a0a72703641f9539180be06f430f538f87c60cb4265837ca71b02141f086f4a717031c0668df0a713066c172816ca70f16ec308538584f20a7a9c1c279048a0724113489987f210aa444c48f09552206444888106a22262444c353069a22229c0c5a526ff4c1c8d1537d852246ea9bdc56926f318cc3b75377a5ee10aa9bac72d0efd4dce14180be81e303c40ba53718c4618ea941c05d25051a7634e821aa6df08d49b6c1c504354dae02b84b503e5194613282950ca2086a051c4bd0a7214ec0515369833203bc09a5289831a4a2409452d383360b9496951fb85ca47ea9b3c46b0e521cac383876b081a10241c385790b994d9628e936385d6084c17453618e421e4438f87450a8a146c2bb860ea6bf0954151c0d101410a7615180b705394d76224935b813606229acc323117a12229aac3f726a94d5e3968790a6ab4bb420487090f194d4e20c9351888e120a08ac6190c0d043e08a801b021d4d3e2968778a69b0bac18f534b8b521d8a9a4c619268f0b2c2f4534186760e1299fc67b03014cd639b8748a6630aec2bf84aa86cb)) (q (ReplayFast.packedGroup 6 0x206e03480631c263edc1c48fae899b0c643d780b3099a0fba404c1a908e11ebe021806922fe0194198901a8633010c03183190f5e3ac4404806700ca433480d911728b235b23d7c319008602cc03280590046206c44294231e960e241c587af1f2e3dc47f790092046032c9b38fdd07e23f5401a83ad079a06441b88eea9f2f010c1988f4a8f5f02cc03380651f2e3f9486090d508221eba7a5c06900ce4324034806520220c640348f4b22251ebe3d783f09e97206c034943d04ce206c0658043032a508c2258dd51e95439e2e69079a43a0ae27a5c06922b2120c723c0bb0172186c1834d6d87ca01640ca84110f4a000e06582670dea4a0c31c800300dd2216034804300ca44e41988ff89037010c03480631d4a01941988e208f5f02ec05c80630046427c8c59367079a098440d88850c0e35b43d78c8e910b13d42ef861b118221c48d0937925f10cc620888048633010c03183191d0201a489c806500c63fe4208815d28ce1efa18cc04306620c643e74807a2d20e348c2447b87120e2c8bc43318896120c3e7942306260cc472083e500ce019402c9079219a406c8ae80c9027a10443d292888663508c40441e780d2018c75240438662201c442804308f6079c1c490e71c8e12241c490e708f6001c7a580bb016644341f850e7996245dc23a916e9c8f0cc440388850086391c0f3509b838a1d7a810c53503be0af49e684ac9c8f0e247a5847b1c8e12227a5d09f1b7d391e1c48007017602cc033806500b2008c303918b201243048858fc90196099c83483f122d606341d6853d07a20f7c1148f4b2042439a0f3c88503ce2026034917e83cf0cc440388850086391c23d800700d211d46e781e7230a0e348b4918b0c0d08f613692b283cf010c442806500d24044839813d019220240f39169006e01bc0328069202241cc0c6813d019202ec05c863f0d0606dc1858dd722260c34183915883cf13d4442806500d24044198804320e6063409e80c900ce432440480bb00460d149b3838f21361bbc01a81bd04221cd435a863b0c7e1a1c34181b70616375c889820b03ce4f2411e81e2a31702cc446510da3a60a7a810c03122193ab601080190225392e11d94610eb5391e034918288f7391c30d80bb1c9611ec3e791169c97510c8c54e478166019c03280590046032c72383890716392c7569177231640848ca936707e2428c83e83ad079a00d40c683711ec93ab630d80bb0172019423d90792036082c160830722b9392e869847b2199391e03491390c2e186c1674043910a010c720c0631d6132c60128019088a0d72021c0b300860fc2355c6870d55010e403888528825124658804286e3099c0de823b0d2a023c1b8864925b60802658c0631961010ea3883ad08f611d494f80bb016601a4032806300b2008c7528e211c76391c74d818d0086181c7e4853d07a23ab414f82291c020f7c73b8e4b018a390434a5471a53e006401181f52482471aa24c807110a510494f83cb213e471a94fc0b9253d392e033806304ce09947255153a73e4f22720c2350476390284fc025003216bc1b0488d87960fc2442c8070662018c442888d08ee427a886c2350d29427e7e08e829adf35bc646505b817602cc14f4fb180c6009493a88a78a263262446c88500c63ec41984881910222341a788a69f633f0473f4885900e0cc47d888849f9302cc1de83f09f630e241a280691f6211dc7e44fb180d2008400c8fb928c9221600388070662202401280191f6211dc2398479110a054489783611f9616bc3034885910a0cc27e5c02500320d8429c835c9f633ec4442815120b53f267e0913a9f6301a401080191f6244ec7dcc15102213ec67c5838b1f6211f423f8fb89f87454c6f4910c9f733ee48998fc182a222127dfc3f10a72143a7dcc007004a00641b0835d0b5e1b4a7d8c0c900ca008400c9171228240748c88151031a50a4086909f02ee35fc1084f8b8042006409b8110900f2024403486b8582455a198c33100d221ac7da4f81804a00641ae486b80d20cc47dc942308ee3eda198c0b306620e2c4358fc91f8a352c7e5486b9012201c198838919e2018c5d3886b1f023eb47e0847308f251243034f8180ca018c23b8f711efe055c7b9c13d0f5921ae6788063174e01947e38fc31ee63ec423f8f8110d6032470a83ad07960ee47df83df065a5154212839b0df250a496782111f15385605983f08663018c70a94770662130c2108e128663018ca388e12865f132c13a92ad25520df40098331065e4b1416182bf0b9a18b43b3547780c63854032815728b651c623b8e10901302cc0318469101251c4a3ac3f51c2151c62349470a8e70e1c74c5471a8e2130c40480b300c60fd42108eb0a8e32024059806328e20fd473f547182a2202403180b307ea3ac2a35c4950971133601080190892044a08cc50f0a1a125425e40e5817602cc287853b053d038e133805926564bd4a0e86230e8e133426480e301ca07fc31681190ece17343e44809901213d4a3591f325f151be37b868e83cf06f41338035019204f4105806f057e18e431d82b924e61a1c0f38201091a129aa36c2731ba951ae2618810a8b3019480d813d20f14d9e25a926a90134d9c40480b300d251aca2c83f522fd51662619458a8d70e2c9b38809098602cca2c83f5231913c61fa8fc489db) (ReplayFast.packedGroup 6 0x1e940c487a88f6702cc3d983f490234c8432b47b380da010c09f80c900661ecc69386808fc311f43f047c38032350a14dc0bb0166377414d47b388d201b4021813f019206c42c5c0b902ee0084034804300da162c0b7843f02f23cd43d9918b1e8a0e347a98f5708ee178c67847b380d2334c0318c950c0e11fc7a9458b82ee02e4010816f0166006404f83bf088a01a40318c950f66162c6e7847708791ece0598019013e111407a806500c61f840ab87b283cf05e40f346958106071431143918072079e062808c80db018c034806d1d45038e0bc8d8a80db01b4031806900ca38740218e350272038c0f38391083201a40318ea90a0220421c8c06300d23aa473e83910f92176c27d84ff0f850e4603480630a023aa2071c06300d201b471a80e31d4907d601c80c51b01038e27a804300c601a473e83910de61dbc97c806300d211dc75385e308fe02cc1f8844500ca38740c680671caa329464a885905823a2c6f48e71019a1f843038dfb00721a52036c0b307ea018c0348ea2808702cc02183f503ea018c73f806d03ea038c197462780c638e2197c06900c63a8c18cd4731d69038e197831902a2189c021c1f50632010c07180631f82381a327c44b19e1038e02181f51d25010e67981f500da0c64021806900c606440718c9d193639f473d83e5064e39fc23e88710c9e1f846fb464f8c9e02cc031805900420204062803d0cb609cc13683f11cf239841d6808d112305dc9c4487180c601a473e80651c3210441f280bb0dda0df426084cb0aba3a1a071c1f5063201a403180e31f82383a3f0c47f0f4a181a34ac0bb016601a4031805900460fc41d6853d077a08a47508e6307c209b434a8235053e39c23d2c0b30bc30f441f840e38086112c18c806d03ea1784071806500c63e5c7068e05070e104470b889f19e118f603180590c7a196c9c580c51be918f61338d6c8a0b0f9422580bb00c61bb41be84c1099614142ae8ec08bc3008400c847d088e18f419740e38086496c18c81f51906181c23f81ab0822038a0d5c06500c6387a071c06d03ea0c64641925b19e6181c23f832f0c36178446088710b6617443b7863301c606ac8ea432f80c638420d5c87102a21efc0d281850fc1038e28085a50f4a010c1f2819103ea0c6402c80e31122054429787bf0ace06ac1974c8380c6008400c8fb9190533c62fe860519e2121245bd3790acd227e0318021003216b42f184190c2e385c74f86e3113e04341a8834d088e22dc36988909adb09b472f4505816617f4302848507e214e4282488580ca018c63e8c871c360e1c70f8e2508fa11fc2f1888499e707d418c806700c6393c7e08e08899b018c0338c91191222120fac31900d2019c0fa84cd21623f047c9488599e2181a266c4cd006e07d418c804300d222146b68d7f08d236840c88cf31f463ab403280691fea03240bb8cf899e711fc23e800700d23f0467986069b4301a47bd8fc120a935fea118d6d83ea0c6403491371f823ed2105c2c1041533e609e8d7f00dd2216266838d03ea0c6467c888500d23ed47dd85e319e133e6266803703ea01b402180bb016601a40328059004651947fa8fc9032a0fc489a9055075a14f41e883e1019208a479a90df04da1a5411a829f21e52216266838d03ea0c64034806502a2221480a8f7320e9221618c81510086178c4428cf181663efa442c6050bfa112c242842089e308ec04744cd80d201b40fa912d06323eac0a88065200a3dcc8324331892a12da0fac1f5071201b403283311eda04f47bc43319f1607d6198838b0712010c0368319016601a40fa84cd28ca0fd403390af1b4210440ca83e500b21efc829841901921e946b688c1065e4be49bc856c899b010c18c806d07120e2c19881f500ce22140a88cf11f223ecc26685e3088a13c46b68f9a910b010c18c806d07120cc40fa884588221efa266d4231f5907d600380b300ca008400c8ff31a22401c7b6815107ea11a4222847f1f9e03240c8810b02ee06c434092cf0c0e08440fa8fd8866301b41c480b300ca0cc41f8900686630cc4021406d804a0064036835c81c702cc03183f11c2101b62668319004200647dc831900862214036833101c513c60318ba706e3039486640e3888a018c5d3909f00ca21147b7406d910a010c032806d0822508c7b7406d80c62e9c021888507ca133484f831900ce0194811838b09e2178ca118f6f1f2a33e40ca83711db20f4c1e283d51f7a0cb48668f9d010a099c065838b00b2000c956813700da4aa4071837d002207ec962437180c62e9c84f94230bc60eb41b88f9d01ca4324866cddd0f9d432605c802108923e1e220816e86e3030c01880671f2a016400c802304ce0dc434a8f87046212d40f844f1816613c2811c063016651d2442c069110a408c7da50c186261f3a811c4cd1f2f3f0418c46358c6a4be27a5c54905e64e1a442c319284611f40348063192a427c422d18b10351ebe35e82bc899b1ebc8c584cd00c6327484f83192846206e23f86068f5f018c021806700ca01643d783e51cfe3fdc85a838b032a10448a194292122211482b8035019201bc31c926724fa04a43b0800b002650dc1be47af80d244da266c02500320d7422483c90042044c7d24319863200940108019099a1114223835d0226206a266c7af063202cc1f783c9099a)))) (q (q (q (ReplayFast.packedGroup 6 0x37c78a90d903ce4944346429b81020214787412380da010c01981f9023a04dc09187ef0fe60324228829b00de0e2403390bf01be02e431c927d0dc21a343b08f81219e0dac1b783ad078a1184865842507350a6e06483890d36001c02c87bb05361db42f1865f10020dc4884465f800e084432f480180b21eec1c4869b0066001c06f863924fa1d847c0836b07aa0f148669115211a02149c8476d81920e2c1c4803301be01648b990a100de06f431c863b1f0249f41e2876123120dac0428622853701643dd83890d360e2c00380b30eda45cc689911904a20a6a3ddc18d0192037c32b82670c724b3c93e92730ec20dcc1b7928c8edb063406483890d36001c06f80590bc650a41b891090cae099c31c92cf0f2e4ab493e836f0ec111461c4838b0eda11447a494291ec511461c5838900ce11448689429217d11460ed80c900661144037476d81920e2c01980df00ce01643b687bb21a202b4850476d819202e478382110c7249f434684651ec1197e1b8908c88a305e4040818d019200cc06f80590c7218ec31f845124fa197c341826704e61db4081943f035d02b604080ac8fe70e2434d838b0066037c033805920ce40fc83d87f31dee02040619429206202b60de80ad04220dac9b847f38fe650a481847f380ce40fc019800700b206f47c083d5078a433483b904d010a0cb49b88656815b06f404080c3042218e493e92732722049c1b680ad04011fbe021806d023a07e4091838b071200cc09b80df00ce016401280190fde419c81f907b10b250a41ae8ef720620f0404080c3042206f49d490768fdf01b40fc804301be1fbc346945a8fdf032401984d30c7e01ba3ddc5e30835048e05c8021024610fc223816e824710642348389071604dc3dd81230f9e00cc0598067004a00648269119221242ac064818d06c250a424f908d042206f467c863b02ee05e43438f291a1e0792091c13702451a6e84f8dbc82470c2c01980070fe6200440287ef024603fc34d8d3920f60dc482647bb81960e2c1c48033000e04dc06f806f0c7249f434687bb22e637848c884799f9611e23ddc0cb026e00cc03786390712019c02c87bb28521e5c40290bf20ce0dbc1338fcc8f77032c019806f0c7249cc93e80df00ce21c484f87ba90e30e2485f9067212a099c43847bb81be032c019806f0c7249f4346800700ce3f2c3dd8479219d1eee346800723b61eec23cc4790c0d21c63b081bd06e608023ddc4851c8e457a0fcc04301ea1eec0fc804302761eb20fcc04300da03d4032806303f2055c438836f0f7d21c60fc8063008603d403281570f2a38ec0338e5b023a01b443882c11d2239040c6806700c6396c05980591bd239dc13380cd169e1a0c1fa80bb017211a40db830b060d21c63ca818d00c6019c72d80df017602cc02c876d0cce21c493f80c5019a3ac47008e770cd23a6c19380410d2a39a4123829e90e3019c0318e5b04ce09cc73b90c11d2107e60318043027238ea08ec04301ea0474031804300ca03d40aa87ac824b00e404080df031a079c06286490c8a4a1c31286f503f20492334c0b30cd121ae34581e490b3009400c83d306b91f0e8c5909f017602cc6eb83f107ea0f24a0047b387720fc2346c1950822049a2c5c02500320ee41ae43498476022a1a3d167071a460210dc38d1b7501b6036804300d2162c82a83492096086c82d8255068e02cc00c809f00d234cc0318c95219a111c1f79070868f416c12a80691a66018c64a90cd079e41c210dc06900ca3f4406f8067207a03d4a2f803300b2009400c8ef30102030c10d868d0c92022c0468231075a1f0c8178211037a18ec311834706ba4192346c0691de6030c07a945f0066349a10dc0691de6030c0328fd100ce40f407a945f006605dc10d9061032651b210dc021017205b416a80bb016601a4189938920864d140338069207a071413680c31a42086a1a4c04300d201942c58fd101be019c81e80f500da517c05c80210cae099c31c868d24fa476c830834902ee1ecc779938902da410c16a936e8f67010c036858b00d241541a4817700ca3f4406f80f528be019c81e86570c7249f48ed86410d6218ec343927304ce032c01980b30032027404f8231052a0c4436f87b320ea0e3483883cd20c91ece0338069207a517c698806300ca1ecc817824b0f5a410c0ab8d6925651ece11881bd03ca1a7629685f2869301a40328fd101be03d4a2f8067207a195c31c863b0cbe4aec065803300b20414838869d20ca0d341a4808d0d2a3bcc821932f205e4e4404287a1077e41ba34ec069004a00641ae83ad079a0234779458b8b161a743d9806d008604fc034806700ca431c80791110cae099c8bf879708a11ece34e858b00da010c034806700ca44dc863900f01be1f3c185831310d633623d4c5e306e111460c680df027e032402c86390c7e49f437a86830ec206c4234845128b51a762c5806d008604fc06480b9016601a40338065004200640bb8179218e403c7a8818d013a05b411882d50f5225dc123909921d608440de826d0d391ea601080b902da0b540328069201e019c86391110f52195c6ea863922ae1a349c4936d21d51ea6034802104ce09cc13690ff271243723d2c63900dd162e3d9818d00ca01a40c890131a2a01b4021813f00c6325407a9423238e11dc23a858b02ae) (ReplayFast.packedGroup 6 0xf0c86680a8815f192495d9287035e049c057836b024902a63cb80a30b1602b40318e3901460f141d6858b015a018c0548dfe823310e40b740a9831a02b409b804301be01b4033806300b205e40628391257606bc72c82671ce9028e05681f9008601b408c80a30496508c09b832f0c4e037c23484770c7a0c9c0208e15031a018c1d683bf0a3202a41f280e31c051466033806300b2146472681251be914660c680df00ce018c06680e31be61464701463d831a019c0318e531cde3a7413380cd08220f94941462780c6322c7e4802524ea02cc311c3f5099b11f440d424b80da07e405680a3065e046408e81370086037c033806300b2092c26683df065a188c7298e331cde3a24133818d019a513a311c0df00ce018c02c80410c4e38a47168e3104ce064c8ed82c124fe199c9c586230d2a06f4715932f1c4d189e02080df00ce018c02c818d0c4e39b472691db058209cc333927f0c461a5406281bd1cbe37d49978e428c4f06341c380df00ce018c02c80cd0c4e397472885e3061a09a433e8d2b036d189e066818d01be02cc02c826724fe16d42088d4b10a91336033806300b238dc72b8e731d1a06340668267061a19f40db84692845092e03681f9015a028c1978119026e010c06f806700c6016401184cd1c6e395c74b8e73031a0c9c02080cd04ce06bc95d86230d2a06f47328e4523f608c4125924f1bf916d60c680cd250514160f684bc899b01b41dd81f9015a028c1978119026e010c2da942307760cbc09b806308fa11dc23f8419099a06340ca8e3c899b189c303832d07be02ec03180231c2a0eb424382290cba0e1c2668e3f0c9e38f2266c06700c614142668e5c8a0b0cb41ef806300b2049431e8e030822141232ec06700c601647298e33024a37e2313c0630c0216bc65083db110116d61ef80df00ce018ca1184770fc232d46458c91192e14660ca8411019a099c94144518b5a106a1ddc0bb0172495c03b432f80c60094042832f24ea3262197c32f010a02cc03183bb077e32a43f083f4877702cc03183ef0f421f843d1834d19410cbe04280810166018c63f8a751bfa0eec7e4881b07e906be33384512655028e03680ad00c6046473a81f9023a010c32e8dff0eea16d41338627019a063409b80df0172008405191db058219b494385190d020be40d782d502ee05b2051c0631d320104193832f0bc6189c0c685b528e604dc06f80591d1e1d8418a850f0a1a125405181af0cfa018c74787a728221e6c3cc86c50f39028e0318547195a02e40598021003205dc04e809f01463e1c6b84761831a037c03180590f3e19f40db81af08d21db43b08e670d2a4caa3bac063015a01b405d877507ce156c75b477580c602b408c806d1cea07e408e80430c4e0c342da8267019a0cbc2f1818d026e037c03180591d323a3c19380410f2e19f499586951cce34b43b6c0211121197603680ad0b6a018c08c8e7504ce189c066818d026e010c06f8059010200e40bc867d036211a474c83270ec21bd4092865d069a04123b0c06301720f942328eb28cfb1a0433e92870dea11461b78126823302b40fc811d026e01b4021806308a2189c197818d0bc6039482d87cf023208c418582511bfe00e40bc865f818a361a2dac06700c63962228c063024611440e0c0b307e20fd482d847d08fe14f40e0445199720e1c65041c19f62181a091cfb1017602cc2f18dd701ca0fd4287847d0b5e5002056c1f9023a04dc03680430166006400383890246070405686691a5e16d48248d3b08a243322dac0670cd240ec06f80b30b6902b60e0812300da0e2c1c480430066001c09b8067015a410481d8eef28523e040619027075a1f0c7259036815b0704091806d07160e2400381f9023a02ec05980ad0cbe34bc83685e31bae03941fa847d1bb9197e003909f23163e041e490cc815b070409181f900da010c32f80ad0186032c77840ad9f020eb409b80df016602b432b863924fa1a343b08d4b1df51d8632b863b257600cc3b0808e815b0e2c01980df00b23bc482780ad285240aa3b0c23101be195c31c927d23b618ec95d838b006601640108023015a023411a81770ec250a483191fb20891d8681693892051197e0e0812300da0e2402181f9026e037c05990490b6b195c31c927d0d1a352c83541c1824607e405981c108a311f41fa41c1824601b41c58389008604dc0fc811d016601640e087bb07ea06340648033026e037c05d8025003211a423b847f0536070c1ae83ad01c6114434691db1e8237a47964451819202ec059928709a61a0431f81b704220c2c1508f2f28523c020e1c18d01be070c9438681036206dc0bc830b1bae3c9214dc469031a032400380bb0166006433481c3250e134c340863f036206dc1088177061602741508d8f1ae2422a0e1c68d23b63f0a0e0c18d0192048c036838b0712010c019813703f2037c033942308ee11fc20c81c103861a3433490c2838711a406480070166019c00c92870d0206c40bb809f013a0f441e690c51ad635c408c41c183f211dc234818d0086037c036806703823c3486181791b5e1a320e0c1f908ee11a40c6804301be01b40338059004a00641ae83ad07720a6c228942901c6332c7878f131dfe0f7c19684110d1a2304333866f25f21bdc31186ed0ed20e6c0e181c10eea109c2da86e888a3)) (q (ReplayFast.packedGroup 6 0x4a54905840690e3007c0f9449d893a057208ac5ad022921661b984ce90ab03fc90d485186a247ba422c0ff03520f0c90d48378d7a4f2240dc2a701fe41e48d148118a3e15143a2878f0c21201e1ac81eb097920162d285a9161920062a493868fe7076c15e47ef8a3e149495e47e18ed217323e7c5a70f7d1e5e27f87968f9303a408947c5839207ca3dfc5270f7d1f0e204858105711efe24793048f7716a407f933e8f5b16cc95047a98a5a31e23d3d30725f11e8e1fb93de8f4314b42928b2c8f3f03149164785818e1e12071c0cd01c5092e062824a8f3b0204a0a44638a4e118a278c03b09e11e6e1c5947288f711ec40347998a8a4d823cbc52727fd1e5601c924e88630ffc218477787be1dda051c19d014504660ce811883cf00e40f34775889251723b6c52711111d8629293f28eb70bcc90b46c581a634ea34dc0c30eb51a562f785f102e600a40b883ab033601da14dc19d0535197614091b0878f0f1c127865d0142007c1d3467d899611e2337c57d085d19a604192b08cbb02dc114802b074d195e90182b88c9f060407f88ac8c5f021445f919b118d0ece3f885230c5e16ac04280810ec61c041d9462f8b56148c04280830c5e14e444e92bd0a3d18be31785ab0a46235495e863d810a020c28f462f8c5e1fb429e87fe8c5f148c041808103be090c35385ab0be5189e2b7828f0645162e13d820e8a33009c00d81f2841b071c10644d1827e00cc8f2449d8266365c0af4479a89a18ba239c1c52819118e1a98888886f1494297852d184910862988a9a879f388c740433989fe0ce21e0c5490a8a30021c8c4f914090dc606a82a08693280c19cc50114950c661a9835113f10a6e079843683f3052406741f1837a09cc0ff41c3839207c20d5c5a30672048e24e802c823b16cc913860e8173135c1c240a9839e47e2051c43908c501b62a486110f1a1b0c3a182c50afe134202cc0d500fd010e15391b48033132ca0b400780ca0064003804300b2018c07a81571faa04fc3d6405980ca018c7104019800e02a400c80b307ea01947e9401981520194031800718fa0474036804300ce048c0198389071604fc0d58019075a016405194231fc6407c77485e306e2079c4088fec814706ac032806318fa18142ff844128a9016600c805910b20f3c051405981660fd41d68389035604fc064806500c631f405c806700b2028c7f183d5078a433480b8fed010a0f7c19682670cae18e437086f507360644212846320390066059802500320fbc1ae80a2838311240c4412380c6001c03280a92846387a071c179069102a6003806d008602a40918389035600cc23e847708fe11a4032806318fa02cc30387e123163f3c8058ee5019204fc0c892e101c506ae032909f1a21048e054806500c6001c63e811d00da321c266918b11090396324868903c902a600381ab00da001c0518cb1213e01940318c7d023a010c07a80bb00ce009400c802300660e2c80f8fe30bc63f4ca1680c906c250a424f8fdb037a084431d868703ca08c41b88fed046608a47f340a380ca06ac1c49006800f01b40e083190712048c83381c303f20474036831907120e2c0e0812322e6178c34d8067217e010c09d8007014601643dd83c1221245c407284730151070e0fc806d0632010c09d80a30721048e0518043063204ec03681f90722028c021831902761e54036838b071207040fc80df023a02ec033805908d211fc23b847d024603241e090c30f760a6c0e143c180860c6409d806d01462112091c06700b241ac81d906d032a0f9420881230006412218cc1c1014607e4021811d00da0c6409c841f00c6178c23c83871c650c6605181f900da0c641c8c3c108410c660e080a303f20474036806307221f242f183190f7e11dc2088e9d070e3afa1c8c0a303f2172c20f41c183f204740e0839087770fe42034391814607e408e806d00860eec1c8813b004a00641b085191016176c20f451980ce018c23c8519098e38a228cc8ab01fa20da23cc0631c7d0f0e383872908e10f0642284c28777010c09c8391814607e408e806d004a00641c885db0f8a21421c8c0a3083e07e2197c60f23561742125c03901c507062f180a3083d02be0de941c815b14b425640a99bba0b4a051c1f90086047403680ad014602a40574125804a00641ae8fcb07b103b63a38200815f04dc033806300b2009400c80ed024a396471c80af075a0d72092c0ed213e0d1409b8f81075a070409241afa6ea11c2092c03901be019c03181251c52395c06281e707be0cb46c086490c8a4a1c370868d28a60e6a092c08700c601640578e2d1c6e4e2c13383df065a04940ca8e3d08ee516a092c059015e00e404080df00c6008493f81af05824aec34a8e31011a224471540af8072020406f818d018a02bc0f340ed826e037c05c806700c6016409286691f0237f46f88df3075a02141ef832d031a092c6fa80cd04ce16d40d784110dee380c1cd847701d9092e84f81c0824b0eec84f813701be019c0318eab1cb238e46ff83df065a063442c81251cea092c093866f0dda0df426387a91d69092e03183bb08223acca2d8859213e11e2092c859031a018c75583df010a019c72c909f026e037c02c80cd04ce16d493f841105823a3ca2d8e471f96181a054c0a3004a00641ae80a3004a49d484f811d0782) (ReplayFast.packedGroup 6 0x9c9b4811102ba0eac1ec40a988be141420d835906ae3ab4224853902ee16bc2f884b501e61874588830b1eae428c08e9147062a3774054911d21a633f40c28f64823b2c447ab861d08be11240bb85f11f8e3e0418a8ddd031245845db84d081e713d4282835906ae06ac2d885c909aa136c01180f50b5614141a280f3023a3a846bf8c3f1a4230d208ec5d10ed21dbc3838633081a047429281d38a8a159a08ec42103a503ce01180f50a0a0d140798ea118ce31dc2a28c5b23ed03ce2e887690e0e03cc2058581279d03ce6178c41023a30da031d36900c6057408840238a7214141ab8359004608947c38ead01e60c54174859f056207b425c40f3a6d2106c7c880f2844b32d47a940f3889206241e680cf079e463447f850111d9008e2248f870a0a0d641ab8ead096212d40798315031202a40b080950356165417480231ea506ae25881ab0a1903ce282841b1f2203ca0d5c2251e8a008420181aa844b009c2018f008153019c05481d985660ba2079c4b50962112420d835906ae03cc0c4816102ca4da404a80cf079e1f1c0d5859509ba1edc011c02303b2089405f41ab8b5e06ac03380690176156c27947c78b923c043dbcf4511161f1c3db85250a8a22da7c9c45328413e469b481589ea73d4c7a24f8ba3ba13b27c3c61d1d590f662248539030a488c1ec4f8188be2c447ab91469ef702cc0128f7a8a0b14e47c0802b003e125c2824f81889214e4797809507563dee1fa83d681e703cc2014f798312021c9fa4d21a63e11346904f73962e242c5688f6107fe47fa7b7c4910a8614727b1ca5716422b6c58f82910a86446a7b0cb21089a2c5a7abc453089e2c3a7a9c0bb04513d4628089a696232c44594850115d51e9e2d287a696232c6c5888b27023a2ca27a4c53715f93d160b2802c85670ac4159802c89a33ae483e84d122393d062d592109e5f0eac1ed4f2d81a60fd2794c105249a06c2792cb8b16d23c563bc8719235921062a288409e1b0cd41d34f07872e2222780c5af0be20ac424c85a29dff0e5c3cc4efb88a63bde2de85450c1d3bce292853115593a862928ea095233bcc294852b15213bce55e853718553bc62bc842a8bd7140c2f54a8f8a4a2a3a777c53114e13ba62298bd09dcb50cc3084ebf8a8a0e5c75bc51b0afa46b25e2cbc519e22da2759d37b25f11fce07a87f289df47742774dff96ea0a446b68dfe916f140445b92f89d5b16bc29c8e309d5733c4179943291131de438c842c8d4722243514ea78a8a146c2bb86109cc34ef415d4d8183be39842e74beb8b723602442cbd9113e22120e9cbeb1d4e074c61e4ea9852215aa753c5ab0c6e312c62c8e9c9d4314c455e4e9d987a3a3462441ab8be200b415881aa9d331ad43894e978e3a1c548ff4e93866a0e92547c52f0a622a3a746c44f12ed39f638a871c956f14c42968ab69cef16dc6c04e7597b22ab46348b911aeb0a440ef8d749ce7013404e4da183be3682697c44f1a5d39c617992ec9cdf077c4cb4e6d955e1cdc5c94e6997260bcc5ed4e67889e1d6a732c1df133d316e22b844f18b5398e0ef89948caf0a9c07c8657030139862bd8c828dbb19e436e4e5f819a02ba72ec5ab1b41396e17991ba9cb316ac3974e5787fe2a4a72ac1df1ca70bcc6ba4e5187fe30d2726d3f30c5638b2725c3510e774ff49ea873a9c8f077c4c54e458892487a721c5a90e5d39068f093fc9c7b03f42044e3786a2101a718c5f123712c9638c873f164938b62a685bb0c1d38ae1fc8df29c530a9c37492d09c4f115c62b4405880a46d2645c0fd191531fe0d48c7e9c3f18348dd4e1b8b0a16242744b25a7e62c7c2148b249c334ee42064e158c0a17f420c84829c1f00746704e0d88a6183a704c3f72779381e293852b14b5381625f84b906b24baa701c5b31b0137fea198cf09bfb1cb46fdc45308d537e61fb8df5a77a4f226f9c5a9274137c62d48df10efd236e07e88da9a87350c8d14df18e1a507a6ead3b9283d36ee9b186108f7f1534592473783be118e15382b6876b0d4c29485a90efe1d743df87030e6e0ed411b846286870d041a147af8f5e17ca546c5271519294e295852914a5368698d85f29b2f365c29a8533151d365e55b853718492a3629585291519363e07f8c8a9b170a3c12d4c8ba776322a63fc2f318fd361e3bf91df05721c342c0840a87870f0c2064d818b564a826bfd3190819345e68b87929adb0bcc5ba4d6b87f20fdc6274d69891e149c8f084a89a870a9ca284d3b891e149ca034d3981fe4b7a699c5c709e534c62de8457257104762a28457023934be2298c4e9117001c4454d2d8b6e4a82695c279045d32c605e8cb09a4f0a0c0cd83049a431c6c9774d158052007c0884d13804e05d2688c2a70575343e07e82b8804b00941d54cf98b5a185c3034cf381ea4d72678c5bf05e61842665c7210f22183a337c66f0ae615d429087dd085d19be3bc93050e3219ba65ac1d7039212e2658c22f00560eaa460cb0311822c2a654c5b3253a10a264dc345096d32460cc80ef02dd322e2e887690d6a1c1c3e14c87a336482c90d4c83a8a24be263fc6312791316628184951155300622b8c588663140c1984b4f84321d542b349778b7650e2460c799160922ae2e384e8913f15245f148918a923122444d20105792216227919288530fe4214488187f2))) (q (q (ReplayFast.packedGroup 6 0x3ab454787790e221c642e393e9141e0b2c1ec842087632a3c50785ab0efe1c84397878b0761074e46580f303ba05a430c8ead0a0613d454785ab0e5e1d5439281d30b561d74384872f0f161d5430c8e9d0ace0f041a686271c56103416580fd12651c960e98a168c4f1cbc3aa8626884330145b2891d05630ffc22691fe844b1de439f872f0eaa08941cb87612342266a112d1a1131d03ce0b482b103ba1c9411280f308411e8e1a68df2884316ac54787a3101615143bc873f0e5e1e2c3aa887714fa2f0c21093f51be615ac2be82350a3921de6788ea914d1202e54a8bcb0a8a37fa3d1c5ab151e1dfc390872f0f16202a112c72503ba089454787a2909b151467843b19112113c1ec83971c5a302a112c7250562077408e8525035622141ab816502c214e42d58877044a167c15984b9109a076c72e42258b561de439f877f0e4214e408e822505d20c1c05d8e0503b628ec72e83b1171d22162d5872f0efe1e2c390844f07b238b42a28b7919e22f320d5c11d089214e47bd81ab096d1e8e2d5877f0e421cbc3c5880b10ee221415388a317ae1e8c5e848a385e633c4976854d18a122165c78b7f08a638b243bca9518762f2c6b69398901722241ec844f072e2f043ad8b648e4b0ac40ee887701e62a3c2d5877f0e421cbc3c5872481e7232c2e3880b092a14e408e84b9096e05841ab8f4501e6071c68684ea90ef16ac44281251de6113c1ec92f710ed2216397877f0eaa1e2c3908e9d07b231b45ec8bfb155a13ec8d047258e4a0f645ec8b911ce2314a392cc3d179e399c5bd42b185621c9427a85ab151e130e397875503a50ac60b487250a4a16ac3bf872103ba221408e88cb0a721c9428184f5125e0f642cf82b103da12f41ab82b30986114c4574885823a232c29c87250a0613d40ee8125110a167c15881ed097a0d5c15984c3089e228a497c5250b5622143bf8721125e28ee1ec8994925f16ac3bc873f0efe1c841d883d9147122162d589910ef21cfc3978755076215145e682910ad11c960b488cb0e4a0fb4547850309ea07742d5872f0f1628ec2ab8877125e112c17988848e4b05a4392487790ee16fc3ad889f0c1d21de4bb8b9a8e4b077446585031d5a177c43b872494771e2c51d8aad14fe399c5384a3b8f161d5449785bf0c22468444f492f97223a345cd48778b5621dc77983d9089e1c843c8853112ee2aea43bc77f0e420f6451d47258aae0a745e78a9b18920a442a490fc8c1303f46ea45158e4a1d4a1e7c3cf09ea1cbc3bf87790eaa1c8439f81690a8a15a428a8a8b1d7e2a9a2a7c9970a2b0a444f741dd919605a428a86191d5a0f3c0ee86090c3216ac397878b0a9e2e2c15385bf10ee15149a6861090ef0b2c7a080fd125d153e2d5877f0e42153a304c5ab0efe1c8458841dd8b56077228ac1690b5621dc1e7877f0e4229ac28a8b108a9f0fe48d6842b08ae304a28ac5ab0be61af4397878b0db21b0428a8aa711862f545c582a705e633c4231875b27de47c49cc91bb0a9e064472f45158b561dfc390872f0f160fe494a91ad08563c945e286090a292c4661b8c09235a0ffc6174a6b8b560f3c0eec77f0e42310463283f903b921de50f8b610a4a15145b485450b5605a429c85250e5e1e2c3aa811d14d62d4443b85bf0356184425c82eb01e529ae6788b1114d52da62d5872f0eaa2da2588c29116212da627a85668a2b14540214b6182d216ac6328ab317be0fe414885310e5e1dfc3aa87210856387c588c5310ad52a463aa8753043246a430786150aee4d92544c5450b7e183a529c5451a15232e0b4802291930d348f748c1a6fe2b423e3c2ad0ca6040a3dbc77f0ef21c8439f8ebe8ee303f49e04551854e3d021fec1db09750fee24a84ba87634e642a6849126c90776600842a80c74c7c61940238046018c26e81dd15fe2bc45868b2307622cc20eec0630046137440283fb03ba4dfc56541dd89ba20141fe81dd26fe2b0a0eec3f9069a07741dd83970e1a1dc4568445587f20d340ee83bb072e1c1c7b092ee87fb13749bf8ac487f7018c01184dd100a4c1c8d18ac680c7008c03143b187f20e5c0eec34d03ba101a18ac1910cbd07761d887010e1502262dc87b680c70c5403185ab0f8e2a443bf85f30ef21c0c386872d0d7a1cfc45b8bfd172631bc46488cb155e307c1a682a71be610349fa846b076215f41fd83fd020202241f08455056e077411b86250a3a154495648b78b56222e3bf872107b11f1e5478e0280c70c541e780628f6f4b8c1dd40638b561dfc39080630b561dfc3868beb16d22d846738b8a862b16ac18a876f0f6e1eb461f47b78ede16ac7018c4b1e0e303a3b7c76f0a6e14a454d476f981a14ac54443158b56310c5bb831526fd14168db889888530e5c21444dd94a63d2452e44d595e62c0c268cb0b072e2302031cc2300c6319c8d68c7689630074015835c88432ef41a68bc2880717cc35e82b70af64a821ecc3f927490f3e1e785290a562a2a1e7cc210a6e2aca18acc090a5231020d5c499092e3d12092c525084104762248539003e025c1ac8f2e81e74cb40f680a985620ba2036c5bf00d9018e63383f9188500965db8154804705a4282841b1d5a02a47c38023004a0c54031402586b20d5c2248539044a0ba41598185016600941fa812480c70d64079802100c503ce1ac83571e8a) (ReplayFast.packedGroup 6 0x297429a88c08e97149c09087378b4e1eb2210d0330ed910160ef82a70e6d04860908063004631cc6238c79157214ac0b4892f18d50486031862b02422ad459481df1cba2e5a090c0631522169c0908a5f157a123c0318169155e0fe41ec871d14e60aee15385bf0e9504865488121054a018c31585a70ec2018c2d38b3115a6123c2df816916460fe43a5871d0f1a1082090ca9100c618ac2d381690242222c6374121891e018c31585a70242077c2f987790ec61af438c87391196084c5338b93054e16fc20282ba9197169c3bc873f119504860318177024118ae29a8527157914762a28a890c561472548c063161a2a740ef8a911cba2df241dc5a51a5a315a41cc5a70a6a1f760ef84028dc31b8432247c78a6a169c39787791ad21d5439f856904662472250c5a7054e18b49eb84a10ece0adc25285cc88db16e471441218b4e2c64591883b10722cc456983f7089a4c7c24785c508da514c3ee871d06960d5409087090e961f1c90d4a918a6a149c54d4a538b8a047c3eec7dd0855018e5298063004628fa3a9d3d90ea52a3615c8e990829294e0318a53164e2e5455981df0a6a0a9c535c5a727cd296e175892c94a7018c515806302d2123c52985a70b7a0ffc22b8a5b0a8a183c3c68ac51391296e03189b094a7123c2938b1b189a2e2c2de82a70b4e46d41fb8c36925b16f41ff845726ee184a39bc5c51a7e118a353c5c5054e34fa1d8c09703810e661538d0e80c70e6430c85ad00460ec40b480630b561a9c6348c5d0e6e29aa353c02307320ec40b48063151616b430c86a70b5634bc52946a78a4638c45464063951634bc30c8a5b165a2c74031852b05960c7c58382eb0b524ae21d8c39900462adc0b486190b5a0ec435387378a4638c46cb46a78762169c30c872f0eba1e2c90087090d4e113c55382eb14d630cc3b88a9112591a9e5c8873715590ec62d385270e5e1e2c35383b0958b0a9c2e2874a956f0e6401181691eae28ec2d38619116e1cbc95c87130f160bac307854516422a447b9490788964ae2031cb13165a2b3448383ff00c52a9e9769217170d2a46165831e94d71de438c931e876b0e5c1da4a67889e0ba41758ef125710e6601188b7073124be2d4888a8d4f169c39787790f161c64210c44f0a8a3bc4307423f8b4e17cc353823f0a2e10821ccc39909bb05a426e80231a5e24bc62e8a91162524be2de931f0e421e443bf860f0b56151459644dd804634bc6348c4f163a15142de85ab1a150e660b4892f0b4e13741cc8a6b156e18dc5334a6b8732169c54f8a6b155913762d384dd089e1cbc3bc878b0e324c7c1ec842b0af2183c2a28c3289bb169c397878b09ba1d6c5bf85bd0c1e15145c844dd8b4e114c26e8c52925f169c4978aa70ef21c6498f83d917912a9e31b8aa694cf1d6c5334ab78b7a4c7c39087910eb6183c2a28a70954f2f4477b8bd8952316ac6978a53151716f42df8b8294d716f45294a598b7a16fc5334399889e0e6252ad21308c528ee2de85bf159124be2278ee8923b123c28e48cb891e151428e46a3852250d2121c1df0d46090a45bc525156d22be23188a3a79a4f12444c7570add221627f89fa90ef0d4427f83f90e7521063b1848f275d20b635a86708fbb39f420a47bfa52a1f7428d47b780d202fa3b0c1df27cd1c965b18a871b422bba313c3511c5512ae5fd8933155a03f40ef84aa89ab03f42a8446d889a3a5c98f44558b4e35a2214c0fd2771101e07e8e18879f0e5c64342b387ee4f8a011c1690045089614889e883bb39f48cd41d3827211b20d5c5a50f5903ce14889ec80c72a2438b91fe8047008c03181ab09ea140c0e986191d5a2a3c26a80f315ee2c9c58d83970f7e2c943a9856681e707747b08afd15de03cc59041dd951e26bc2a2844f03ba115457d85bb23ed077677f8ae283a706ac28184f500c6074c75685dd03ba2c9c56e8b0514b214943df85a905221d620eec29d0aae077456d8b2114ae1514148911e83bb0a742ab844f03ba297456f8b2f0522152488f41dd8aae15148cb91c5231d074e0d5850309ea018c0e98b27160a16a41e741d387da2a3c14e85571ec6074c56b8af315fa16a411241ab80c610a40d58b2715ba2c1452c85250b5213720d5c42903ba04740d5835700c6101c52a8b0b160620b456c81250a8a0a4422782b3152215aa203c42903ba06ac1a280630b52101c5908a5715b63bcc26ec54508430a449d5440787f2101c210870483bb07740318af703ba018c57981dd00c62bd42d481dd0852018c26e8ad7089e1de48d4875b1589077603181dc89a34bcc8f741dd875a13740ee8b27160a2c6c2d487b683bb0eb40ee41d389a20eb426e845503a62bba214c0630c323ab426e842915d62bdc5828b1b069a2c9c1dd870b0e0a1d1438c8ebe885307745628af515fa113c42041dd89ba0774214845509a110a677f8aee83bb2c0c574834d161e3d5c35b91ee83a70e5c2d4888880c705a403140f3869a1adc1dd406383a6232c07981dd0852186475685ab0c4e1dbc61e87790e32018a313c5ab0c4e222c29b8a8707b20d3438e87090775189e2d58a8f0efe37f4629442983a607742d585290ef246a438c873f08523afc50e442988520ec677d8a2883a7232c07981d303ba186475683b1181a307454788b688431c641ec43b18c323ab41d885ab0c32)) (q (ReplayFast.packedGroup 6 0x8cc1874a85a1b63c5c84242279a26089a541c2ef05b5246e64780771236321253dc279045529e698e860694e7085c16c4a6d85d648a2535c057096d299e05e925894cb491466a82351919298e0e4822c94bf06640994a5d833605d252ac02724f5294e92d8189123203a4964805500ee27fe19a802c92670e9424b8335097924be48e8f7f1c2604f47b8492581be049a48ec91d1c4204fc7ea491d827204ec71d491ba48635ba48cc02b004e3374485d27500ed18c631882b6900b16ac40242c78b7e0b1a465c3871d49216689291470c1a452a39bc73710b122be1778b3491470bbc5a146e78ff61b9c4de480b90164502442c0511a4921de0d0815c8ff70bcc17a89d2800f001c3fd432f8b660cba001c05f000521665d682f516b120e61778613262e0b722a6cb570a9a2d52405d1450c1a448a3eed05d1d0a3ff489490fb041642ea3e3c09b27a51eb62d582de8f2f0bbc1798b3a8e97449487b830d20b11d0602a81108e772e8c17a8b4a8e6f0bcc1778b448e671b0c3c64725888e33e2353c449090d1a8e52a8cf08c570bbc40046278a5e17ca307c2ef13450bf656082f515a90bee17d82fc8b0715148fb4511888e1222255c16108cd10ae1c48142884f084c1c98520884302dc05a83068813123c28d42e388ae0b8a202c27d060d0fae2d3853526fe1f74568406380c622dc39b43b585e60c3a171c3ff23f908fe1a987ac80c7018c11f862b0b1a0a942d38023088e17c4171853f0c0e186c0b48405076a0fac1fc8e2b06a630ac5b8848f195d0ed657f8b3114be0ed459144058c56169c6258b7d187e123c65785450b4e1cbc69d878b084e2a221f5cbdb155e2e4c7348d7485c718ac2c682a50046111c2f882e30c36181c202842102d20fac55e8c5f03be0fdc3a5835118050fae011861b0b4e123c1f58a3d085618b42c187050e42102407a81c107a24ed49fd4421986a312c0b48c3f0856115c30744058b4e2c345988b1915a6123c1fb85c50c5a1ccc3cb8af085c718ac152842105c605a4202848f157a317c6378b9d17ca115c35144058b4e101421583eb23690b8e0b482e28843169c5708b0d16622c64569848f0a8a0fdc2de8858880b31541fb86a685c730d454e8c4b16fa30fc1ff8838847f008c30b84470be233e42918595080a108446082e302d24da4190831f051e07bc288823f09560fe43e3835107761c2c31984ff0add08fe58b8ad1121608fc590451198662a6c5858b7b124a22140ef811f1fba178c7ef4421880a008c22385f119f2148c313842102d214445ec8b9105e639d2313cbcf15362c2c5bd82911ca914461fc872488432c5c1fb8724880b008c22385f119f2148c2ca82a5080a23040b486270a22232c731842106a227fa288c8cb0a21189e4d5899103be0adc44288a2880b008c22385f119f2148c152840502d21cec313880b03be0a94535473b891e169c288873b153e29a43a083f7115d1cee0ef873b03be39745af480b87f2123c2d38e2b0eba0d445418ac514c5189e1fc848f0b4e189c5738db91585144624785a7161e2b2c57483f70b8a48cc3cb4405891e008c22385f119f2148c15285a702d2202c43b84050a2229ec5498a65115f2b142a2878d19e110162d3848f101621dc45784ff080922be0ef848f0b4e22bc9e28b730e6616f41ff862c90ef2c0456c8ac7147615141ff8859a74633c23b0c54310b110162478be916b60ffc202474194fa21dc53c47258b4e37cc1a887248e770d44210423f88ae1d02031c23f02d218ac2d3873b18be018c637473b8c5624642158761186a1cec5fb47618c56169c031460f8b7a123c2d38b0d0a8a183c3b0878c923305a451e483b8b7a1c5c307474187ee294a1f5c5bd0b7e2e2211fc023116e1d042128161107608fc1f583f90c4e1f1e5fa8b631232246a1f5cc3316f61f1c492423f8e820fac11f483b8c2e119c9a943eb916e20ec48e85c707f21cec1f5491d9076008c46088ca9233115c52948cb87f21cec2a2874916ba2b9c26a89188f8f115c1ff8a52847f1d0445b823f0b4e1f1c2d3862700c62fd23e3c063186508fe45b823f0e810fae2a2874915060fac5f9423f90760fe439d848f0a8a1efc3a48bbb150608fc3e384a51c551cee1a884ff0e7520ee2a2874915261f1c27f8be88e9316f422b83ff26ee183a3a0c8b7107605a43a485b10b8e232c5fd8c53187a31b41a884ff06e612342a493150e82133a465ca1d11962a7c5558a8507ee13dc72548cb87d628e23a4c02311821d244998c53187a37c459048c18c2e10649a34749891e169c4608a69152a2a7c2df854507ee295c56287490f1a36ec48e48c18a8a1f1c27f89fe91170bcc31b8800907705a445b85a713da20ec5568b9105e64df241dc169138e27b42d3872f0f16213241cc48f080b169c20247ad86a22f9a353c5a717261a9c7364761958a2df23a5c5a70ec61ce46f9876d189514461fc8e5689bb1064166442b87f239421f5c4f70a861f1a090c3eb017d018e22b842a80471d2c011812118e22ac42958063107631ca090c0230e9629240b480230e9604842d284dd0a56381c54b851114d913763a584dc8a232a8455483f719521444236449b8b4a34b2091c49b024510ae1ff877f0e4210aa250c5b909411c5e38b84148e971d2c3b08121004620e455288b71ced1d8609085a70e96) (q (ReplayFast.packedGroup 6 0x2e20e8c34103a23b241608273016a02f46618cc11d8a03241058dd91d9a3b1c2718edb04a6188a122c24509c5321e0648ec498cb13041c14c3783363b42617c1d5045d25be76e83e51daa0f844b7477b819a3b12114c0cb042107460cc8c371d8a3b0c6f7813d04523b840cd81d1185d08a66f7877b045130de05a80bd24ee00746329270985f334476f477b9db604dc3bd8edf26023b3a3bdcb21026e02f43bd8ec90682343c7614b2187ce0f8c76a896f996e3b5a3bdc27503163b140648c3707160e3476a84e5a61e3b4a1a0c13d1d8908a605a80bd24ee2c940e38ecb1d8e020c1388229185e25bc6f74229964a3b2c1388083017a49dc0e38ec7003a083c05a8ecf045249c40a98eda845337bc0e8877b1dbe0f9c26f8ed483a308a46868ee11bde0324768818b017a016c6618cc125f63b1c01a8b2124ee2c9403784c109ca139c76592cf03a23b54643926307ca3b5c1a08edc845302f47668def1da20c3413480c919be3b1c178823104663b2c0e782289a1b34346f7819d1a4a3b741f492fb1d8e1dec696cb2501063b2a692c0bd04e23b2c0e79276985f068c7628c2f1db934861328cdd1d99067e0cf81349a272c947654d0fa4ee009c0984d0d8ac63b3267bc38d19db0e141998ed2995f3b641448ee1017a183476e88cf995e1192008c19300ba0b0400592ad258a4b6c00882048017002c00688ce99cf0964119898c99bb036476c4cd59a9e3b8265ac137027a04bc7614015802600540939253040132be23b8eda9953063c13486f4990f020c13792ac84db099c1368ecd258e3b2a642c47708c931e60c78ec498ef383c8e54c73829201e2638ccb71da931be041909a98db4b4c7654c6b831a4da47614c678ac63b7a00cc4cb07ce4aa496d8379002a0062632cedb02a63b3a62fc3b91e1930de2628c3718b70004006919c98af04cc767814b1db53156265832707ce0df2628c09303112ea617789d696ab2d545a982f517512d5617982ef167d2d065aa82f305de2d02624c0c92595310ea348e7a9883015c1b14c3f80aa044a61bc275252d30d62d682d319d930ce47388f101fe235a617c3e90ef50dde009837689bb179426e85e692b3066c17448df91be25d407e89589857054c59748af85e622ba611c9a51c8e27c2610c01d00560d8260fc055266530762948f14982703fc7a04b6396c61d6a604c38d1f59301690d85a92631300e29e91b8980314c49be4bfda0a204f47f84bfb80621e121a3c4f507160d1a5fbc2f525712fd629c8e0497e700ac01482b497d314e425b4be797ce088c0ec4be782d600b25f2c52527c91a6e990869a97b703fc49d4bd9819636525ebd24909d52f562dc939f08c52f3602b8d7906c12f2e7378a3e979303fc4a144ad8a660edc9fb84ac8aff15fc15b4bc58b5e16b42874bc38b5e01240f981c903de18045db8cb304b92f0655a8320977b4c4c57d4bbb877e034c1f84bad8a6a36025d5c1bd1747099c1004b9d879a49b25cdc5271c8125e60d1848292bb25e407e895c972f03fc4a34b958a86159a5c9c2ed233e0c3c1098d8a9723123c021443585da46ea1a0c341086a0eaa3f0d3150fc10d7e00e835e971314ec25c4889911212b23b0c4fb0ec11aae02d86aa970f17dc12d891a8d5701740308e1c83c7032c13281bf006a08cc14a86ab03c50bc617882108e2f16f438b861296ef037c0c68f28866b242c19a807696d30fdc90342d985ea0aac16c44bf8a7212fa5aacbab05ea2d5233ec3e70cf92d9606180728c6f0a14117451b8a4a2d943a2851b1d4e15cc31b4b658f1e1d8c2b8861096c750c49f74b61a3ba007c8e544f989f2292c27b8a4e95a3292c73289b88adf2b442b744f989fa13e45234b5f9d0204f47fc4b5d8062022a5adc137025d2d46212816e85e30bc414a4b4f898e11e25a5c03100e12d0e05a83f0967706840994651837e08cc32846999d9a3b1c34c8eca966b04e47674b31a1620b048904b2f81ae01fa596c04903e607b429d84b69653185c2444b27892a140c25c4b25839e0a0493b4b2381aa4ada007c00f002a1d7a590c289041d2c6e07e942e88db16ac2364b198bfa0cc258bd3a30c2529b62a28a6d06420a3c7594b11969e146a585c05713fd21062d3884095932b2496c4b058996131489e4a178a4a14bc50b4b018b7e482490b4aff8442008a57ec53d05392bee1ef832d06ed0466077811895ef06546a94af181ae11dc1f746ef8e0e1bba577d0b705824492575c0cb00e52ba68d3845323e52b9e2de920925d92b862978cf690fb3fec43e8e8295bf44ac265912095bb0f9c0de878895af03fc9e442db85520b6a56ac3f708252b4e1c4917295a34de42e64acd882242e2565c13b027238fa564d30b0ed1038e01c80e2956f04e455b46a781361a9a204c52708112b1630d93fa900f14f44034ac38a4e4ff2278c0c709e12b0630b93528f2b03143ca4a9f8a762a7a021c5ab00852ae602e927e8f13132c3c48018956f06344924ab585320a5c05f4429a83e0aa42144ab3a3da1d02558c05506b92ab6292852f18552a9e2279216954b012c03e48cb816e156a23dc47b1d36232c75d4aa18896120a54fc49903d212e254ec18901d24c3254bc3a900ed2a562298d0685bf085c16f4a759c4638bca128e0a94cb323c5328a7495070aa45414a939356269c1a689a89523) (ReplayFast.packedGroup 6 0xf8c28b8329073a1be437d92db0d3e11cc17a821e83ff02ec0328cc319823b5476c800f1dc208441f881f1060e07fc1d683e709c637bc13c8ecb032e0ef41e58ed71da6145c1c4839d255e0de2183c32d064e3b5c3d98ed2848b0fc40f883f5043b14f4a00421184223b6476a84e31bde087476b87b31da60e2476a80651db2087476b87b31da60c9c00782451dc108762718def190e0872122c3e70f122b740e28ec7048a3b2a10ec08500ca3b640078ee104ea3b541f384e31bde016c69d82a1053a09e41188c791d964bd428b81c50439084695b8ec8832f330c6608ddd1d9d02ee05d8ec9098208440cb8ee109963b549a08ed91b3e470414e81f1090d084605d8ec90982019476f82111b5a3b842658ed5238214249a08ed91b3e07c429c83da8423019405d8ec9052e084476c42f983ca1a2c320421183a2003c77084cb0eca3b5205dc4c10b15019603284c1186e01940e884c5098e3b8476a827f0f6d0196767821100ca02ec99b406589c637bc0338ec900ca321c761800b03a23b440c9820328d908466ba8ee109ea138c6f781d104220be476484ed04ea4aac05f8ecb1a7e09f411e8ed124e618e41838075026e353c761819305822c8462d430789c637bc1c684e485f307449244211986e35d477084e31bde074413a92ab1d9634fc11e92730c72084476a83e7041108462718def19ee138c6f78073006e33b2104c38b08f1080e65a8ec48097012c93840b989ae1562007c00f01ae37bc1018ecd1dbe3b3c1048ec904ce3b143bd800b03a20be426084d71daa3b6c2f1850f017211e41c48ed3096a3b1c0de820124e618e465a8210817302e4010c0211db90be676f8ecf198e3b6a104c0b70cc9003e0e8820904063b341338edf1d9e3b143bd800b03a23b6c2f183f50a1a11dc26084d71dba3b5405c8191001e1044761814b025d082676482892809080e6618cc101b209fc1f881f103ff3b3c06c8dd71bba14f414f41f187e211141fa416b83224e32095c02112dd037606c8cd080430744467401185120a2c764820b1da1002e0148d8d1daa002c1f283df060e3b72005cc571d86343c06e802103a2002c76e81f1002205ac05f8ed919de035c7628ecd1bde04f42da401183e208247648d8d1daa315c7618d0f03fe04ac1018ee10996004476882831d9608f476c86970dda4e3c62a8ed7237a3b4a095c1f104123b240058edd1b1a3b5462b8ec301ba02943bd8ed91d9a22f413f827902563b84765866d09961d1a101c1f104123b2462b8ec31a1e037414582851da23b2c0c982c1268507fe0f882091d92002c76e8c571d86343c06e84391dae02140ff82031dc20a2c76881931b81080e0ff800b1dba10e476b842503e208247648d8d1daa315c7618d0f099600441d08ed10a2e0a0c76541ff83e2002c76e8c571d860374052877b1db23b3445e827f04f204ac7708ecb0cce1bdc17c41f184123b240058edd1b1a3b540e88edb03e21dec6928ed91d9a11dc45e827f04f211847708ecb099611cca3782f883e3315c7618d690756082476481f11da2363476a81ff04123b2462b8ec300ba343c0138c6f0ebe3b2c0de82e523f64b4c763938304620c2c91c8ecc83ff13042658cd483e3363476a8c571d860824764805d1a1e0374160820302d64ab455c92cf25b604dc375837303e207fc32d8ec68dd7343c10487831d91196e3108dee8757002c76e80290755080e0058edd0052080c1d5c085060f3b5c16bc4390755080e1048ec918ae3b0c02e8d0f255a4b6c1018ee1050a339476542039b1a3b5468784cb04050826104800b1dba0a0476582891dc2020c687827b1d9a1dec62b8ec300ba0a1c76881930cb60b5c17c81d108cd0be66c68ed5084a10e43bb8ed68017009c0058ec924f23b440058ec9004e32bc93b400b98ae3b0c00582c1060e3b42005c2f91d9a363476a86eb1dc2132c57b8c571d8606542088d0f01ba349400592c4860f0be47668d8d1daa1bac77084cb15ee07447678313060d2bde6c68ed518ae3b0c06e827904fa3b2c76882c11aa62bda375c2f91d9a09fc0b586eb1d8905ae014802701060214765816b1dad1bae17c8ecd04fe349462b8ec3032a363476a84111a1e037494192c5027a2cd41608def1a1a3b4217ccc571d8606546c68ed50822343c06e801b0ef61bac6f78ec51af23b8417c9283026e01f217cc02701063b2c17c86369af31dec62b8ec3032a363476a84111a1e1936265800e85f3363476a8c571d86037416a82e51da20b0457b864d05f11bae3bd8c571d8606546c68ed50822343c0148027001e132c77086eb010602147658ed7050a05ae117816b07551bae62b8ec31a1e06546c68ed5082203741a09282801f1bac007837c9aeb074413f8cdd017d35be1868ec49adb3b449b98eca917b315c761802103a222f406c8ed124920b0476441ff80e600140ff4d69831a3b1262dcc5b0f05354e92984729a9f07440994c5783a2315a69fcc871bdd138e2718ed89a7737a47674d258042074406080be9a1f098c013927700423b24136ced903a209b25adcb5b1d8531e663c8ed0848b09e41224d0d8516035499b4cd184fe02fa61bc58b1d911d1e3a3847283a3074476c40b987ca02e476a41d183a237bc271cecf18563b6a0e8c1d1186d02e61f483e11dc202e476b41d183a2066476140b98676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc161458304948f14944db495f8a8a14949d9495d957e257c07f8b388cc7198c177895c92c347b461f495d85ea2582493c0c31b9124369db93c091c7238c4ae80fb01f22c32471c92711c603fc4864a0581f2080c2c08f4092e33e0c5658fd692df16a42d58ad8924716a42d589aa9237149460645a197622b5c4b8458d8b2a16342cd85a1185d242617a92ec91bf0bd490b48cf8346321245ec5bd1c1921062f88b8680c7127c031482d87be515a16cc58905b11fd606c83f48fc3186c9a8421d888a08723e3c0d518ed1ede9348a648f67030c5a547a580622d923d1c19924751bb618180e90d2a17e492d80291216062413e92a48a6b034c5ce44038b56100a28ec5250a390b8e2de82e2857716ac15d42438a6a090a321c5f112350c1e5f7845317f107f602f8643060e07f435746438dda190c037459f846a2d72113c2e5016a02dc52e822701d2314218bc3170c0d0a1614292a685b316442cf859705b11e261a987e08f07114ca1d477d8eee008a3bdc6c305891dde29e8e308ecb15249d9475f8b4a1cba3abc45317ed162e2a4858a8ea7171c62c942b198a51aa3a3c3f50df702d423246eb85ea0aac57346b18a5e159a34fc495285648dc274469985564efa34bc61b088e4d640ff42038b52080a345c561061d19b629e94028ccb14c43ae465b8b5e511a326c5450a9231ea320cbfd1cf1185682f8fff027a3a1a094c4410a720e8c1ab83da8027030c018806f0c7249f4933808100b606541f2868d08221abc009812903fa0df22c5c7530acd14162a481d089cb020c66442df823e0b7a271d0391fc204f472744c789661422262c5a925b912a690a82c4890f16e42e744738b561d8c2f987390d7a15fc25444618a8a4fe2219c14b14bd0f2e9158614878b119c0b4830882e706340d8416d82da05cc0ce843c86330c641ce8a12877b015468a8360810f021c11a8a84875746948ee4027804e00ac2588bf506c10e86576839f95c60d4c572439da7360c641a68a0286330c649cd437991be0de407d80ff12110de649180f916110d0630d9402860f0f94208837c82df03a40b7404d809a027a16fc0f9028220b49e442d9a34a0e12140c797169909b613684f709f6280a136ca0509fe291a10ec5850b1e0872123c5271081087e2d591ba8423429428b909c841314bc3d1420381f64b72085c029003e042a100c5ab05bd07fe30d831e83ef14f41f841f1a4de07da0e8c52d09ee12342b38757094d065e5af9058832714947b7412b8a7612f206dc6bd0a6217ca05dc21705b102ce29e802280d316a428240678a7a1f1a032c137021e29d2008c3c51d25003e2ff818880170004002c0d1048e4e12001c3c5273900060018ec90002003c6908d128007003c00080b304d9000600084e300d2003c09580da8003315c76184e31bde0d0462b8ec31ad200440008ec90006003c06084e31bde016c03286ae8007003c00581d1010602147658ed7039e0b949c491fb02ea10cc628400198ae3b0c2718def0682315c761800f0182138c6f78cbf00d23b34002830b000218fc32086830d623b1414a818d189214c499f4001801e03042718def00de02ec0008002800b004462b8ec300ce35a4001c0691d9a315c761800f0182138c6f7805b0dea4ab435780030c724b6c002807504020dcc0ff406999ba003a033c08318d9004662b8ec3001e03042718def1da2064c762813d002251b4764401189c637bc0088065806a3b1c0e3800f004302dc93b401198ae3b0c768819309c637bc02d800f0182004400581d104061aba008cc571d863b446968ec905821fd2007ced90022008476a806900ca019c764826709c637bc3bd805b03a2065c00780bf050a3b2c04181f1255a31bc96784c1247e33b20f8c19700423b5403481d1017e0a2c63c419780423b5463281971dae3b840108ed503a201a40f88c7926e63b2c28b80671d920714008806504ce002c11e868f256a1bdc10f82d507e20eb41cf842502e907c60cb8ed7010a008476a801100d201940338ec904ce1dec0e8820918de07c46b64209804207fe6328ed483e3004403280671d92099c2718def0ef6016c00581d10ebe1e0c00282c116b61aba0cbc02118e1004662b8ec300423b54034806509c637bc0e88b211dc202fc0088ec48043008405dcc6b1d89008600581d1026a3b6403280671d92099c2718def0ef602ec26081971dc2003c10483e50041065e03280671d923b0c76c82670ef60f9c32684111db6352c76e40bb9d8601940338ec904ce138c6f7877b00b602ec77084cb07ce1934406875f0f061bd4002811f0f4902ee76c806500ce3b242718def001e131c406877d0041019e76c806705123b840328c6701764b9476a40bb8176065c62f8ed6832f019c1408ecb05123b8428b80bb050e3b44032877b051e065c6b78698832f071c9b540bb89c637bc76983890176019c1408ecb00ca0a3c1068ce71d8d02ee03382891dc20f9c14080650ef6138c6f784c1040e02ec76b87b31da600dc193838924c102ee7708ecb051e138c6f78517140e0e24769936b1d8e0964119899c80cf019c0e880be80cb3b6476681d124923b2403283f503e2367c57e8cc31d9e33e4167406580ca07fc6608cc3048a003c77081d100d24aac765827103e2367c1d680bb038a0a7c13e81971da20ef41e58ed71da6) (ReplayFast.packedGroup 6 0xd2e2d487630e720d44253857d1be50bb6191831f0cd609f48ec41258bde110c32d40f78a5e2dba044c08919ce273a044cce5136e0e442dc82a721ce0ab467289b701120d2c2dc891507220d544fa85cd0ed21dcc35a86c70dbe0bb42dc83910b9a1dcc36f87670d7e46a43b4871b054e439c07a8bd503b614e409b81690762059462a8487097a3bcc092834507f24a541798cf1058e0ed4564845901ee0214188826b0b690d561c88089151e121a1a5c5b906960e442e687690d6a022467289b706aa0fac4c18ad718890fae1c885b90b9a1da435a8bad12a22b5c54d435586aa018c52443558b720e442e687690d6a1b1c3b986df05d90d2e6728be119ca02241f58a7e811333944db82a7011216e41c890e7055b253407f8a2482072edc130408999ca16e41c885cd0ed21ad40448c3f136d022667289e1177e040c29d85b9072217343b487730dbe1c1c36389b717aa076c5c98089055a2ed40b48c52855b0fdc23691ee82072efc2dc83910b9a1da4383817719ca245409b85a5093622746128c1511360fdc8f7835506961e2425184a102060ab4374478997d626da24dcbbf0b720e44672878918ba10dc24d4bbf99ca28924f0cce50b720e445df89e126b92efe6728bd307222f1c5e792f90ed21c1c4648bbe81130fe4044846d88da0d1424584bc8ca72edc72742af8062197a156c2af055a194a081c7070b7216941fb921b0dd20abc0814bef976e479c1304b7b8a4a1cba4f0cbef136d10261a98408922b339c4f08915136e322c5bd49e199ce33bc47e42ed88c6267417689e099df339c67789b699e714b45244cef872216e42e687690d6a0e64676ca2519cf0e445a64ce58a4a4e0265ac25f1a5609824a9c0cf26620622482c77513fe019a215c42b082d1a5e482869712a510ae215840a986f112461b459f8186167a5fac2e117e9144630d851082e3066c0b84ad38a5a2b4a5fec44717f9294e2fc8a5285c3125c65a428385c20a0a66ec5f9008a011c0c441fd87ca07f2357c05b0d5d137630b84dc9623149458847538a061d4a5a7c38b169d0e761d6839c810f0a3c0434027803a009a654c0cd19510bc606582f08cfb09d433e47618b821d8266ac52d0a4a2e62213cbf9084e1a9a668c01f013201547974cc9a2b63a541c4915499870bd434c4c6181d248d2151c25105452a1e694831e81cf0574073819e844b08944c844a187ee12820afc2a70f35039e0af80e702b9100e6978c608723100c1c8479b81fe38622bcc2a718250d1e1a3879b1d45100e6618495080613d47a885011712076c6a189be8807100c28089fa89131224442923488073d446618501150e13d420181db0af20d141fd4a878a4a14c45434cc58d661afc8f842018a560802661c5cb0691330607f8e0889d7048c2754cbf82a20c7a65ac35717d1246e297891a80a7013c0298188995f1254a15833309dd321e2239400990b14eca004abb8a4a14c455d4c298a4a14bc614469f8d3e0fea1c8c50107211a7e987869e98f7232c1fa430583360c1263cc0ff09891c5e1fb84530e2e4d5407a811702a931de21f860698c3389c6304c7182b2057402391be972f2e5c50f4c6f84ee09ac8824b399fee04f473f425d84b62ce412e4c6d88ce4fea635c1a3017d319e1fb80ff1cc10436074810c8d6315143584b7782722dda632caa125712fc659d8ff8860f0c1c227845717e12b9e08f8ae6973f047c22b8b00968f186c1904007800e1f82457c8af168e22bc17a8b9e98bf24fc4df89a711da0b7c4fe41d583aa08b262dc5a727610b7e0d382de98af01449af4a8d8b8a2a3246dcbf307551a5e48288da84070fdc1014007800e1a5a013c007004d048e00381229617001c58540dd800e03725e0c00717812f9e0038be698ab001c96141d9800e076255ac007156931460038f4493ff001c4ff42fb800e0bea090c00702412fd60038bf49893001c95546d5800e1b525c8c00719dd02fe00380be805b001c0164a07940e27ea482c0ff01f62412503ca030a5a27f44df8a07134e0fdc2e28b90987f33cc9e441af8a5e06ba61bc66d00c52d0e5a193fa981b0c3c109828f27e115e66f9857927c92ffe29e811497fb10645944bf98a7a026c12f4409872e10225f6c52d0f5907461a981d0847f2fb411f8bfe82e30b940b84bf781b249223b0c4910ec12fbe15380f521cd06e630d8322836703fc6fa40a5837202940d94a8d823e0a9c5464a91854e1822176c2ed1522467a55cc2a715712f2e04d853d04c12ec629d87248f1314cc3c44b9d88ee42d2577caef1ff12e6e1768640972b171c2f44b31966240025c3c52517292b4e24684f7094d163675a8ad323010a0e141858c958717942c884ba88132b0c99a840895f32f2c4d843a187422c1c1a68af896cb0d246d44b5f9e6e031c87a434996be13f41a44b5f867228225aed25500ed2d6e1198f028a37151428d4b4d8a4a1e9a5a5c99f052227da0f8c1f100ed2ce602781f2966b16ac07f87ae964302d41fa4b0da2f643a428b916c804300848e54afd87ce48c257bc18908862972037c033019204fc03742658106099495644898c0a17f42444aed8106020478d4ae59a2e2002348c19d0d212b8e04d853d1e5d2b762978778895312a4188496d8a4a25b256cc52d27b52afe2d38b9a921b03f44864ab98b72439a532d27d156d)) (q (ReplayFast.packedGroup 6 0x3bec52445838a4a160a45ec0c91aa122be2d784bd0bee168a029c053115e24640f948af982a07ba453c4b506b51a5e34b89fa8dfb0bcc4df45138a1e2d92272c4531a0622f21e0c0831b390dee62a8be8855707bc5688d5a84eb014c0f641c59a6e0c8203dc2a905562682015c01f00f63274014802b06f60c0a015c6fd0782007c03d85ef0b2e163c014802b038a229c28991e913fe05142798c93070e22ba0e2c01f00f61bf46448ca304ea017c2f8802b191e232c03b8c9925360f8c646884119024b040e28517244a245411884e49197328c2f785970b1e47a42798563115f1b8c6638c9e8dfb00a401592e724ed0f0600f807b0bea17c401583c124f21bf42c688ae878317bc2fa85f1078249bc1bd88cb0dfa01dc6c288af04fe0c821e0c5ef0b2e163c2f8802919460f04279833b14ba01da6ccc53118f117ae2e385ea9a530884111811d02422412399c5c71a510b162df82c50e66485a573c2f515cd316624a85030b8e13bc66f828923ba316215cc6b50e0e0ae42c08e3c9b2f14949d64d8d884236624ccc99913e12a0e3678a829b1707ac0f4802c9b03018404283df25590696066823b0162069414a4d6d8c320c82624c5fd053a4c44624825e957f140c5c4405180ae014465a422b804608aa23dc38508f5298e0118a6288ab35b41c3838d1c69109e29385a7157e11543b1834503b61d14213420987ee08220e9c45307ee22f441d878b0f221c1c39681d3243535fe30d8d3491b7236c8ee4d358b5e34d23d7c5ab0f5d099626b8382818f031c1324d799b1e27ea346cc1313f50dde93e926708220f941bb868c9aeb05a42334d6f93260a444f54d6da0ca0e2c7194d69853a03640fb4d53a0d241cc1c48e3a9a9f2cbc594477380361dca69fc27d05d12c1e2d38b069a77272408f8a2a977f033c5df807e9a6b14e48d7413b9efa38e409d8fd29a5f3cd46fb83891e6534b62ff83229a5742c41f290b89a53140c2f3499985222662692cdd727e1348629e809b089229e268bc53b19692a7e54f802d03d62fd224cc53b093207a425e4d13889e1adc9e04d0f8bde11045ff45438a864eca1dbc7010c660edc11d856c9a1b48149e0451589f6145267bc44f19cd33ce2298ce699df0b648e084b699cf11ac9ab897699cb112429c8a788da71124369499d8a6214944ce4b078b5216ac5834183a406060a62dc0ff144d15f66f9857d18b533862dd8cc98b7a28ba645c4530b7a4d3495c4c7d91de0d4c4784c5d98ba2392579c35115e52e1e2de84571a150d2e296834a8a2b14545c347618b82152463e43db996e4c3c1ed45158a2a1d8263ec4531a1531de2ff831e98bb077c4734c478a8a26da622c0d707b902a611180a8984b1b1c16d4a9d855e4d720a8c15126b90ab627e82ac820f07040838a5c8b97497418f43179a6e0c6a157c0e90e810ab6156891b184a11249ae853d0b96127c157929125924fc418983170a1e36a2157c2ad123630942e5849f153a05a4224809b0a7a4d7407482af187f34543a08f2e953b0ab448d8449184a026c29e935d01d2172c24f8a9d055f4d7404d8231061605dc28782ae953b2a74088801d19690abe09b82af229241748948f39029e063c32f80311d090abe09b814d02a241fc8b18f671d76063c1574c2781ae3912612c49f076322dc3d3410982120ec2438c02b10e130566b88a9c968706745a142ad89fa0ab429387a6855b26dc4e785b9055a454a536c0d707e107f60ca81fc8eaf16f43ab47838a4a29b2113c5bd0f0505c6113817097d706240748a5c97ab14b42394bd3854e0aa44dd4bcf8a663962184c0b706120c824adc4fd13310a2e14583208c6f256c31b84f2926724cc03b491b923616e41c88a170b9d17362e6891b835603de29280f68b9b0e442dc85cd1236173a2e6cbcf072216e42e687690d6a2b5c5f2894c979f33944db4bbf81aa098234dc69b124d03ce0798994976b186c4f04bad8a4a3bba5d4cdd70876019a5d2c52519e52e865928fe48547013c1514b118922150c1cb8b10972b40d47ef813d1c912626148898895c71124571434b89fe0d2a5c9c48f0c591ea629287a8969348349f0423f94fe08fa582c5a71a6922eea1688ba84173be47958e011e223bac1058f3e8f13420486b8ebd204a447c105916482fb06940be46df8f121b7c70b4acb99922b2c744838b229d2b2e1c683871d15260e4c1915095930dcc89c487790ee127254dca9b05ea0bcc5d04a9b966e0bbc5a448918a8a22423cbc5ef284d1dee2df86110ef61e32140c28105ea1e5c5d24a7f94fe2a6c623473b97521cea54dc34d06a2309a53fc34f06a2303a4f0c5ef18ed260e748838922b125c62a487868b1716ec2c544a39d0a417409e8ffc866b17e42f785f700ee0cd425149519fee448c16090b4861302d41844009990224545a38c8f24de002248ac18d248e31f244dcb2102e91ede13d94128f1325c409f813d1ee91dce01483608ecf41b474f813d20191ce62298a008dd30d4426846df95963892335c6191729185630a8b0509c5163667092790641129e073831e89470f741d44001806600c400041b7819206da1a3c3470b1912863db831c89373abc73585171d81121e8c3917d0a2e43b2236d13728c639fa1dac3b5226111664e1811f14350fae28193ea876b3a041c4913886ab450c73f838d225d) (ReplayFast.packedGroup 6 0x23c0e1808d01de359423e847f03ee500c65b91dd01d20cf40b6404d8386023c046804d1ce614f46b28d67099a42d2077d0b52162023c0e1808d041611dc85c822f215e04340a384191fc210440778960821b023402a810c845f070c81c84772172023c1058e4f019242c40608389006e01c431c8377046a3f82046d0b5011a3c240e1808f1aca359c85b83f107a213320b9c6c50999023685a808d215e070c0478d651ace42dc44684cc811b08bc0e1823b1fc200f40bb84690182023c85a903902e619fc95d92e1011908ee85b8235828e297a117c0c52071030e3d980c31b8d082e0a78d0883d30a9c66293c8838742d40d2c08f07e903be72780c1079a3c241dc90b301de0e2c85d83df065a06946b1837c834b393c0618031075a015437292bb011a05dc3e4411984761a6a077cbbd0f650306060903881d74c3c85840c794be3f82060c0c11c9e04dc047807e818301ac09f8f8f0d4a138a047c08f216902e60bc8daf156d02c60a48fe0811f034c06b8f091c9e046449380ef217a035c727903901a63c2406c90a9018202dc31c863b259e4aec07581a504163e3c0f4808f261e42bc1c680b92175023e727805b0062020485893ed1a560e2c02a8ca9018e42ec85690a7011e420c27880b1075a05dc8f69388811f229c25a83ad038608c404741e99c9e42dc018847703d242c49f6838b00aa42ec1f683ad09e2023c8418231046a12d40e190a683d34c3c8578265071a42ea0d2c1e9216d03ae85b80ef217a035c727903901a63c2406c90a91aca359c1058f8f034a08bc859930f215e09948ee80eb075e007c503837b13f108be06c90a901a63c2481c80d71c9e03bc85e820b1f1e32dc0d2420b8c764aec0bc80e30f2a167c8418231050a429a0f4c191031e42e446790ac834b42c408c80d71c9e016c81c80d31e12036485480b5034a0f7c69590b3014711dc05141a58c72020465490ad119e42e41bb8fe1028e33aa08cc0d71c9e40e405a811881df035c72780d31e1200c481c80c103d2069485c820b27da03bc038813709c604fc99e8f8e81df069407790b88417069485c80d71c9e034c784822f01de249a0d2d0390322034c78480d71c9e0fa406080d9215209ac0f490af00b61e7496780b504164fb40d291dd196e42cc91e8231244908be06b80b5026e3644271420b9c9e40e43d98119826e082a077c63b257618e40f490af01b242a413580d71c9e016c0698f090062020481c80c1045e32a437a90ad031a3f84077825f075e42cc21c81190f4605dc2cf82e5214d097e047808d046a05dc9c490a6845f02d405b83e707c642c4859940f087204848e141e9a61e42c41f380d9215209ac06b8e4f00b6034c7848031010240e406080b5045e1e7496786af00de04dc0f484e2834b0204727805b0dea1aa499592bb006242a484181a50d5d08be81c818d26d23f82105c4e3027e07a66758f8e839f169c9a741939a0233fc30341718b860bcc2a48ee482c716bc36941518b8e1792078c53b00ce004c2d7946b097e03c41bc88e10c0e0f4c12f82130a4a064c3a289230ec504a64a089ab01f223c2078c013021e2e2424584bf0a7651ac03385af0c0e34d41e483d304be084c4918f7d025203c47e241298252069c08e88fc8253290c08ec5451b2d03c649f84fb1295024609b869a80cf1a54009c5af013602449ae80e900261ddc601812519ca297448c80bd066a08bc6924013a6ba03a40338bf927e207ac0f489050fea02442fa806727e22fe498881eb26ba03a40f4890517ee004c62a8d8b06ae1a9c04d812901ba47a427982e117621432033c0130bea4d74074809b0b5e019c6c5835702521a9c1a182e7196203c2033d35d01d202445e58067023a31540958357005a088c1054067979609e400985f5012216bc0b48ba9185d004e2fa935d01d2024404d85af0b2616542c8880702a205c45e58bf5025609e42e991e706ae00b411181cf060e058c03382d707024a4404481350e6e0b3c4e88641224e2cc47988ff11cf2004c85640678892019c5c8843c860f05449ae80e90b22201c0b8812b06ae00b41118bcb0122082e988817482e305449ae80e90136362c1ab81290d4e05c4658817482e34d740748d8b05c2174c04d812902a202440b08d290c3905462c888070b2a4d74074809101362fe49f881e91b164c4448281291bae34fc0ba409189324d74074930d09324d740748d8b149212d43ba8cab0136112429d85af01220b2c08a861911361282048c09b09324d740748d8b0252292425a8775195616bc29d81370d4e0cec9ae80e90eea112404d8177075a08c428684c111364fc46ac8a9d190e091459080a3018205c418d8135164a0544355820b0f1202040488c6f0c8a2a7c18383e91306354c0c786f4953f460c75c8afd22ed2a762f88cb10605226e14c802b0489126622485af013614ec5fc8bcb26ba03a424c810918aa12f41ab8bef14a600b46438bff1bba088c54e8175113632c49e94a9d82c6106c24e4499a6ba03a404d84490a762a7461f849902d2345a524c2e1153e03a49ae49ff81ea232a3f9c3970a35087e2d5821f0be60a3c35e935d0fe62f2a16dc5ab15ba373416d4915a6ba03d497886b30d6a373436c8c0d1af9232e2d48d86830703e49e581a703051c9e51f8a2d122a1c9c8d488ca922b28fc6fd8a2c9197))) (q (q (ReplayFast.packedGroup 6 0x1a2c67842838566269c14189fb059e10644fe88ed152226fa167c9fd140224fc4d389fb01fe1ce435b921a85070acc16782cb2692164c2ca85ad197a16448e789a7137e0a9c30c8283127e0b5c4c685310d190b5e095853b17de129a167c2b3137e269c1538619127e23b49e5920118be2804167898d13f6304c296852f140627e40338d34859f269c2d58664850724fc4d381db13f626fc15382828567282448d8a071412269c15980131af224fa159ca09131a0e4429887a71411023e2818c5905c2023c91242b18b561d744659201068a0ff415e428591821372141cc6713f909de0b484aa815f0a9c678875b1cba47c41f48191015d09c62e38503195e12ea132c0cf00fe2a94622425f98b251aa125ccb90477374c1c48dc2846b41d483683891c7d08be2a284e483bb077415841518a060542105c4450cd907e63c189b683eb257415e41e781fe232a0e1d21b288a06de1a689fc836329ac25c417382e648941c241a580ce196a0b9c385238205ca0ccc2d9097905ce19f84bc82df125c25e416d8a6e1d720b5c9a1130e077c4e54147828e307a086cc5d11f103be5bc8cf316e503ae2d485ab158d031e159941e818316a454a40b983460f12058c5af1909029e1ba8493099d028e2a4896a813f111467c409d8c422efa047c53b06622c9c3a980570c8d0236292875880f302341d88078811b01e44ad84fd139614c49c04079853a2d2c0f78ad1059e4222038c5491499018605b827f17ad0136172929a808b40e485a90b7014e01e485780ef0322028c859804d1f1e030402280711e1203141d781e70172192432292bb089a4a1c0b58061156e016c8588fe11c9e06640464071a16e029c03c80ef0322028c859804d1f1e023c858816f1b0201c494380b127d9023e04790b680e3029c0268f8f00f242bc02080ef0322028c85980c102de360495492cf00e1011602290b7014e028c8598079215e0ca40268f8f008203bc1f081910182027c784808f216205bc6c0806125524b3c37b839b069a01c60388afb018e393a047c08f1aca359c04e409f86520ebc0f386e1073502768ee801f0c460f440fb932680c3029c05190b301de0f840c8808500c205bc9954045a16e01e485780ef0322028c859804d1f1e03046b28d67034a11a405c8f09013a03240668e4f215201140b9409d818201347c780a3216603bc0c88079215e069423480b91e1242dc04e8fe103f2027a05cc3af0495027e85b847d08d2029c0268f8f00f242bc02080a3216603bc1f08191089602140608e4f00b622f49568177259e3244038843d27da10048ee409da16e069423e847f08d2029c0268f8f00f242bc02080a3216603bc1f08191010a03040478d6501be2ddc0e1928302ee3c2420890b123ba00a400f833d02da027c336809c816307e405881b0814f023c05c80a71c9e031c5b090b0818f02c407740a780d601e48578d651ace029c1c693ed21760e0c26b84db217a0eac13b8271215a0a0c85340a780f201ac85b80a704c601347c790af0082030404780710c7e1a0c05f819902aa107408681770d2d02e6053804d1f1e01e48578041014642cc06080b91fc2031c72780eb21624fb40db40eb84c6023c1c189fd071a374485d90ad09ae09dc85e40c781723f8406390a9216e052402c40c7811e09a413590ad1b2642f205cc04d1f1e2adc0638e4f01722edc78440c789a618fc026806f1f1d01e6077804d1f1e01e47f080c7156e134c31f922300de393a063c41101d501e603c81f5014642cc07783e1032202140608d652446393c02d80c90332082c85d90b7261e08bc8588425065a32443d180c7117a3604234844d25520df4260850d0bba1df41f6422fa61e42c411780a32166488c72780c900b607d407783e10322021406088bd265611a437b882d075a0fb2117c199018f023c063420b871603aa03cd0b700f206641058c731c9d082e05190b301de01347c780c1011e016c01980c900e218e40b580c784c602fa03cc0ef009a3e3c0608fe100f2393c01980c900e218e41bb80ea80f3028c85980c71e120f3403c89fc83eb01347c7817702f214d478441c3875e07d2077d0b701de42e20b7c0c50192194c78440ef811e42d45ce83f48187134c55b40a3996e070c7849039009a3e3c0bc90b502de42bc02090b7018203bc1d680a31c9e4fb406141c383860efc85a41c381de42d20b7c16f216906de5de8070821b043481c416f877203ba063c04d1f1e03047f0818d018e0eb412584691975031e7f080b9031a01347c780c100f242bc1d7824b08d2031a03ccfe1009a01e4987815921622bc456640c7811e0fba05cc18d009a3e3c06280c1011e2adc05c866708d24aec0f383ad07dd028e1df80c71e12192495d8081018a4a1c65b80a302dd06c655b8fe082df42c4030804d1f1e030404790b91a560644058932b124a098c7f08199017d0436060846908ee06c40c890b881df023c1f840c7809a3e3c1d683bf03ce3c22058c411018e104405890b6811b05246c8404da16e070c077804d011a42bc02a83331a462ac4222853907b50236086808f0386082c727804d1e1211a406090b508ee40e485c8191045e42cc1f08329075e08ec0db808d046a1be2046c30b216602341cd842502de066c856830d14ce42a211dc0c10d0208d69678926845f32dc077410da16a) (ReplayFast.packedGroup 6 0x2ffc0f7899303be3e221bcc047135a0b2c0318a1b1286043c1bc4173808e0b2c0878943135a018c50d817306f30de451541738c32054402382cb021e250c16b89ad00c6286c07e844502e50b5e02389ad0596018c50d89c505ae28321bcc0fd062f069c7bf42d7854e27f407e834d1c3105ce02382cb018e33ec29c8bff04ca0cb47098bd30f360e240b98fb6843b4a4412c40ef8bf2254c64f40a3808e0b2c2888b2f14be24ba023c0471342028c02389ac8147031c07780470146239c67989b10736112c4bb878d0e2a48644d540a38cd6028c0778047018e26b40acc137023e039e1b9838320224bfc7db40478c32474402380ef014613d49e486b90d6618cc8d4880105d615242b6828f0639011e05180ef008e039c33591c102b226fc003810f289627120acc66b008e470407380ef02b22b244df41598c3219ac8e0834501de028c8e885ad13fa243c5c08ce70a0a113c5c18b7f09661e5c4b281a705ad039e023861923a20564073821c85af2b245c083c316e50876023821d068a03bc28289ca843b011c30c81590c32474410e804701cf12d430c85e90b22039c24e82d7062d0876023821d068a03bc051872715a620dc39e421d8c320e6c0ac8876808f18648e8866b0a12028c30c85e90b2219ac10e83791966035409591cb1b5a01c40238fa886f31864191421d818e0e0c1da40ef8cd603bc520866b145e03bc11384e505d6150489f874710b103be07780a30cd618642f485ad06f2148c2978531079608745b68bb5067e306a10ec0ef0cd618642f4821d154629bc1e48a9112050f2e605821d15310de600380ef014619ac1bc83cb170a15e44bd43cb87ee154463c896a8793111418343798aa22de2077c0ef0cd62c22077c66b162a028c30c80ef13624d349aa40ef8c3219ac0518acf01de0de41e482f70cd618648e884f518ee34b422282eb051e30a462383ca873718642f485910cd6474470a8481094e0564655839a8793112c22b8483087e2c7a1bccacf11ce043c08f93691ee103be1fb80a3000e26c4229921b26aa1c141758711059e47fc47340a381de19ac4da80f51f22028a094c52d1529028e2d5812901de028c30c85e90b1e19ac2d68379000e0f243be8c0315760f7c49a8757122d0f7e07e811f143e1bac5d943c981de19ac1bc800702520f7c1e4893487bf03f450f83c988a644fc9ca9146825303bc3358c3101ea19ac0778b1501fa3e4449540ef81de04a450d4159a3ce0c8a094c0ef01ea05640bb8f91025105660ac80ef1281056607780f5000e3e4450f845311e211641ef40ef82b20f2400380f5127203ec07743c98792056407f80fd000e18648e884f500c60c1c222843f18ee34b44a282eb051e115c2a48a1707950f260ac8007179226b20acc159079226b21efcbf1228d05661fb80f50a920f244d881d308a6239c41d811702b10f2607a80fd01df3e4403140a393420f2407789c301fe25940518cf312d1028e07789a1138603fc4b283f701fa236433580a301ea056408b8307087e20ec22b896681df19ac00383df01de287a1efc00701ea3e441e489a101fa243c67989108793268407a866b16f203f47c88912878b00ac48543bf93ea25340d48a4286eb0dd44e4439b897a14221c2c46d018d0e0680d813d1d610df62f98b050d7a15fa1bdc5250a850a4e2dc929884e3023c19a425f892a09c20cbc12901f603f449c410d832e018a057c72f0f161b643ae86c305e6396c1888293015d018e08680f504be23e403188ef0a66169c4788c7d186638ac47a84431ef1043612f88f900c623bc29988e711e231f4465406384be23e403188d711d223c41bd852711f9018e473825f11f223f4293837d021a018c9e388ea86fb097c47c88fd091e031c27f842686ef111c32d425f91e6097c47f85b717ca23f212fc37d11de14e41bb80c711e6185c2d788f10b520fdc12f850311f60e0c1b9854911ce0e04472853118f22e1c46b879711e90e0629c8377088a099464a8bb1021e30cc7db85e31f45097e1c0853905c2097a1c0c8f3018e14e447d8cef06e613ec2a48557230d0df647988f10412031a1bdc57911cd0dde47b88f3045e23f21bac9bd035224ea0afc94b139a057c511423588aa08d219fd3c3279100960e093690049029e2e080a6867b17bc54e433b869a134219ac495157d0cb62f88114834b161c34a85f70bf217d448c827504a229e40cd85ef260607cc0d28a96865305349d3431b89f64662120c53104810c1e30b82f788322ca42418877237e31c400d875085b30b2c20c80068567140c1fd42838852287c4e182a915cd031e4d389fd018e275414182d911d90a0e5038283140227ec4fe89a7018e275415485ab05661ce417b89e505de089a17bc5bd07ee1864165831f0646322c1758523162e1c5c24580d523ce4a4c25e4283934e0a0c47680c713aa27f416cc42913f50a0e14182b317fa2b0420c844b137e031c4ea82b326d24b5c63886cf05961e4c3ad89e4818f0a0c15980c711da0b6413b8ac085b328044fe82d90e7216f4a1d42d9818e23b415982eb0dfa2794167c2cb1165031e4fe89bf0b8a047c4d382a70b5627ec07e83f7283e2c6c06387050ce21b04389845b0c5a05040a193bf0592105c06482f7099211e2141c28313ca24fc4df86fd134e0a9c4fd8ad718261acc35a91a90db2)) (q (ReplayFast.packedGroup 6 0xecc3cb813302761f443f18f930fa504ee04081a701f605ec33a8709243620c40c1884a826702044d888530cae1f9a08dca1f0c3216b4040882f108e0ecc0c187970fbd03be30c85ad01de046c430882501021eec1d987970fa9046e298852f102e343c42f40ef8c3216b408d83b30f2e1fc404080830cd21b2c36687010cf24afc95187ad0a6203ba08dc08501061fc433486cb0e8a147c4564117810a020404192cd25fa147a077c7db1a1e1f32073c3f50ee9039645d813a81774ce413040ad9e820aa44f140a38152008a03dc7a9155a004c750404786a602b201ec0b707e9006600c80470596018c05d803d00f624ec49c89471f26250203dc03d0176011c16580630032065c087807b01460c5c4e440a385be2a4450f407b80c60c5c4d8403d808e0b2c0318019032e043c05d807b1342047c01e407b808e0b2c05d801900f6043c031819719f6028c2228bff01ca24ec9f0870f0d7a0af46bf816a81cb2a4403140a38176011c165801900f6018ca0f870f0d7a065c9e480f71be101ee0318197021e116401eca5f1ee1006630c801902a201ec02382cb00c602ec01e80a3134226d44d5811f018e0d341c1837322d240448f681308147011c16580bb01ca039c4eb80a31386018c97886b30d7e330a051c0f501ca011c07389d701760b2c03180a30505039e02380e702d2039450e89c3054e02ec165806301de0bac5cf40ef808e0b2c6b6936900b22472073c0470c3200640a880e5144602ec165806308b2039a072c0470176186400c81510596018c07e8609054e273407280e781ce031a072c0bb008e0b2c031803d283e186400c89230c120a9c3848bd301fa03940b6898681cb17c45d881251a76271c1e789ce809717042e289cc807b186400c815100f6011c1658063017626a44e08a1514160a9c2e2811f07ee03f458d81590ce21b04389814102860b2420a84170192112c33e87e103a6284200cd3690236011c03d803d0176045c165830b1faa10dc025823113520a9c50987fd0ffe17140318a0b07ee03f458d8f710ce21b0438987551a2a050c9df82c9082a105ca0580c9031e09cc1f2900924724ab45a78351003215a2025ca13135207bc4c781df1fb900f602382cb14be046c08b8177008e0b2c03180bb06163f5402582eb06263fbc06680e5007a3f7409980cf1c42061c1278fe90ca2078c34c8c250d8100f61858047059601ec08b83131fde00f41188177245e34f47f28e21030e099c12b80ee807b08c47f78177016e024c77581331fba337c7f282670f0a00bc01e81f306be4022099ceeb1fde076c67e8ba104b1039608b81ef1fba012c17580bb01ca089c57c40e5822e346c03d85ad0a7e321a025c047022e01ec1658d6d203603649c9804b088e033c6a281888097012c03d853f030d012e6b681171faa05dc02382cb00c608c414c813302e63f7402589b3035e38840c380c904aa09247758fe9011606fc07241af80c635147b880fd1441012e6b682990236045c02382cb00c602ec0d780cf009635147759009283648d41a983af143a077450f41af822e011c16580631ada05cc7ee8299026608c47ea9003031e2c1c0bb8e2100b603240c3825504923bac7f48081011609bc68e86490c8a4b3c37a87a5072a0d3c5704187808e0b2c031892f022e346c03d86190b5a04543cb8d152816061c8048eeb075e0e9480c41738532011c1658519035d04ce01792711c4200d40188fdd04a23baa08dc117008e0b2c03180bb1342272c09993691a3606d46b6811b03c205cc7ee8253022906d608b936924de273c2a290248237045c02382cb017626849b48fd51a3604cc118811b139605dc031830b1ada400c0c78173022a273c12a8eeb031203140458d450c92192c71092cf0d061e940da84ff0b7a114c2c141738886111c4e389c31392113435b8770826707bc0b593691fb9046e08b8047059602d4099811b03de05ac7ee411b816a02dc30c8172822f011c16580630176186408f811b03de045c05b80b502e72f040b989c901721f8208bc047023614641658063022e06be69e930d125d046e03d811b0a220fc430c85110fc202dc06c80b90641046e02380bb0596018c08f81171a7605cc6b6811b01aa0a640b588488237011c58380bb0596018c08f89cb00f6270469d811b061606bc4e0817700c604e466c82d707e63ac216bc04b1a8a3ebc1a989c282e70bac11380ba81df2fec775407b8b5a186402380ef059605cc601807b03de112408a80bb14be018c16b83b506f20e6c1e1811f1fba3fa44c88fd5008e0b2c0318233046e3fbc7758db107a20e021e1c1ef139e26ec4c3816b042e421a1cdd24314f635b21bcc6190b5a30dc51042d781ea247406781c080f7011c16580bb07ee16a430c81730b5a300c4ce80ef14be018c16b839b06f20ed407e89a1136e26cc4d185c5039e01ec5c943b583de3dc47c4811f02d50e6e30c85ad008e0b2c07780bb14be018c61b877d1366272c3f0891d08962a321bcc0f518090b5e22482cb12a505ce2fb8c9f19ba2a94613927081df011c165861901dd02ee02382cb0c320b5c0b980bb145a03be07781628177011c165806314360b5c0b98a31135a03f44e286190b5a30dc4ec890d25e228a43598d0f1b9a02ec4c9417385ae0de4222804702e628b4165810f135a018c50d80fd19f6) (q (ReplayFast.packedGroup 6 0x2661d18441010a020c292851f1022151410c873f05d61d545f3881300061a5429e8cf90132020405483dd06b22c1c3bc40a998f615ac1868efc809b1494337400f8b522b72001c813001603ec001400d85e6021421692f7154d000e001800d0045000e001800d010a02040418301009a003c40b883d05e6438479e8291220209e4992404d90b621e441f92d70d9e1e4c48488728007000c225804d10b620fc96b931711bd013600680030896013405987f6809b020c05440038106000c026800f10b60c0441e82f321c9003e006804d010602ac07385bd1072003a073c873001a013405580b385de02ca055c083103202a609d8816809b0034026881f08a62072026c04d13ba114c431404d809a020c16e86cb0e8a196436780a9015502ce04182dd0d961964040824081570204041824110fd02a604280830a56015629085730be50136006818708a60132001c00d0b5a0204974865d2366349c115816d017a059c21d81d50b8e04d49a0880d000605cc02a860d1e16132c79d40559e863d6477684110501000e006822b045a075c05b8a63010a020c1e38003097a050c3e781a6809b0204041887913ba207c08d9308801f209c29887ac801b04cc02a8081010a020c78e800f001a349c79e400d810a01540408133001a3d7c0268180801b04cc040808500aa003c1828f3d02b21e8c773804d1eb608c40c384111e9e4c3c7a380a9001a100c29d83308153020404280830abe3c72006c081010a020c78e800d0156130427384d71e1e3d7416084a5040a3c1496d93830d5a3c9c32a8ef480ab0134007815902660154054808101060c1478c80e727e24c4405940e7810602043d18ee31e3e47ac5768411030d02ce0ba802901d24d741d240a9801e0c04040813301063c840268f1f0c1a3c6202ac00f02b205b2026c15908bd003e0b0817b001e0b9420293f0801f02a40b2813302b205ec026800f016e2bfc5fc8b0b01cd003e0b2813302b205ec2d6877d01661dd44828055001d02ce0b285f1009a16b43be80b3077202fc61387f527e2356417391e915c60d0c09a85c70ba6175c2ea880d194e185424e8062809b02cc042808101064f4c78e8223044201342ad8f3d1ebe47140c0c60d1eb505ee0bd8085010204cc0418f1d0446013479e8159030221e4179885282f70ea40acc16902b2004c5838159002605ec0d3c08311aa21a45f689b682f7021404187ee82b305ec0ac8083112e277450f852f261216a46ae418790e60bbc431418390b619a44134181810a060444a8799113905ee041886d10b614bc3d688268267026c0bd813302b206060428081259a045c37f87190c5d0566099816902b105ee042808310f2234428f87450f1e21344294159810a020404192cd0dfe373408b8869261221fa099c085010621b444e851f0f321d3c44a86cf02d24c2442f40fb82b203ec09941739e263da42658f5482db32c468240fb810a020404185ef02da333c07d8cd682db24642f7809b042a013454b41598c2e0214040808302664ba46678d830fd61a449fd4143810a0204041882110f6235412086a10a3d04ee40a85bf1071046e36580ef8cb20902005c00b1026006420c80ef088e254c0428083026617bc6468c9901f70dfc19e40ef8016204c07d87f10d2a03bc00c84190c36046c0a181590275046e04087cd0f62046c40e41598b5a0ecc4f081590f5634e43e04159810203f496f81c30fca1c3c33d92be828711145ff413b81021f6c3dc889302372d2495f40fb8016204c00c8419010220bc08d87bc81df006420c808101de20bc3de80fb02371f7c32b884681f7006420c8231023503be3f88019083203bc11880fb02361eaa07dc019083203bc1188081010603f412180fb0e1e1af41cc87d30237111c4a9811b02670ecc39240fb81fa4b7c2d6861b0386486c07d411b81064ba464640fb916222e43f188930a721e5a077c0ef0cea480438480fb01fe1f0a07dc8e727c220c2077c081257e060407d88e6801703bc08d8813001604cc09d87bd0276021445081dd108d050620e8018827704ec473808510620774411413b810a4a5439186cf0e3e1c0438e870925be18642d680810ee203fc33487b50f561df496687b8826722c400587c110662294a0f870f0d7a0e64427400b876604cc4198019114a220c45882cb0c3216b4040808308be0cec2298dfd112a1b343c8866925da21941758e31063a32fc3f280ff00163e62099c3b3059618642d68085010204cc391867b0d9e0504334814302b2228444092bf027638c43f1415994b60b3a0a0c1330e3a1c543848831105220bc1ff844d1c6e48640a08834828704cc38e87150e122184431885d07f2113471b921910ce0506399880c8267021494a919b1141046e077808511a6230c45a83ff023626c41d9842f065a1c8c4ee86cf0cd1046e42988b50b7e181404283ff08ae10c438e87090e2a104c4438a1f06e647bc428880d068a0cc446640ef8102204c2d6861901de046c4d888b5110e287c1d9832d0f2e11043f38897257e4834464411b823603bc30c85ad02660ecc1968797088205043ed87e306761f620a0c4430fbd04ce30c83b3065a110409985ab02821ef444782cb1142322c29488ac8283020407f92bf0cea1c24206921b027706dc4494133905e20ac418833b1051046e30c85ad0236) (ReplayFast.packedGroup 6 0x490402b86010c060f742d783191b79036601b801f1b2a02fe01b8cad00f200dc6b980cb0b5a036401a84c10b5e2eac939863915d60ce405f40d9806e3552065c0370b5e16b40654079806e16bc2d680790197141c048c4f91bc101e603c8090817f00dc2d785ad043101e603c803709be3782048c079006e024426c8de0812316bc2c485850b5a143c2744079803e01e401b8d9480f300dc02d85631bc6139c6e5806f8716031a02dccad006f088c0638079006e007c30185af0bf616b4300809100b6143c6cd8d5b1a82032c06c821b1b860e741c180bf045201bc09e81931b5204b468f40bf8982007c6cd86390c7649cc95d8bab09e235dc66d828709ce034c5dd8ded017e376c135818b2501036600f8d9b0b5e0d6c1e68147075a046466d407980f202465e28cb880f302445e28da9003e366c6db82690b5e17ec2d683211a8201e4169830d046204dc1784091806e16bc2d6850f1ab501862a28c4a806f00dc0638bc5045a16bc43891dc806f015c00f85af0c0207bc438924106c60f3405d401f844616bc2d6850f003e00dc3e38cb8803f00dc2c4858500c22f142778cb9003e4732030d1c9006e16bc2d680610a1613e465c8de11bca30ac6d44061978a00dc2d785ad1c3601841a48cb880c303545b04037845603641f8809104562f141c180d90b12161401b829f1a6e018201bc5af012208ac8ee8871178a16b465b80c7261e08dc20d83491ab6180c30083db000a36240df8d41019211dc6f381911bb60f8401b8241064a007c014805b0bf61a9c08981931b1236a40a58d1f01be04cc0ac83c104c6156c6f642198a1e3782048cbc50432031c2d785ad04360d6c1d6823b1bc20f346f28cdb0122107a11dc5af06b60eb410c80c70b5a0e2c6e78dcb083e0f3409b869b19a5086e035821b047508662d7823103de0862120c0c70b5a107c11bcdbf071a379201bc037006a3532116c24b043708b410d8ca4845b0e1c1c58ca084330864115cbc50446378210cc5af0b5a0d24118822b178a0a3c6c48d5b043208e42d9856e845703649c242238b5e16b41a441478c0617ec3008cb91a82379409f813d0326051c68f42218a8a2ee210cc5af0b5a0aaa10acad119c508162de82f5241d078e22381e283fb1a8c2b08e5281c32dec4db40438b4e17cc35e872f0f161b042dd848d008633c49e482f3058e1d6c68c8e5b01c215542a98139081e050a0f1c5f119f107863158a830f2507762d5888b0005075e0bf861b024a0ddc5a382a3023507562d0895c83a714c42928a76839f1dcc1ad874126b5070e4358016836f2cd44b240ef81de0d1a040ca8501022d6c79141b584fe0a2a0d7c3910761069e5238d431759061e2318ccd166d039607280628307140c2e384dc83033d042c084c482ff111403380b082f7188455284bc82eb321c48c8274815f25346c78a248007000c0574173800618a20b6c0031cbd058600181fc82b3000c9324143800616d209dc0030c3d005e00180168267000c312411d8a8a1e1a08dc53b00ce24ca08bc39f069e2bca07dc7330bfa2c9a077c5e308d903a66608ad681cf2a442148b3c816726046c78c3c815714bc507409981463142043cc1116ce247c5488c06810b2c6c35d86710e261c34215408381fa0ae2040ca85010e08dc844405593a226e44a78579144d013662d89b8801f186c5a19408801b026c91a400b87aa0abc0c440038006002c2dc85b71095002e00185d10ed2203c292875f0007000c00587f88007000c3f68081010600340778676801b02ac0408803257e1fc2001c00d0006026402a8a1f1186021404092950e4619ec95f89b0800701540428083001e1d3439080b30006013402a808501061f3c462400380aa204c30b800f0e9a1c0c001869501ce4a8c69a889481cf0154007874d0e4202cc39f8085085e15d42928778801f01540428083001e147c059c085118e10c445f400f810a020c38c800f0a3e073c46a400f8e32204c30b80030d2a18f469a889d001e22b204cc003010a020c04c871f0e8a147c3f4409980aa000c3f2808508621f8a006c0550006002c04c87d70fca00343e9409980aa021404c817f0ce61c642168833114a03fc63f884e8133015400580850102209c43a842d0e4619ec04c40ab80061f2a054c5a70d39026695f886e80ab015404c80850106147c3a786cf0152002c0c140a9810a020c28f87450f1e1d3c3679309109a20f204cc00b00aa000c04080830fd221a443f93090d9a19e432789b680ab204c0018695013202a402a80ab11a210fc1d98cf881570214041851f0e9a1d14381878f109a4a8c42140558156149408b80550fb502ae3f4889d02fe4a3c9514055810a020c0bf86770cf61d1402a40a98132002c43f811710d9026600580850106026443f85250a3e1d141b288268133204c22080030d2a14f467c80990b3a100405588d1117e114c2de80a881570214041851f0e7e149428d87cf0ef20bac2d48be7100e22a204cc0ab0132112c409844100061a5429e8cf9000602a604280830166118428f40999026110400186950a7a33e421e80a901560264059c7e911a206a40bf867b0e6211ba055c0830ae215dc2df811d10ad02a622080030d2a204c29e8cf9010a02a4305851b0fd223440d486dd02fd02a6220843d1026000c34a853d19f202644688453117d))))) (q (q (q (ReplayFast.packedGroup 6 0x414c697913318860c52045c00d0062111c30d891b06b62d0c630895300c60d24287823f025e1d9a018c2d9021600340188073047d00c6085800d06b6186c16c8137088e11a4118817706160d24287906d1b8a029407486810cfe4b3c95d8113246a3d34062808b007600c484b83291d3d044e6e28bb701b2095474f90970452443a085c61b088e14ec0588013024a041c0078093176e0fc42a340ef8a7a1114074402981de477420c80290262185c08993fb0216067c0be4113883205d40898355068e176c2a3814704ee05f20bad33b005205d2089c5e30832044c07791dd0216064a089c5d90bc603bc8ee8c9d022609dc5f9419f8bc6064a0bec10f032e05f20a6c14d2661065e0cb8c32832729d4031418b8a7a09920becfc5181238420bad1dd01dd05463028260803f007c0ba4053803e014a0a5c01f1a41051e00f88da827b007c6724133803e1eda096c01f190d04a600f81cc8233007c3be4113803e0eaa083c01f0681040e00f824481f3007c60140f3803e500a076c01f099903a600f940081cf007ca0940d9803e35c2065c01f0c0d02fe00f85a2815f3cb41ed401180e6246c05780130722004401192f90ed21b1c3d38a47034e074c61282f52562149411c8a708023007c044891b0a720e446438bb50b32163c2cb859b004a22bc1a28a53017e004403b81f1261e49bc4488b5d09e502fe31a83ba815f0e445a680af136d02ae2208024802f03b400b407380e6022204bc01f0016321a039c1af00e60ab4393407380e6246c006c01f088e186c29e8091001a300c04d8bb519a224640f98cb480e70e4430d8073055a246c048809725f22ae43b486b50d8e4b5c0ea409799aa06aa039c2ad136500de03186e70c81009605589ed006e009409b814100e5009601b8073004a025c1678a1f017e30b204bc921004b018c5148073059e0b2c01280c7069a00dc1d6861911921c2c38386f30e520c6c1f6809706b647b4399819f18c647047fb846b082244da04bc037004a0eb4042c3ed225d00de039803705b2018c50e8025018e0d344d78407054e271a012c025141e007c039803705b218640638097186e3ab458e8b8d1872313c4988a8b054e35ac07e811f010a4f2204bc0cb05b2111c4a9861901ce0bb406c809681cf0b642238bff0a7a026c0e7802b1e5d036600f844706262fac0048d5f03360f446364097803e111c5a38d3728120f1423380971bba1b1456240cb85b2111c4a9861902c6004c00482ed06260f12012c0cb141e01cc01b8019083a0b2c1678025030a041a065c01f006e01cc30c877d1832006420e8c11059e02fe1758226815726bc4e380ab008714b42d580428157271c51b82f30b5601cc01b81dd1802148c0fe852f03b62c9c0558013141d02ae1858aab01e605c2043c4fb018d01e615382f30c6101ce0398089147901ce51e82ad00e614c451e85a50eba0a4c4e34073946e265451e80370026246a01bc9c7019626bc0ee8079006e14b42988aa8806f02fc043807900e6106430b803702a203cc2988a6914fa05c4555407380e614c4557407980e602fc03c8617147901e605f8079012202aa03cc03713da01e406c852d146d036605f8087083205444d78a3903c2276a043c08700c5035e1a880c6819700dc4f64087945226bc043803713da251450e941f0e1e19ec0be40438086000a05fca35138e251401b80bf15b627a407f8df917a102fe4a289c7135e06a405f86b515ae16ac5bd8c3c817f1b649f740b381fe0602048c01f0415021e07c80fd12e500de01b8079947a01ce4d783910b66173c29280b2806f006401b8419018e01cc0438079143a0244548834b126102461a58b8c810f00640638037083201cc5bf8c2d125213542928c5280f3007c00c80c7006e106403985ab00f225cc5ba8921054e4f2c35986bd0d7e189c1028c07175e111429c834080f3007c01b80c704120fdc00c841900e61864043817f088a14e4a0180e711ba3664480407392ae239c5818b0f0696080c1048b1d0a622bd40bf8a56806f031c0a082cb006e01cc5818b0f0dd22c741f58b1f0a2a26da039c03700e601e4627822f18d101e60a0803700e601e416583eb145237f467986bb12fe2b5c5c74079859630e461683eb19e630ea039c5ab006e016c0948c2c80b70d2c0634037936225f45c58a1f01d23132019c3ed2205007e2d785ad003e2f141a48de4803f016c01b80330b5e16b400f8bc51c36024406b8d4a803f016c019801f0c0616bc2d6860108a24c3c65b80c708ee0f5c20f81530372022453f8da2806f00cc00f860100e6040c01b4073978600ca01bc033006e01cc0a98d5700f216bc2d68ad080e701e401b8033003e180c2d785ad0c021884067895304c2238c039821480f3016c2258541065d01d60a980ce80e700cc0a6810e80b7016c01b80731bbe00cc2d68153084501ce65d803280b700dc01986030bf612146158482806f16bc2d68512806701e401b801f0b5e16b406584c101b2016c64b8d7b1ac22f6411e92730c7200cc19c850f1b3500ce00f85af09c201cc03a8d49005e00cc09b8519022233a202dc5ad01b2032c2608079006e007c2d78601017e07bc28c823104ba00740dd805b17b235cc1338ba325b649cc3568639052a0c2c08983390431044e0398075006604dc0888c3481b3036499780370392) (ReplayFast.packedGroup 6 0x2ca008c011017e040c08980cb01ba04940d381dd0b5604c49cb80c48197069c08185ab017e032c0bb85bf0f0e151406240cb834e044c08180cb05b624540c940cb817e077203ac0ff00e902fe29280c4804347bc3778219010e031a00ed30f00420d6c29e80cb003a00ac1b040218ee60d6c29e80bf0b8e30842fa85dd003a0d8409183371a6618dc0738133004202f49f881350f02056c08640bf8b8e13a400e8122815f02bc1f6406fa28601bc73f40b9809e3e8205bc1f50e4d02867088fc500de3ed2008c0e9014214c406e8011035e033c2d48e5a814b08542414093a44a024a050c011020d022e1a9823a80f70044011406186ae0d646284011818a040c008807b05d624b40b4401180c2074c293807b05d605a4008800913d61fcc10f818e80f701ec174821300c2074c0628545048d01ee0b48011001201840e9810300f60fe44f4804302e901ee03081d300f603142d385270eb901ee030810305ce0a940b481d30b4e4804062848f056e30740ed8bf90576064a008c16902de01ec08c861d0616031403d844f00222a2406e401180c2074c062848f034a113c16a878b0f1e1e4439a871b0c661cb4216889907261a9c1a2876d002205d48eb856b0a3a0334328407b818a3bfc2a28749031d01860b480c5002601ec2a2810300c20e5c2d5877f0ef21c8439f8eb680ef0e5c0df808b1c9901d61fb840a80c3067c101818e80b3003c206404f9c1608847d1404d8276191200fc52f001e37ca002c005003e009c026817c804f106400c401f800a065a003c059061201fa002c0f50c36111c91a8009000a121406981c5000e17dc97487eb060601dc00d80a1024209f45db801f1081001e00280f5246a186c223848501a61784096400581ea48d4002861b01a20c8405b80b8800b03d40039235000a013c23b8009176e01840968009004e148c36a8075014a14e49ce80cf0222003c8ba40a58692143c0ab4075900a01d417582fb188e073c6ae8d7c80eb031417d80a5042e073a030d2e90d2207c46468c990a2e0312027c447000e11dc5fe895314be0392013c1ef009e14e4050400581ea001c23b923503fe10cc03a800517fa0392002c0f5246a001c0ff82d10012186c190829f033a1bb4096827f04f6001423b827705360854030820b004e172406280bf0a1e14e42598111019e003c8ba8c47014a08040e740bf818a13b47c5930f244a0fec1a481b5042243ba013c009053e09fc13d8147025202fc27982b50a1a07340d581cb004e12ec0438157836a4292094c009053e04b413f823d02ae04246bf81290246143c0da81ab2149055e11e8009053e09fc002939d0a7e03142578487093608845864007a46a1444069800700322edc16883f102ae0f44923812c847b021c1a48495039904e67fb813920ad08ee2d3837c847310841fa4237939a13dc4e54235810e2732063c38f018d08ce1b680c6845b0dac063422b86de031a111c369018d08861c480c6843b0e1c063421b871a031a10cc373018d08562128466804b1174012420b887200920b4c169004908262218024840b10fc01240518bde009200ec01d00a1046e2f7811a82e714b42be405d80ba05ca0e2c19b0389080e2d48b8683f314b444441bf89220e5c3df4035806a08a411981bf05f107d627f80c683af33843c341d5938603044e4416785e62712092c2a9054e0492030c16700490046008806083a7004452541cf8022088202ac01100a90136008804c815b004405641cd8022293a0dac01115a106be0088b4a8357004432641a780221cda0d2c0110f51067e0088c0e832700445b8418f8022305a0bec011129d05de0088b5882eb00445be416f80222912098c011150104960088b44822700444f1411180222862085c0111465041e008899e820700444dc40e9802227da06ec01113a1033e0088a26818b0044528407b802201ea052c0110a8a2af2049c53906ae05ba045c44f143d02262318ccd03e901ce2318ccd14c1014e2228106806311ec063401199da4b643b585a50022285c3ae4011a5b21da40088d8f148e390a008c0730022004c0184011802206ac2988ae913250046044808b00a600444d88997139227745e982f505261b245398a428023186c0498bd30021024e1c881f88023031c008850103b6320a029c08900a601cc0bf891a80a7014c052408b8116024c029c17700a5024e0458089012602964d889c9128e206c50f40938be203bc2e6408b8112022c03985f11afe246a045c5a5132e27242dc93d080a70224018800907222d34521403187222d344a6402f887a0092014c019018e18142fb82d9012e07fc0dc819b12a600a413e8120801f0d34063400d8bee17d4006800f04b64a44190400f801a003c04d82970bde17c49458a96801f17dc2f88919196900360d285f10bea0c8494592d5036a351a004c447001a02c429d80130062041c30d8125001e033c0eb8c9d06260022006c031088e00341ad8953005e0c64649402f80a60064223803112a6031c006835b005200bc049810280a7111c0188953005e0b4422381b9193a0954074402f801a0c64018800d0c36111c5a18c610116006409792351a2a47744a980c706b600a423b8111005e0074029823102ee0c2c05285e30b1a031410e8b46818b08d418580dd06262b2c276818f04da3d343b3865e814b)) (q (ReplayFast.packedGroup 6 0x4244006913f001608c401390f5003a3cdc12c803b003639fc0a4814f1fee3e9482b80df02f2497c0718649164a1984943868925b601140828ab7037a2eac15f82c307ee2b640f2401d80162edc73f82290c7200a4939804b0982013c00e8bab00890076008913f0bba14f426c84df070a0f4c079801c809f0044006913f083202dc8a1404b8a1209b48a14027804e3cdc0028011001a44fc20c8cf500aa09f413f880a804f08c400c8e7f0037002c01483ad0d350066002913f001a05240a7837116463fdc7d2905704fa254492f400d80c6002e006800b1cfd003609b933100fa01fc7d2801b016a04bc09c400ba0ae01ac09b813f16724bfc7d240098a5e14b45b54007800a001c50f89e9035211c4491872916f62892003c9ab1386001c008800513d20bcc2d586171442060c511880102e207848d4822513ae2b740488a0a800f00144f48043138500160258a1b0096001450f822f14490016008804b001a0b2c00c85e3000a009c003835b001600240878319144207d47d940078022001400c800d0bc6001c165800b001214ec04e8111021e33bc07680a08017009c025876f000a002c2a889c2804f004400c800d0bc6001c30c8d350022006400685e3000e03bc008800d03de001402582cb0016018c4c88a2103be009a025c011001a0b2c005804b01fa018a025c04b0a62013c4c380110a46006400685e3000e002c19f80cf151d013e008800d0032178c0038523022a002c292852f0a5a013c19f80ab142d013e0058b6f01564f0438786bd057a076c5cc8011001a0b2c00c85e30c3203c2025c1810015009e0fa8011003200342f18f8d0da205345ca400d801a009c0cb804b004e00340878053001601441c18fa3009e08640af404b8096286a028cb2f1f49012e0298a2f004e018c00580830f16004430c934d1001009e0088053001a002c2d58027009628ac5178943143603fc04387651a26148c2978051019e2832025c05300b2019c02c8053001a002c025885519e6252a025c05900961714029800d00161c1438787110d7a2b5c4a5845304322b5202cc0110096009c005805900b5012e008802713922714029800d0016270c4e6893b0096114c10c8b6910a9019e6798a2280b737e450f4053801616ac029852d00ce016c54a8a1a80cf004402c80530a5a019c0138a2b180a287a033c01100b2014c29693eb09ea0fac006800b021e018c03380d7140a3e848108937128e03941ad40678022018c006810f00b2186454384591ed5014e00883eb001a002c4a48a2101fe019c51f8027145a018c60284290a4610dc02989de80cf00441f584690e4d0166002800d172e002a015c44f02d100a61ad802a801b0044006861906460c7c0cd8ab4801b004430c831f064609f48fa8011001a00a41ad86190646367c015c319225d00a60088619063e0c8c006924b005247b40158ab3246a008c57b402b8022009c01180110c320bb2014c01107d6004430c8323001a367c069400d802200340148140801b004430c800d064634dc01381190b95002e02c80110016009c165806706b600ac04240598022002c04789ab135a0b2c1f58021136900ae03381170741002e008806700160d6c00c802b0bc6001c20e800511ce26a44d689ab134201640628709040a02c4085400b8022002c0878019083a001447389ad011e268408f8a5f1ed900ae008800b021e006420e800500563e84047c067152500ae008800b021e006420e800500ce0d6c1f589b5238226b410c8fa2801700444738019083a019c30c844712a600ac0dc81ff01a233e46cf93fb0346023c1c28ab30015023e8ee8d911a2a29d2015c0110032176c2f18093012a00ac047869e812b004400c841d088e297c2f1800712a6239c03386df1a2a2ac404a40938022006420e844714be178c003895311ce019c1ad809e80cf004400c861900ce112404988e7083a254c01485e3000e297c0b18097013f039c04ac0e90ecd00a6008844901a200a404f40938022019c167861905960c8c13e828f136e14940068d37053e025409e8b0701ce4ca2006c0110c32003407c40678022019c0838113136614e4593809318b1044e033810702222c4c0728123136103960728010822309c4008406780220444089806702fe2ffc4d880ab024633dc5174123845e26da089c0110222041c5898b2b19e626c4072c027088a0392088c9ab0b5226d44d689850a620fdc3b084c5000a26c2085c5a90cca2612083c1f5020e035c4d540e58022043c5ff818b01c9041e0b989aa8207327465d8da681d300444d5861901ae003c4d981631351039e0fa89b28057021c4da40078022163c9f482cb0be2001c37180e7001a00ac2a38c95043a324c4428a5281cf043c07240078022186400340e5832e2e9a015c0110b2e17dc2fc858f27d24c3c25b836700560b2c006895303de05141c9890b1b56190a06ec011041e039c2ce88aa81a70e0c1c240d192a63272005c1890016315a067c0ab0229033600885c70a061ccc6578b18817f35a407640ad929227c451f89cb18fe26ca03dce812262088489c4055817a1192008c103017e015400880ad00f6001405f80cf180a042a056c0ad0022001405f80cf02de030408540ad817e02b2065c9790149031668682e2816716a41fb85bd0c590046059801102f902ce08180cf017e) (ReplayFast.packedGroup 6 0x1124005803d000a01ac2fe85f5015e00742ad84ec803b038c2ad80dc801b03ec66f80cc800b0194022800101aa015402d8119011e0034491800b1642052c45b8199003a001407a8155176e0702006c001001600f459087f501aa0034032805500c6040c59781ad1c5e411c148803700b6046407c809713122e6c4c34037965e018c0008a7501aa01942518193043600dca3480a300c20ef2006c0b7008a000401483f700ce023c00680bc80cf002c59087f50052119422984e521f2158c8a6404580020354000806500ce327402a800b0fea064c1c1803d041e1564022807b00b6046407c813515be03b4878407b80021fd403387dd00ca021c1368235002603b47f5406780aa019c0008065029e2edc0e080d480cf2cbc0054065807600040328029145626b44a189c515ae1cac4044065807600041fb8065136227240d9894680cb000400c800b0fea2c84232845309ca2a542b090f880a32f6c4d0401d935a26cc1fb800c800b00144e58df91459001606b852d1195000602a80ef00c601540778005021e00040288f6b01ca050c00e80650072019c7d080d71395019e072835b179a3e140b580910269019608f82f300510076028805501de00140878f9f003a048c03f405180aa03bc0028196803b0014032400180aa03bc002819700aa03bc002810f00a201540778005021e3ddc1c18fa31ed602e47058a750016032447384770a6a3e9c0008411005228bc48781e904660582002c44700aa03bc4a9800b000a0154077806308ee190443e80370036115c0b4401b82ce00a2002c01d01420044091805501de006c0318c9d000a07dc43e8a7502ca05a40c29291261a115c040899280ab0154005806708ea01ec0a38b3b0219019e03380830226027487b80b5043203b64cd829100dd02d6033818e813b019c0418113070602740c790f2813b044c1c1815d227501ee005847502ed019e089807b176e027402a80e501e2019c28485910a7605ec0ba820502a24a4c65580b5042a120204ec09d1966479c03380ed0b2204ac284407b8226002c02a80e50aae01ec0ab8d9f02de02440a4407b8226002c1c1807b00aa3274072815f0a120ddc29a84b5098e09820afc0f100a9052603881352255044e071806701ca015206ac3ed0015015602a80e30292019c2fe85ff01aa43dc0058b2107da32ec057846500f6451c1e68183179a098206ac7f50015027606a8cb3176e057a02ac1a3228e067c8a586fb00aa02742328c6b03421d2c1078aef0225068e0d18a2f034b114c52041a38aae068a0c1c18f08a6060a0d1c549229505762258457040a05720cfc0550ab9066e0388a1703ad066605b89c313ae062c21a415d81ca120a00cc5a90b560062086c15d0219001e0038974817f0fb453680e50062038c0744005800a02fa056c0050159064e0028238806f001401b401183c6004207dc0fb0021063e0028d6e831700141124183800a153a0c0c005077d05fe002837482fb097c0084179850a00420bbc307002105d617b801082e70acc008416f800a10120b1c3350021057e0028c4882b700144cc415998b200420abc005262105262f58010828f353c0084145958600420a1c73300210506002896e827f0014140413d800a2a6a09dcbfd002104e65d88010826b00143734133800a198a098c753002104be0028b54825b00145a04129800a308a092cb270021048e0028420822f00143fd4115800a1cea089c0050a99044619880108217001444f410795820042082d323002103f6002928481e317b400840ef88320042076d1d1002103a62f2801081cf177c00840e58c2e0042071c5c70021034e00289bc81a300145f040cf800a2f8a062c00516ad02f600289f0816f00144f440b1800a279a055c005127902860028300813f00145ee409d800a0a8204bc00505fd02560028bde812700144fa408f8a060042042c00516a5020e002829c80fb00144f7406f800a27ca035c5e70021019e2f4801080bb00144c5405b8bba004202cc0051665014e00289d2809f0014166404d800a3632025c1fd1cb90106002852f0a4a2f1a01dc007128100e60038962805300144f5402793420bcc010c0051349007e002860f05f9007600884470c2e121400dc1a3000a35d41804019800e2552006c0d70a5a37ca005c01d003600840668383226e002c1c284b500dd002e006913f003a00840668383226e011402f800b0292053c5db80191fee3e9479b8b5f20ae43d406f8039031a099c00f8027044608b40a1401fa27e00340a48ff720ae06340a78fa5176e3cdc01c81790036012400e80cd008a002c0dd81ed0462497c3cf81fb003e28ba013c15904560172010c01d008a017c00d800d227e2f3443881ef225e47741189137070a0c9c0a4814f176e01247fb8fa51e6e415c0f980df00821e540dd804c803b004400d800d227e071c20c927724f202f4144846510150066002829d04622edc00c8f368037004400d80fb1b4a0074517808706f628c200ec011003603ec00e853b001a44fc20c801f143e290410c8021226e0d140cc401f800a007467989b513e6288c42283f71296004c00f8a14803b0044002800d227e106414e90f51ade153c679899b052227ca00dc0112122003489f841900362be400e89ad145a077c4c9401d9b4a007422588b71a0d007622991408037))) (q (q (ReplayFast.packedGroup 6 0xe5ea89ca8003000c0ed801d000e0004004852d0a6200144e5801b130d001600181db003a0004004852d000e012c011801b017900060028001003a000c0ed800d009603f400f40238b56017406d8462801b00140008023003a270c00280070002000c0ed801b009a272c21b808b1381001e0028001003a000c0ed8071001a007c4e489cd138616ec003401f83b616fc02580b7000e01f2006c0090a4a024c4e7818100f1002601d85ab0be61ebc35e846300a1001e0b4844f19960f62002c01d0b56000c0ed80050be64f1c35e84631375001600e800303b614b429280050012012c0684005800e007c2978135003a000c0ed8013000a00340c340098a5a001c09a801f003a00240428915167d00160098004800f04d4000801d0006076c0f78a55244a001c012853100e61acc00691a901c612540d881ed038e13ac2a08a590c2100962d585f3278e1af4231807318020162003c5ab0a461cbc3c58159000d007e09a800303b6007404480010b561af42f985250d6a1b6435991a9003e18442b0830f0125007e2bd85bf018a05fc318400d8d6646a4400800d19921842006c01d0b561af42f985250d6a1b642b0830f0215001e4008ce1145e06943094001800211141028447003a000c0ed8007007203dc59a806908ae2592003c01d0002001c22285ab0006076c17984630082477a003c00b02f2038c000844700761114102801d0b56000c0ed805501ee34c40db4001800e002c0bc85b10b2a163c2c980e5003a16ac00181db0002003404880f30cb6148c126851910e2007c4ac82eb16a20e9c483802e801b05e42d880ef004a009a000c1790b1e039406c80e3001a03e4438818918820004018402781ca022435991a91542184a012c1790b22045409f8025011204cc35d86bd166a1c3405480750a46326c097402582f2038c0968549022a163c072800d01f204bc0e8813c800f002c00181db000e007401280890d7a03940bc858f03de34d42d58a8f0be5009600580070142000c0bc80e3244a009c9968083041a03bc09d8107005200942ab828d02420d7405f40298016041c22380ef01ca06740524007801603bc0728029000e111c0658168800f000c005817905d600740ed80070056118c02882bc805716c407186b3235201c430840298006002c0bc80e3244a009c99681d8800f002c0bc80e30316001a013c04900ae00c200fc1790b221654071887105d207240218b2d006100764918a3b004e26dc62380188037000c29d811102620ccc0ac400d82f2163c09c400583d614ec08886470261000e00281f50036000c0068005124601c400e85bf1d5615943c3401d80e2248c00689cf139a149491040038036130400e8b07139626cc5d28002803b002c0718179001a0114a35817302c617f429c808301d20fb40be84b1007a2c9493c8e8f21c600cc01a90928037007400d800b003a038c0bc800d013e089c014401d82820034069809300e216fc00cc5250f0d0036002800d010e00b2006c00d0032014c00dc00b01c605e405b8173068a01f42688028803307d4002400d800a002c179800d093e08dc07181790a5a07544e2400d85e60014013800b026a014c02d89cf0a4a08d400e849502c6008c02882b0800b0014005801902f2164407189ab134200844da81711e9600343c58b890e6a26cc06b8ad2800b002c00c817901c6007c0158135003600b42a480530a5a016c1fb820302d231e4002405b816e0bcc4e14053817a0bcc4e5402d939a0bcc037402b8056002c00c80ef01ca00b4048805a805b002c00c802b088a007c2d581790b6203bc07288b718c900ae2d5800b003205e4071819a803f16ac005801902f2038c07780e5020a14e40cd801901ca002c0778145068a041429181790b222e2401582f3003e00e40f3893a803f0bcc00f89c2805702dc1a2852303ce02ac00fc3450a46002c07789ff0911006600c802d00a6007c2d582a70056058c5c4801300aa0bcc02080b709161de4059802880ab16ac2df80611852077402a40618b7e152450b878680ab30a408e80ce805700b400f8ba503ba024c2d5895e803f007c58387a1098626da00fc9b100a600b42df801902c6291c2ab8c471bd61e1c685802b003d014e01685bf0032014c01189b7148e028400f85451b6a1e1a029c99d0b5600b400c81dd0046017404993dd00a500b60168055010605ac847815b0a5a11cc4d04055805a013c075801919aa1d641478bcb00a900b60758019005a004c07b80558ec618cc4e786b1138100b601180d30142020c075802d00aa228c8834019803227244a38a1f136203fc56b85510d66148c2968525235202b409280951e9631d200cc03b00320184031806512ca25b4060406583ba14944a64063803202ac030c0ff00c200a46fc80d280c303fc4228c7f1389006600c895f136d016e050916280ab1514046404d801621c429e935d013604249358099009a02ea003c0b7007205c40034017837a005a027c545139d011609b800a8087015c3e24001829a000201ec153000100de0738000806303bc018402d8522261a00ec4f5046a038c0bc400d85222612005c04f0001001649d82f3015500069b48005008a019400089b1139201f406a800b008628fa005c495011e03ec29c801305c2003406681b114aa081c0164005808a038c032800101aa) (ReplayFast.packedGroup 4 0x14bc2c540058002000c0058007124613d400280010006002c003892309ea023c02789cb0a5a4eca003c137124613d415385bf05e6001c1888b6315ca12a436c86db0dae017c35a86c30de246a49e482c719e200fc0ca80df0a96005c00a840f082218b419580c6800f0bcc153813709ea30040ee852d000e003400c877b23e215846d940198a5a0bcc0de80190ac25064187868f0db21a1c35a81e5007e4f2200cc19105e616fc3088eab0f161e340b68bab0d6a1b0c22d86932792030c163400d85e61524036880100be06f43c5878d0d6a1b0c3a193c9058e00fc06f81e503861a140538a64800f14b417982a7286a485c1628b010ac21e2c3c6805f037a063435a8743279200fc06f81e503861a1493e9273024e029c5d1400380060034025800109ea26ac00c8007136500664918003001a0bcc000808f136a2004070878a801b008405b8003054e003400d8c12801b02dc2d480030b7e00342f880fd022e0064049400d8006008c11880ab016e000401b84f5003a002400680bd06a62f3c02387550e7a1af468881010ace12b40fc854b0f090036000803709ea023c32d806f001a024a00ec0210a5e0024011401b8a4a024a006cb110411002605580f90161000e00189a0800f035c8f140039246000427a8003011e00164e6837b139d)) (q (ReplayFast.packedGroup 2 0x3c1db934a800f034c2df82a7016e000c0ed8001000e02f42968c13001203f43c34009815602dc01b84f5026a17c404980090a8a10240b4400781a60a9c05b803709ea023c29d806f0a92001c1758135023603cc0498525182602ac004801100ee0822003c5490b7e02dc308878b0d6a2b5c05580130162) (q (ReplayFast.packedGroup 1 0x26da002c9ab01ae14b44d584f50af9000e4918003000200dc27a8005016e034c15385bf000e04a402e808f0a6201bc6098549015625c409a8ead0162) (ReplayFast.packedGroup 0 0x213d400180051366023c4da892306f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30243 : (runProg 6 (evenMask 217) (s30243,get4 s30243 0) p30243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h63 h64 h77 h80 h84 h90 h91 h94 h100 h103 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30243 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4150 u20 20) u84 84) u106 106),Z7258,(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5131 u20 20) u84 84) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z5698 u100 100) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z6727 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4470 u100 100),(R (R Z7485 u44 44) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5245,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2502 u80 80),Z5956,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3471,(R (R Z6844 u28 28) u44 44),Z3471,Z3471⟩⟩,⟨⟨Z460,Z4776,Z7699,Z460⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u56 Z2683 56),Z6164,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3675,Z6948,Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R Z5032 u117 117),(R Z7825 u40 40),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5474 u91 91) u107 107),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2947 57),Z6468,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3877,(R Z7079 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4231,(R Z7287 u44 44),(R u65 Z25 65)⟩,⟨Z1051,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1051,Z1051⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5734 u117 117),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3318,(R Z6760 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4555 u106 106) u107 107),(R Z7559 u40 40),(R Z296 u69 69)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5279 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2563,Z5998,Z2563,Z2563⟩,⟨Z3527,Z6863,Z3527,Z3527⟩⟩,⟨⟨Z509,(R Z4860 u106 106),(R Z7734 u28 28),Z509⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5393 u90 90) u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2744 u61 61),Z6228,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3739,Z6981,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z5510,Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z6537 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3931,(R Z7129 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4322 u91 91) u100 100),(R Z7421 u80 80),(R u1 Z44 1)⟩,⟨(R Z1100 u30 30),(R (R Z5173 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u126 Z2382 126),(R (R Z5770 u106 106) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z6794,Z3357,Z3357⟩⟩,⟨⟨Z334,(R Z4614 u107 107),(R Z7608 u44 44),Z334⟩,⟨Z1358,(R (R Z5314 u90 90) u91 91),Z1358,Z1358⟩,⟨Z2613,Z6030,Z2613,Z2613⟩,⟨Z3574,Z6883,Z3574,Z3574⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z7760 u28 28) u40 40),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z5426 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z6342 u80 80),Z2825,Z2825⟩,⟨Z3786,Z7006,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1955,(R Z5598 u106 106),Z1955,Z1955⟩,⟨(R u57 Z3032 57),Z6620,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4019,(R (R Z7163 u40 40) u44 44),Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4383 u106 106),(R Z7454 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5208 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2449 u103 103) u107 107),Z5817,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3415,(R Z6819 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z396 1),(R Z4747 u117 117),Z7654,(R u1 Z396 1)⟩,⟨Z1484,(R Z5350 u90 90),Z1484,Z1484⟩,⟨Z2651,(R Z6112 u80 80),Z2651,Z2651⟩,⟨Z3620,Z6900,Z3620,Z3620⟩⟩,⟨⟨(R u77 Z628 77),(R Z4953 u91 91),(R Z7791 u44 44),(R u77 Z628 77)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5447 u91 91) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u56 Z2882 56),Z6406,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3837,(R Z7028 u40 40),Z3837,Z3837⟩⟩,⟨⟨Z884,(R (R (R Z5111 u20 20) u84 84) u117 117),Z884,Z884⟩,⟨(R u7 Z1992 7),(R Z5639 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3116,(R Z6682 u40 40),Z3116,Z3116⟩,⟨(R Z4086 u107 107),(R Z7217 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4166 u20 20) u84 84),(R Z7268 u44 44),(R u1 Z10 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5710 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3228 63),Z6735,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z263,(R Z4490 u100 100),(R Z7512 u28 28),Z263⟩,⟨(R u71 Z1174 71),(R Z5258 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2506 u80 80),Z5964,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3491,Z6848,Z3491,Z3491⟩⟩,⟨⟨Z477,(R Z4794 u90 90),(R Z7707 u40 40),Z477⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5377 u90 90) u106 106),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6184,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3710,(R Z6961 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5059 u20 20) u84 84),(R Z7835 u40 40),(R (R Z704 u80 80) u94 94)⟩,⟨Z1822,(R (R Z5479 u91 91) u107 107),Z1822,Z1822⟩,⟨(R u121 Z2951 121),Z6486,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3881,(R Z7091 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4267 u90 90) u100 100),(R Z7399 u80 80),(R u65 Z32 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5743 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,(R Z6780 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z306 7),(R Z4567 u106 106),(R Z7578 u28 28),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z5286,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2582,Z6006,Z2582,Z2582⟩,⟨Z3545,Z6867,Z3545,Z3545⟩⟩,⟨⟨Z518,(R Z4868 u107 107),(R Z7739 u28 28),Z518⟩,⟨(R u1 Z1666 1),(R Z5401 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2780 62),(R Z6304 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,(R Z6987 u40 40),Z3759,Z3759⟩⟩,⟨⟨Z774,(R (R (R Z5077 u20 20) u84 84) u90 90),Z774,Z774⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5515,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6562 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z3974,(R Z7136 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4334 u91 91) u107 107),(R Z7436 u80 80),(R u65 Z64 65)⟩,⟨Z1106,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1106,Z1106⟩,⟨(R u126 Z2394 126),(R (R Z5779 u106 106) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z6804,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z339 7),Z4641,(R Z7614 u44 44),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2629,Z6048,Z2629,Z2629⟩,⟨Z3593,Z6888,Z3593,Z3593⟩⟩,⟨⟨Z581,(R (R Z4915 u20 20) u84 84),(R (R Z7764 u28 28) u44 44),Z581⟩,⟨Z1714,(R Z5432 u91 91),Z1714,Z1714⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6358,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3805,(R Z7011 u40 40),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1961,(R (R Z5608 u106 106) u107 107),Z1961,Z1961⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6632,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨Z4042,(R Z7168 u44 44),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4407 u117 117),(R (R Z7464 u44 44) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5214 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2454,(R Z5824 u117 117),Z2454,Z2454⟩,⟨Z3425,(R Z6825 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4753 u20 20) u84 84) u91 91),Z7665,(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1495 u94 94),(R (R Z5355 u90 90) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2660,Z6126,Z2660,Z2660⟩,⟨Z3647,(R Z6912 u40 40),Z3647,Z3647⟩⟩,⟨⟨(R u77 Z635 77),(R Z4959 u91 91),(R Z7799 u44 44),(R u77 Z635 77)⟩,⟨Z1766,(R Z5457 u91 91),Z1766,Z1766⟩,⟨(R (R u56 Z2900 56) u64 64),Z6416,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3859,Z7035,Z3859,Z3859⟩⟩,⟨⟨Z897,(R (R (R Z5117 u20 20) u84 84) u106 106),Z897,Z897⟩,⟨(R u7 Z1997 7),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3120,Z6708,Z3120,Z3120⟩,⟨(R Z4107 u117 117),(R Z7234 u44 44),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4182 u20 20) u84 84),(R Z7274 u44 44),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R (R Z5141 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2207,(R Z5717 u107 107),Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6743 u40 40),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z271,(R Z4518 u107 107),(R (R Z7526 u28 28) u40 40),Z271⟩,⟨(R u56 Z1197 56),Z5266,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2518 57),Z5978,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R Z6852 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4806 u91 91),(R Z7713 u40 40),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5383 u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2725,Z6202,Z2725,Z2725⟩,⟨Z3716,(R Z6967 u44 44),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z7846 u40 40),(R u7 Z714 7)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5484 u91 91) u117 117),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u121 Z2955 121),Z6508,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3885,Z7099,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4279 u90 90) u107 107),(R (R Z7406 u40 40) u80 80),(R u1 Z36 1)⟩,⟨Z1076,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1076,Z1076⟩,⟨(R (R Z2321 u13 13) u61 61),(R (R Z5756 u106 106) u107 107),(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨Z3333,(R Z6784 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z317 7),(R Z4591 u107 107),(R Z7590 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5292,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2589,(R Z6014 u44 44),Z2589,Z2589⟩,⟨Z3550,(R (R Z6874 u40 40) u44 44),Z3550,Z3550⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4877,(R (R Z7744 u28 28) u44 44),(R (R Z543 u91 91) u107 107)⟩,⟨(R u1 Z1675 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6321 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3764,(R Z6992 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z780,(R (R (R Z5081 u20 20) u84 84) u90 90),Z780,Z780⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5545 u106 106),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z3018,(R Z6588 u44 44),Z3018,Z3018⟩,⟨Z3983,Z7149,Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4342 u91 91),(R (R Z7444 u28 28) u80 80),(R u65 Z68 65)⟩,⟨Z1114,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1114,Z1114⟩,⟨Z2406,(R Z5791 u107 107),Z2406,Z2406⟩,⟨Z3382,Z6809,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z363 71),(R Z4659 u117 117),(R Z7625 u40 40),(R u71 Z363 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5323 u90 90) u91 91) u117 117),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2635,Z6068,Z2635,Z2635⟩,⟨Z3609,Z6892,Z3609,Z3609⟩⟩,⟨⟨Z588,(R Z4933 u117 117),(R Z7772 u44 44),Z588⟩,⟨Z1726,(R Z5436 u91 91),Z1726,Z1726⟩,⟨(R u63 Z2840 63),Z6376,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3823,(R Z7017 u40 40),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,(R Z5617 u107 107),Z1966,Z1966⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6644,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R Z4059 u90 90),(R Z7195 u80 80),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R Z4434 u107 107),(R (R Z7469 u40 40) u80 80),Z163⟩,⟨(R u7 Z1145 7),(R (R Z5218 u91 91) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5839 u117 117),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3433,Z6832,Z3433,Z3433⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z4758 u20 20) u84 84) u106 106),(R Z7688 u28 28),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1558,(R (R Z5361 u90 90) u100 100),Z1558,Z1558⟩,⟨Z2664,Z6138,Z2664,Z2664⟩,⟨Z3654,(R Z6935 u80 80),Z3654,Z3654⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z4973,(R Z7809 u40 40),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1771,(R Z5462 u91 91),Z1771,Z1771⟩,⟨(R u57 Z2933 57),Z6428,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3863,(R Z7049 u44 44),Z3863,Z3863⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5121 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R Z5673 u100 100) u107 107),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6716 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7248 u28 28),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4203,(R Z7279 u44 44),(R u65 Z19 65)⟩,⟨Z1038,(R (R Z5146 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2287,Z5725,Z2287,Z2287⟩,⟨(R u126 Z3303 126),(R Z6754 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z292,Z4530,(R Z7547 u40 40),Z292⟩,⟨Z1222,(R Z5272 u106 106),Z1222,Z1222⟩,⟨(R u121 Z2542 121),Z5988,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,(R Z6858 u40 40),Z3517,Z3517⟩⟩,⟨⟨Z496,(R (R Z4840 u100 100) u107 107),(R Z7725 u40 40),Z496⟩,⟨Z1650,(R (R Z5388 u90 90) u107 107),Z1650,Z1650⟩,⟨Z2738,Z6212,Z2738,Z2738⟩,⟨Z3733,Z6973,Z3733,Z3733⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5067 u20 20) u84 84),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1885,(R (R Z5495 u91 91) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2959 121),Z6524,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3911 u90 90),Z7115,(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4305 u90 90),(R (R Z7413 u28 28) u80 80),(R u1 Z40 1)⟩,⟨Z1083,(R (R Z5167 u20 20) u84 84),Z1083,Z1083⟩,⟨(R u77 Z2336 77),(R Z5762 u106 106),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3351,(R (R Z6788 u40 40) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z327 71),(R Z4599 u107 107),(R Z7594 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5301,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2608,Z6022,Z2608,Z2608⟩,⟨Z3568,(R Z6878 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z547,(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z7750 u28 28) u44 44),Z547⟩,⟨(R u65 Z1695 65),(R (R Z5421 u91 91) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2815 126),(R (R Z6330 u40 40) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3780,(R Z6999 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z784,(R (R (R Z5086 u20 20) u84 84) u90 90),Z784,Z784⟩,⟨Z1951,(R Z5582 u117 117),Z1951,Z1951⟩,⟨(R u57 Z3022 57),Z6600,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4007,Z7155,Z4007,Z4007⟩⟩⟩,⟨⟨⟨Z88,(R Z4362 u91 91),(R (R (R Z7449 u28 28) u44 44) u80 80),Z88⟩,⟨(R Z1123 u94 94),(R Z5201 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u63 Z2415 63),(R (R Z5798 u107 107) u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3388,(R Z6813 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z370 71),(R Z4736 u91 91),Z7630,(R u71 Z370 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5342 u90 90) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2646,Z6092,Z2646,Z2646⟩,⟨Z3615,(R Z6896 u40 40),Z3615,Z3615⟩⟩,⟨⟨(R Z595 u80 80),(R Z4947 u90 90),(R Z7778 u44 44),(R Z595 u80 80)⟩,⟨Z1757,(R Z5441 u91 91),Z1757,Z1757⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6392,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨Z3829,Z7021,Z3829,Z3829⟩⟩,⟨⟨Z859,(R (R (R Z5106 u20 20) u84 84) u107 107),Z859,Z859⟩,⟨Z1974,(R Z5628 u117 117),Z1974,Z1974⟩,⟨Z3105,Z6664,Z3105,Z3105⟩,⟨(R Z4075 u100 100),Z7207,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4443,(R (R (R Z7479 u40 40) u44 44) u80 80),(R Z189 u100 100)⟩,⟨(R u71 Z1158 71),(R Z5235 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2486,(R Z5858 u117 117),Z2486,Z2486⟩,⟨Z3456,(R Z6839 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z452,(R (R Z4762 u20 20) u84 84),(R Z7694 u28 28),Z452⟩,⟨Z1574,(R Z5367 u90 90),Z1574,Z1574⟩,⟨(R u56 Z2671 56),(R Z6149 u40 40),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3665,(R (R Z6942 u44 44) u80 80),Z3665,Z3665⟩⟩,⟨⟨Z663,(R Z5019 u106 106),(R Z7813 u44 44),Z663⟩,⟨Z1788,(R (R Z5468 u91 91) u106 106),Z1788,Z1788⟩,⟨(R u57 Z2940 57),Z6448,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3873,(R Z7074 u80 80),Z3873,Z3873⟩⟩,⟨⟨Z928,(R (R (R Z5127 u20 20) u84 84) u100 100),Z928,Z928⟩,⟨(R u57 Z2089 57),(R Z5680 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6723,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R (R Z4139 u20 20) u84 84),(R (R Z7253 u28 28) u44 44),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7261 u44 44),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5703 u100 100) u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3205 126),Z6728,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4483 u100 100),(R Z7491 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5249 u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2503 u80 80),Z5958,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3472,(R Z6845 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z461,Z4779,(R Z7700 u40 40),Z461⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5374 u90 90) u106 106),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2694,Z6168,Z2694,Z2694⟩,⟨Z3677,(R Z6949 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5043 u117 117),(R Z7827 u44 44),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5475 u91 91) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6472,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3878,(R Z7080 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4255 u90 90) u91 91),(R Z7288 u44 44),(R u65 Z26 65)⟩,⟨Z1054,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1054,Z1054⟩,⟨(R (R Z2294 u100 100) u106 106),Z5736,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3319,Z6761,Z3319,Z3319⟩⟩,⟨⟨(R Z298 u69 69),(R Z4558 u106 106),(R Z7561 u44 44),(R Z298 u69 69)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5280 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2566,Z6000,Z2566,Z2566⟩,⟨Z3530,(R Z6864 u40 40),Z3530,Z3530⟩⟩,⟨⟨Z512,(R Z4863 u106 106),(R (R Z7736 u28 28) u40 40),Z512⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5395 u90 90),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2772,Z6232,Z2772,Z2772⟩,⟨Z3741,(R Z6982 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,(R Z5511 u106 106),Z1902,Z1902⟩,⟨(R u121 Z2964 121),(R Z6538 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z3935 u106 106),(R Z7130 u28 28),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4327 u91 91),(R Z7427 u80 80),(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u126 Z2384 126),(R Z5772 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,Z6795,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z335 7),Z4623,Z7609,(R u7 Z335 7)⟩,⟨Z1361,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1361,Z1361⟩,⟨Z2619,Z6032,Z2619,Z2619⟩,⟨Z3575,Z6884,Z3575,Z3575⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z7761 u28 28) u40 40),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),(R (R Z5427 u91 91) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2826 56),(R Z6348 u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3787,Z7008,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1956,Z5600,Z1956,Z1956⟩,⟨(R u57 Z3033 57),Z6622,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4026,(R Z7164 u40 40),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4387 u107 107),(R Z7459 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R (R Z5210 u91 91) u100 100),Z1129,Z1129⟩,⟨(R (R Z2451 u103 103) u127 127),Z5818,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3417,Z6822,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z401 1),Z4749,(R Z7655 u40 40),(R u1 Z401 1)⟩,⟨(R u77 Z1485 77),(R (R Z5352 u90 90) u100 100),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2656,Z6114,Z2656,Z2656⟩,⟨Z3642,Z6905,Z3642,Z3642⟩⟩,⟨⟨(R u77 Z629 77),(R (R Z4956 u91 91) u106 106),(R Z7792 u44 44),(R u77 Z629 77)⟩,⟨(R Z1763 u106 106),(R (R (R Z5450 u91 91) u100 100) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2885 56),Z6408,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3840,(R Z7029 u40 40),Z3840,Z3840⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5113 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5643 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3117,(R Z6686 u40 40),Z3117,Z3117⟩,⟨(R Z4087 u107 107),(R Z7222 u40 40),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4170 u20 20) u84 84),Z7269,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5138 u20 20) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2161 u46 46),(R Z5712 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 Z3230 63),(R Z6738 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z268,(R Z4506 u100 100),Z7514,Z268⟩,⟨(R u71 Z1175 71),Z5261,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2507,(R Z5970 u80 80),Z2507,Z2507⟩,⟨Z3495,Z6849,Z3495,Z3495⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4795 u90 90) u117 117),(R Z7708 u44 44),(R Z487 u90 90)⟩,⟨Z1606,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1606,Z1606⟩,⟨(R (R Z2716 u84 84) u100 100),Z6188,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3712,Z6962,Z3712,Z3712⟩⟩,⟨⟨Z705,(R (R Z5060 u20 20) u84 84),(R (R Z7843 u40 40) u44 44),Z705⟩,⟨Z1828,(R Z5481 u91 91),Z1828,Z1828⟩,⟨(R u121 Z2952 121),Z6492,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3882,Z7092,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4271 u90 90),(R Z7400 u80 80),(R u65 Z33 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),(R Z5748 u117 117),(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨Z3324,(R Z6781 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z309 7),(R Z4570 u106 106),(R Z7583 u40 40),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),Z5287,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2585,Z6008,Z2585,Z2585⟩,⟨Z3546,(R Z6869 u40 40),Z3546,Z3546⟩⟩,⟨⟨Z519,(R Z4871 u107 107),(R Z7740 u28 28),Z519⟩,⟨(R u1 Z1669 1),(R Z5403 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 Z2781 62),(R Z6308 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,(R Z6988 u44 44),Z3760,Z3760⟩⟩,⟨⟨Z775,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z775,Z775⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5516,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3975,Z7145,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4335 u91 91) u107 107),(R Z7437 u80 80),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5181 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2401,(R (R Z5784 u106 106) u117 117),Z2401,Z2401⟩,⟨Z3376,Z6806,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z340 7),Z4643,(R Z7618 u40 40),(R u7 Z340 7)⟩,⟨Z1439,(R (R Z5319 u90 90) u91 91),Z1439,Z1439⟩,⟨Z2632,Z6049,Z2632,Z2632⟩,⟨Z3594,Z6889,Z3594,Z3594⟩⟩,⟨⟨Z582,(R (R Z4916 u20 20) u84 84),(R (R Z7765 u28 28) u44 44),Z582⟩,⟨Z1720,(R (R Z5433 u91 91) u106 106),Z1720,Z1720⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6368,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3806,(R Z7012 u44 44),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1962,(R Z5609 u106 106),Z1962,Z1962⟩,⟨Z3071,(R Z6634 u40 40),Z3071,Z3071⟩,⟨(R (R Z4051 u20 20) u84 84),Z7170,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4422 u100 100),(R Z7465 u80 80),Z141⟩,⟨(R u7 Z1139 7),(R Z5215 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z5826,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3427,Z6827,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4754 u20 20) u84 84),(R Z7668 u40 40),(R u65 Z421 65)⟩,⟨Z1553,(R (R Z5356 u90 90) u100 100),Z1553,Z1553⟩,⟨Z2661,Z6128,Z2661,Z2661⟩,⟨Z3649,(R Z6913 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u77 Z644 77),(R Z4961 u91 91),(R Z7804 u44 44),(R u77 Z644 77)⟩,⟨Z1767,(R Z5458 u91 91),Z1767,Z1767⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6418,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3860,(R Z7043 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z909,(R (R (R Z5118 u20 20) u84 84) u107 107),Z909,Z909⟩,⟨Z2071,(R (R (R Z5668 u100 100) u106 106) u117 117),Z2071,Z2071⟩,⟨Z3121,Z6709,Z3121,Z3121⟩,⟨(R (R Z4121 u20 20) u84 84),(R Z7238 u28 28),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4183 u20 20) u84 84),Z7275,(R u1 Z16 1)⟩,⟨Z1023,(R (R Z5142 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z2210 u44 44),(R Z5718 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6744 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z287,(R Z4519 u107 107),(R Z7534 u40 40),Z287⟩,⟨(R u56 Z1202 56),(R (R Z5268 u106 106) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2521 57),Z5980,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,Z6853,Z3503,Z3503⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4808 u91 91),(R Z7714 u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨Z1637,(R (R Z5384 u90 90) u107 107),Z1637,Z1637⟩,⟨Z2729,Z6204,Z2729,Z2729⟩,⟨Z3718,Z6968,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z7847 u40 40),(R u7 Z722 7)⟩,⟨Z1871,(R Z5486 u91 91),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z6512,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3886,Z7100,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u90 90),(R (R Z7407 u44 44) u80 80),(R u1 Z37 1)⟩,⟨Z1077,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨(R u77 Z2330 77),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3335,(R Z6785 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z319 71),(R Z4594 u107 107),(R Z7591 u28 28),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R Z5294 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2598,(R Z6016 u44 44),Z2598,Z2598⟩,⟨Z3563,(R Z6875 u40 40),Z3563,Z3563⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4879 u117 117),(R Z7745 u28 28),(R (R Z544 u91 91) u107 107)⟩,⟨(R u65 Z1689 65),(R Z5418 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2789 62),(R Z6322 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3775,(R Z6993 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z781,(R (R (R Z5082 u20 20) u84 84) u90 90),Z781,Z781⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5546 u106 106),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6592,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z3986 u90 90),Z7150,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4343 u91 91),(R (R Z7445 u28 28) u80 80),(R u65 Z69 65)⟩,⟨Z1115,(R Z5197 u90 90),Z1115,Z1115⟩,⟨(R u63 Z2407 63),(R (R Z5792 u107 107) u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3384,Z6810,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z364 71),Z4667,(R Z7627 u44 44),(R u71 Z364 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5325 u90 90) u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2642,Z6074,Z2642,Z2642⟩,⟨Z3611,Z6893,Z3611,Z3611⟩⟩,⟨⟨Z592,(R (R Z4940 u90 90) u100 100),Z7773,Z592⟩,⟨Z1729,(R Z5437 u91 91),Z1729,Z1729⟩,⟨(R u63 Z2842 63),Z6380,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3826,(R Z7018 u44 44),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5102 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1968,(R (R Z5621 u107 107) u117 117),Z1968,Z1968⟩,⟨Z3102,Z6646,Z3102,Z3102⟩,⟨(R Z4063 u91 91),(R (R Z7197 u40 40) u80 80),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4435 u107 107),(R (R Z7470 u44 44) u80 80),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5220 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2481,Z5841,Z2481,Z2481⟩,⟨Z3451,Z6833,Z3451,Z3451⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R (R Z4759 u20 20) u84 84) u107 107),(R Z7690 u28 28),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u63 Z1560 63),(R (R Z5363 u90 90) u106 106),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2665,Z6142,Z2665,Z2665⟩,⟨Z3656,(R Z6939 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5013 u106 106),(R Z7810 u40 40),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1773,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1773,Z1773⟩,⟨(R u57 Z2935 57),(R Z6430 u40 40),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3864,Z7050,Z3864,Z3864⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5122 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5675 u100 100) u107 107),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6718,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7249 u28 28),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4218 u107 107),(R (R Z7283 u40 40) u44 44),(R u65 Z21 65)⟩,⟨Z1044,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1044,Z1044⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z5727,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨(R u126 Z3306 126),Z6756,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z293,(R Z4537 u117 117),(R Z7548 u44 44),Z293⟩,⟨(R Z1229 u84 84),(R (R Z5273 u106 106) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2547 121),(R Z5990 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,(R Z6859 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z497,(R (R Z4845 u100 100) u117 117),(R Z7726 u40 40),Z497⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5390 u90 90),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2740 u61 61),(R Z6220 u44 44),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3735,Z6975,Z3735,Z3735⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5068 u20 20) u84 84),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1893,(R (R Z5499 u91 91) u117 117),Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z6526,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z3915 u91 91),Z7120,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4307 u90 90),(R Z7415 u80 80),(R u1 Z41 1)⟩,⟨Z1088,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨(R u77 Z2339 77),(R Z5763 u106 106),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3352,(R (R Z6789 u44 44) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R Z7595 u28 28),(R u71 Z328 71)⟩,⟨(R Z1312 u28 28),(R Z5303 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2610,Z6024,Z2610,Z2610⟩,⟨Z3569,(R Z6879 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z548,(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z7751 u28 28),Z548⟩,⟨(R u65 Z1698 65),(R (R Z5422 u91 91) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),(R (R Z6332 u40 40) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3782,Z7002,Z3782,Z3782⟩⟩,⟨⟨Z811,(R (R (R Z5088 u20 20) u84 84) u91 91),Z811,Z811⟩,⟨Z1952,(R (R Z5589 u100 100) u107 107),Z1952,Z1952⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6602,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4010 u106 106),Z7156,(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4371,(R (R Z7450 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5202 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u63 Z2418 63),(R Z5800 u107 107),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3390,(R Z6814 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R Z386 u80 80),(R Z4739 u100 100),(R Z7633 u28 28),(R Z386 u80 80)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),(R Z5344 u90 90),(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨Z2647,Z6094,Z2647,Z2647⟩,⟨Z3616,(R Z6897 u44 44),Z3616,Z3616⟩⟩,⟨⟨Z596,(R (R Z4948 u90 90) u117 117),Z7780,Z596⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5444 u91 91) u100 100) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6394,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3830,Z7024,Z3830,Z3830⟩⟩,⟨⟨Z864,(R (R Z5107 u20 20) u84 84),Z864,Z864⟩,⟨Z1975,Z5630,Z1975,Z1975⟩,⟨Z3107,Z6666,Z3107,Z3107⟩,⟨Z4079,(R Z7210 u40 40),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4447,(R (R Z7481 u40 40) u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1161 71),(R Z5237 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2488,(R Z5864 u117 117),Z2488,Z2488⟩,⟨Z3458,(R Z6840 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z453,(R (R Z4763 u20 20) u84 84),(R Z7695 u28 28),Z453⟩,⟨Z1581,(R Z5368 u90 90),Z1581,Z1581⟩,⟨(R u56 Z2672 56),(R Z6156 u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3668,(R Z6943 u80 80),Z3668,Z3668⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R Z5024 u107 107),Z7817,(R (R Z674 u13 13) u46 46)⟩,⟨Z1789,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1789,Z1789⟩,⟨(R u57 Z2941 57),Z6450,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3874,(R Z7075 u80 80),Z3874,Z3874⟩⟩,⟨⟨Z932,(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),Z932,Z932⟩,⟨(R u57 Z2091 57),(R (R Z5683 u100 100) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),Z6724,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7254 u28 28),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7265,(R u1 Z6 1)⟩,⟨Z943,(R (R (R Z5133 u20 20) u84 84) u100 100),Z943,Z943⟩,⟨Z2145,(R (R Z5708 u106 106) u107 107),Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6731,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4486 u100 100),(R Z7502 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5250 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2504 u80 80),Z5960,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3488,(R Z6846 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z462,(R (R Z4787 u90 90) u100 100),(R Z7701 u44 44),Z462⟩,⟨(R Z1603 u127 127),(R (R Z5375 u90 90) u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6176 u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3707,Z6953,Z3707,Z3707⟩⟩,⟨⟨(R u77 Z683 77),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z7828 u44 44),(R u77 Z683 77)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5476 u91 91) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2949 121),(R Z6476 u40 40),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3879,(R Z7085 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4259 u90 90),(R Z7289 u44 44),(R u65 Z27 65)⟩,⟨Z1060,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1060,Z1060⟩,⟨Z2295,(R Z5739 u117 117),Z2295,Z2295⟩,⟨Z3321,Z6762,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z304 7),(R Z4559 u106 106),Z7566,(R u7 Z304 7)⟩,⟨Z1235,(R (R Z5281 u107 107) u117 117),Z1235,Z1235⟩,⟨Z2576,Z6002,Z2576,Z2576⟩,⟨Z3531,(R Z6865 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z514,(R (R Z4864 u106 106) u117 117),(R (R Z7737 u28 28) u44 44),Z514⟩,⟨Z1659,(R Z5398 u90 90),Z1659,Z1659⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6296 u80 80),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3756,Z6984,Z3756,Z3756⟩⟩,⟨⟨Z770,(R (R (R Z5075 u20 20) u84 84) u90 90),Z770,Z770⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5512 u107 107),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6549 u28 28) u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z3939 u107 107),(R (R Z7132 u28 28) u40 40),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4330 u91 91) u106 106),(R Z7432 u80 80),(R u65 Z62 65)⟩,⟨Z1103,(R (R Z5176 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u126 Z2388 126),(R (R Z5775 u106 106) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z6800,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),Z4627,Z7610,(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5316 u90 90) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2620,Z6036,Z2620,Z2620⟩,⟨Z3589,(R Z6886 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z575,(R (R Z4913 u20 20) u84 84),(R (R Z7762 u28 28) u40 40),Z575⟩,⟨Z1712,(R Z5429 u91 91),Z1712,Z1712⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6352,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3801,Z7009,Z3801,Z3801⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,Z5601,Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z6624,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4030,(R Z7165 u40 40),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4391,(R Z7461 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5212 u91 91) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z5819 u117 117),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3422,Z6823,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4751 u20 20) u84 84),Z7657,(R u1 Z402 1)⟩,⟨(R u77 Z1487 77),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2657,Z6120,Z2657,Z2657⟩,⟨Z3644,Z6909,Z3644,Z3644⟩⟩,⟨⟨(R u77 Z631 77),(R (R Z4957 u91 91) u107 107),(R Z7793 u44 44),(R u77 Z631 77)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5454 u91 91) u106 106),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u56 Z2891 56),(R Z6410 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3854,(R Z7031 u44 44),Z3854,Z3854⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5648 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3118,(R Z6694 u44 44),Z3118,Z3118⟩,⟨Z4091,(R Z7223 u44 44),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4171 u20 20) u84 84),Z7270,(R u1 Z13 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5713 u106 106) u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u63 Z3231 63),Z6740,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z269,(R Z4514 u106 106),(R Z7517 u40 40),Z269⟩,⟨Z1177,Z5262,Z1177,Z1177⟩,⟨(R u57 Z2509 57),(R Z5972 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z6850,Z3498,Z3498⟩⟩,⟨⟨(R Z488 u106 106),(R Z4797 u90 90),Z7709,(R Z488 u106 106)⟩,⟨Z1614,(R (R Z5380 u90 90) u106 106),Z1614,Z1614⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6192,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3713,Z6963,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5061 u20 20) u84 84) u100 100),(R (R Z7844 u40 40) u44 44),(R u7 Z710 7)⟩,⟨Z1834,(R Z5482 u91 91),Z1834,Z1834⟩,⟨(R u121 Z2953 121),Z6500,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3883,Z7093,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4274 u90 90) u106 106),(R Z7402 u80 80),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R Z5753 u106 106) u107 107),(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,⟨Z3325,(R Z6782 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4575 u106 106) u117 117),(R Z7588 u28 28),(R u7 Z314 7)⟩,⟨(R u57 Z1250 57),(R Z5288 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2586,(R Z6010 u40 40),Z2586,Z2586⟩,⟨Z3547,(R Z6870 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4872 u107 107) u117 117),(R Z7741 u28 28),(R Z540 u91 91)⟩,⟨(R u1 Z1672 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6316 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3762,Z6989,Z3762,Z3762⟩⟩,⟨⟨Z777,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z777,Z777⟩,⟨Z1924,Z5519,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6576,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z7147 u40 40),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4338 u91 91),(R (R Z7439 u40 40) u80 80),(R u65 Z66 65)⟩,⟨Z1109,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1109,Z1109⟩,⟨Z2402,(R Z5789 u107 107),Z2402,Z2402⟩,⟨Z3378,Z6807,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z342 7),Z4651,(R (R Z7623 u40 40) u44 44),(R u7 Z342 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5321 u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2633,Z6052,Z2633,Z2633⟩,⟨Z3595,Z6890,Z3595,Z3595⟩⟩,⟨⟨Z586,(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z7766 u28 28),Z586⟩,⟨Z1723,(R (R Z5434 u91 91) u107 107),Z1723,Z1723⟩,⟨(R u63 Z2836 63),Z6370,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3808,Z7014,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,(R Z5612 u106 106),Z1963,Z1963⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6636 u40 40),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨Z4055,(R (R Z7192 u28 28) u80 80),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z156,Z4427,(R Z7466 u80 80),Z156⟩,⟨(R u7 Z1141 7),(R Z5216 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5828 u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3428,Z6830,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4756 u20 20) u84 84) u100 100),Z7671,(R u65 Z422 65)⟩,⟨Z1554,(R (R Z5357 u90 90) u100 100),Z1554,Z1554⟩,⟨Z2662,(R Z6130 u28 28),Z2662,Z2662⟩,⟨Z3651,Z6916,Z3651,Z3651⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z4962 u91 91) u117 117),Z7806,(R u77 (R Z646 u69 69) 77)⟩,⟨Z1768,(R Z5459 u91 91),Z1768,Z1768⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6420,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3861,Z7045,Z3861,Z3861⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5119 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5670 u100 100) u106 106),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z3123,Z6710,Z3123,Z3123⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7243 u40 40),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4195 u91 91),Z7276,(R u1 Z17 1)⟩,⟨Z1027,(R (R Z5143 u20 20) u84 84),Z1027,Z1027⟩,⟨(R Z2212 u44 44),(R (R Z5721 u107 107) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6745,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z288,Z4523,(R Z7541 u40 40),Z288⟩,⟨(R Z1203 u20 20),(R Z5269 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2535 121),Z5984,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6854,Z3505,Z3505⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4809 u91 91) u117 117),(R Z7718 u40 40),(R (R Z492 u90 90) u106 106)⟩,⟨Z1639,(R (R Z5385 u90 90) u107 107),Z1639,Z1639⟩,⟨Z2731,Z6206,Z2731,Z2731⟩,⟨Z3719,Z6969,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5065 u20 20) u84 84),(R Z7849 u44 44),(R u7 Z723 7)⟩,⟨Z1874,(R (R Z5490 u91 91) u117 117),Z1874,Z1874⟩,⟨(R u121 Z2957 121),(R Z6514 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3895,(R Z7102 u40 40),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4291 u90 90),(R Z7409 u80 80),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z5165 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2332,(R (R Z5759 u106 106) u107 107),Z2332,Z2332⟩,⟨Z3337,(R Z6786 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z320 71),(R Z4595 u107 107),(R (R Z7592 u28 28) u40 40),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5296,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2602,Z6018,Z2602,Z2602⟩,⟨Z3564,(R Z6876 u40 40),Z3564,Z3564⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4884,(R Z7748 u28 28),(R (R Z545 u91 91) u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z5419 u91 91) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),(R Z6324 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,(R Z6994 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z782,(R (R (R Z5083 u20 20) u84 84) u90 90),Z782,Z782⟩,⟨(R Z1949 u46 46),(R (R Z5555 u107 107) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3020 57),Z6593,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z3995,(R Z7153 u40 40),Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4350 u91 91),(R (R Z7446 u28 28) u80 80),(R u65 Z70 65)⟩,⟨Z1118,(R (R Z5198 u90 90) u106 106),Z1118,Z1118⟩,⟨(R u63 Z2411 63),(R Z5794 u107 107),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3385,Z6811,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z366 71),(R Z4679 u117 117),(R Z7628 u44 44),(R u71 Z366 71)⟩,⟨Z1447,(R Z5327 u90 90),Z1447,Z1447⟩,⟨Z2644,Z6076,Z2644,Z2644⟩,⟨Z3613,Z6894,Z3613,Z3613⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4942 u90 90) u106 106),Z7774,(R Z593 u80 80)⟩,⟨Z1732,(R Z5438 u91 91),Z1732,Z1732⟩,⟨(R u63 Z2843 63),(R Z6382 u40 40),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3827,Z7019,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1969,Z5625,Z1969,Z1969⟩,⟨Z3103,Z6652,Z3103,Z3103⟩,⟨Z4067,(R (R Z7198 u44 44) u80 80),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4439,(R Z7472 u80 80),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),Z5222,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2482,(R Z5843 u117 117),Z2482,Z2482⟩,⟨Z3454,(R Z6834 u40 40),Z3454,Z3454⟩⟩,⟨⟨Z440,(R (R Z4760 u20 20) u84 84),(R (R Z7692 u28 28) u40 40),Z440⟩,⟨(R u63 Z1566 63),(R Z5365 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2666,Z6144,Z2666,Z2666⟩,⟨Z3661,(R Z6940 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5016 u106 106),(R Z7811 u40 40),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1779,(R (R Z5465 u91 91) u106 106),Z1779,Z1779⟩,⟨(R u57 Z2936 57),Z6440,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3866,Z7051,Z3866,Z3866⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u126 Z3195 126),Z6720,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7250 u28 28),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4219 u107 107),(R Z7284 u40 40),(R u65 Z22 65)⟩,⟨Z1046,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1046,Z1046⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z5728 u117 117),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6757,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4539 u117 117),Z7555,(R Z294 u69 69)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5275 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2548 121),(R Z5992 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,Z6860,Z3521,Z3521⟩⟩,⟨⟨Z499,(R Z4849 u106 106),(R Z7727 u44 44),Z499⟩,⟨(R Z1654 u94 94),(R Z5391 u90 90),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2741 u61 61),Z6224,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3737,Z6976,Z3737,Z3737⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1894,(R (R Z5504 u91 91) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z6532,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3919,(R Z7123 u40 40),Z3919,Z3919⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4315 u91 91),(R Z7416 u80 80),(R u1 Z42 1)⟩,⟨Z1089,(R (R Z5170 u20 20) u84 84),Z1089,Z1089⟩,⟨Z2342,(R (R Z5764 u106 106) u117 117),Z2342,Z2342⟩,⟨Z3353,(R Z6790 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R Z4603 u107 107),(R Z7596 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5308 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2611,Z6028,Z2611,Z2611⟩,⟨Z3570,(R Z6880 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z551,(R (R Z4908 u20 20) u84 84),(R Z7752 u28 28),Z551⟩,⟨(R u65 Z1700 65),(R Z5423 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2818 126),(R (R Z6336 u44 44) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3783,Z7003,Z3783,Z3783⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1953,(R Z5590 u100 100),Z1953,Z1953⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6610 u40 40),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4011 u106 106),(R Z7158 u40 40),(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4375 u100 100),(R (R Z7451 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5204 u90 90) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2431,(R (R Z5803 u107 107) u117 117),Z2431,Z2431⟩,⟨Z3412,Z6816,Z3412,Z3412⟩⟩,⟨⟨Z387,Z4743,Z7636,Z387⟩,⟨(R (R (R Z1471 u13 13) u30 30) u61 61),(R Z5345 u90 90),(R (R (R Z1471 u13 13) u30 30) u61 61),(R (R (R Z1471 u13 13) u30 30) u61 61)⟩,⟨Z2648,Z6100,Z2648,Z2648⟩,⟨Z3618,Z6898,Z3618,Z3618⟩⟩,⟨⟨(R Z597 u80 80),(R Z4950 u90 90),(R (R Z7787 u40 40) u44 44),(R Z597 u80 80)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5445 u91 91) u100 100) u107 107),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6400,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,⟨Z3833,Z7025,Z3833,Z3833⟩⟩,⟨⟨Z869,(R (R Z5108 u20 20) u84 84),Z869,Z869⟩,⟨Z1976,Z5632,Z1976,Z1976⟩,⟨Z3114,Z6672,Z3114,Z3114⟩,⟨(R Z4082 u106 106),(R Z7211 u44 44),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4450,(R (R Z7483 u44 44) u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨(R u71 Z1163 71),Z5239,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2491,Z5874,Z2491,Z2491⟩,⟨Z3469,(R Z6841 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z456,(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z7696 u28 28),Z456⟩,⟨Z1582,(R (R Z5369 u90 90) u117 117),Z1582,Z1582⟩,⟨(R u56 Z2677 56),Z6160,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3670,(R Z6945 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),Z5029,Z7821,(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1791,(R (R Z5471 u91 91) u106 106),Z1791,Z1791⟩,⟨(R u57 Z2945 57),Z6452,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3875,(R (R Z7077 u40 40) u80 80),Z3875,Z3875⟩⟩,⟨⟨Z935,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z935,Z935⟩,⟨(R u57 Z2093 57),(R Z5685 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3201 126),Z6725,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R (R Z4145 u20 20) u84 84),(R Z7255 u28 28),(R (R Z4145 u20 20) u84 84),(R (R Z4145 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4162 u20 20) u84 84),(R Z7267 u40 40),(R u1 Z7 1)⟩,⟨Z956,(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),Z956,Z956⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5709 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6733 u80 80),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z247,(R Z4487 u100 100),(R Z7508 u44 44),Z247⟩,⟨(R u71 Z1172 71),(R (R Z5254 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2505 u80 80),Z5962,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3489,(R Z6847 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z467,(R Z4793 u90 90),Z7703,Z467⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5376 u90 90) u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6180,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3708,(R Z6954 u40 40),Z3708,Z3708⟩⟩,⟨⟨Z696,(R (R (R Z5058 u20 20) u84 84) u91 91),Z7832,Z696⟩,⟨Z1821,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1821,Z1821⟩,⟨(R u121 Z2950 121),Z6484,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3880,(R Z7090 u40 40),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4263 u90 90),(R Z7398 u80 80),(R u65 Z31 65)⟩,⟨(R Z1070 u69 69),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2306,Z5741,Z2306,Z2306⟩,⟨Z3322,(R Z6779 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z305 7),(R Z4566 u106 106),(R Z7568 u28 28),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),Z5285,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2581,Z6004,Z2581,Z2581⟩,⟨Z3534,Z6866,Z3534,Z3534⟩⟩,⟨⟨Z515,(R Z4866 u106 106),(R Z7738 u28 28),Z515⟩,⟨(R u1 Z1663 1),(R (R Z5399 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2777 62),(R Z6300 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3758,Z6986,Z3758,Z3758⟩⟩,⟨⟨Z771,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z771,Z771⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5513,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6552 u28 28) u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z3967,(R Z7134 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4331 u91 91) u106 106),(R (R Z7434 u28 28) u80 80),(R u65 Z63 65)⟩,⟨Z1105,(R (R Z5178 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u126 Z2390 126),(R Z5777 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,(R Z6802 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),(R Z4635 u117 117),(R Z7613 u40 40),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5317 u90 90) u91 91) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2623,(R Z6044 u80 80),Z2623,Z2623⟩,⟨Z3591,Z6887,Z3591,Z3591⟩⟩,⟨⟨Z576,(R (R Z4914 u20 20) u84 84),(R (R Z7763 u28 28) u44 44),Z576⟩,⟨Z1713,(R (R Z5431 u91 91) u100 100),Z1713,Z1713⟩,⟨(R u56 Z2828 56),Z6356,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3803,Z7010,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1960,(R Z5604 u117 117),Z1960,Z1960⟩,⟨(R u121 Z3046 121),Z6628,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4034 u117 117),(R Z7167 u44 44),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4399,(R (R Z7463 u40 40) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5213 u91 91) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z5821,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3424,(R Z6824 u40 40),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7663 u44 44),(R u65 Z415 65)⟩,⟨(R u77 Z1490 77),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2658,Z6124,Z2658,Z2658⟩,⟨Z3645,Z6911,Z3645,Z3645⟩⟩,⟨⟨(R u77 Z632 77),(R Z4958 u91 91),(R Z7798 u40 40),(R u77 Z632 77)⟩,⟨Z1765,(R Z5456 u91 91),Z1765,Z1765⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6412 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3858,(R Z7032 u44 44),Z3858,Z3858⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5116 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5661 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3119,Z6702,Z3119,Z3119⟩,⟨Z4095,(R Z7233 u40 40),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7273 u40 40),(R u1 Z14 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5140 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2202,(R Z5715 u106 106),Z2202,Z2202⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6741,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z270,(R Z4515 u106 106),Z7520,Z270⟩,⟨Z1182,(R Z5264 u117 117),Z1182,Z1182⟩,⟨(R u57 Z2512 57),Z5976,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,(R Z6851 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4804 u91 91) u107 107),Z7710,(R (R Z489 u90 90) u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5382 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6200,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3715,Z6965,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5062 u20 20) u84 84),(R (R Z7845 u40 40) u44 44),(R u7 Z713 7)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5483 u91 91),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u121 Z2954 121),Z6502,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3884,(R Z7097 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4275 u90 90) u106 106),(R Z7404 u80 80),Z35⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R Z5754 u106 106) u107 107),(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3326,(R (R Z6783 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z316 7),(R Z4590 u107 107),(R Z7589 u28 28),(R u7 Z316 7)⟩,⟨(R u57 Z1251 57),Z5290,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2587,(R Z6012 u40 40),Z2587,Z2587⟩,⟨Z3548,Z6872,Z3548,Z3548⟩⟩,⟨⟨(R Z541 u107 107),Z4876,(R (R Z7743 u28 28) u40 40),(R Z541 u107 107)⟩,⟨(R u1 Z1674 1),(R (R Z5408 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6318 u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3763,Z6990,Z3763,Z3763⟩⟩,⟨⟨Z779,(R (R (R Z5080 u20 20) u84 84) u90 90),Z779,Z779⟩,⟨Z1931,(R Z5543 u106 106),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6580,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z3979 u20 20) u84 84),(R Z7148 u44 44),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4339 u91 91),(R Z7442 u80 80),(R u65 Z67 65)⟩,⟨Z1112,(R (R Z5185 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u63 Z2404 63),(R Z5790 u107 107),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3380,(R Z6808 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z361 71),Z4654,(R Z7624 u40 40),(R u71 Z361 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5322 u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2634,Z6056,Z2634,Z2634⟩,⟨Z3596,(R Z6891 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z587,(R (R Z4919 u20 20) u84 84),Z7769,Z587⟩,⟨Z1724,(R Z5435 u91 91),Z1724,Z1724⟩,⟨(R u63 Z2839 63),Z6372,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3809,Z7016,Z3809,Z3809⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,(R (R Z5613 u106 106) u117 117),Z1965,Z1965⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6638 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R Z4058 u90 90),(R Z7194 u80 80),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4431 u106 106),(R Z7468 u80 80),(R Z162 u20 20)⟩,⟨(R u7 Z1143 7),(R Z5217 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5833 u117 117),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3430,Z6831,Z3430,Z3430⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4757 u20 20) u84 84),(R Z7680 u40 40),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u63 Z1557 63),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2663,Z6136,Z2663,Z2663⟩,⟨Z3653,(R Z6933 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z4966,(R (R Z7808 u40 40) u44 44),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1770,(R (R Z5460 u91 91) u117 117),Z1770,Z1770⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6424,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3862,(R Z7048 u40 40),Z3862,Z3862⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5120 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5672 u100 100) u107 107),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6713,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7244 u44 44),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4199,(R Z7278 u40 40),(R u1 Z18 1)⟩,⟨Z1032,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1032,Z1032⟩,⟨(R Z2213 u44 44),(R Z5723 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3302 126),Z6746,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z291,Z4527,Z7544,Z291⟩,⟨Z1210,(R Z5271 u106 106),Z1210,Z1210⟩,⟨(R u121 Z2541 121),Z5986,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,Z6857,Z3506,Z3506⟩⟩,⟨⟨Z493,Z4821,(R (R Z7723 u40 40) u44 44),Z493⟩,⟨Z1641,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1641,Z1641⟩,⟨Z2735,Z6208,Z2735,Z2735⟩,⟨Z3722,(R Z6972 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5066 u20 20) u84 84),(R Z7850 u44 44),(R u7 Z725 7)⟩,⟨Z1879,(R Z5492 u91 91),Z1879,Z1879⟩,⟨(R u121 Z2958 121),(R Z6520 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7103 u44 44),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4294 u90 90),(R Z7412 u80 80),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5166 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u77 Z2334 77),(R Z5761 u106 106),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3341,(R Z6787 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z321 71),(R Z4598 u107 107),(R (R Z7593 u28 28) u44 44),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5299 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2607,Z6020,Z2607,Z2607⟩,⟨Z3566,(R Z6877 u40 40),Z3566,Z3566⟩⟩,⟨⟨Z546,(R (R Z4904 u20 20) u84 84),(R (R Z7749 u28 28) u40 40),Z546⟩,⟨(R u65 Z1694 65),(R Z5420 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2792 62),(R Z6328 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3778,(R (R Z6996 u28 28) u40 40),Z3778,Z3778⟩⟩,⟨⟨Z783,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z783,Z783⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5577 u117 117),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z3021 57),Z6594,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4002 u100 100),(R Z7154 u44 44),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4355 u91 91) u117 117),(R (R (R Z7448 u28 28) u40 40) u80 80),(R u65 Z71 65)⟩,⟨Z1121,(R Z5200 u90 90),Z1121,Z1121⟩,⟨(R u63 Z2413 63),(R Z5796 u107 107),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3386,Z6812,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4733 u20 20) u84 84),(R Z7629 u44 44),(R u71 Z367 71)⟩,⟨Z1458,(R Z5341 u90 90),Z1458,Z1458⟩,⟨Z2645,Z6080,Z2645,Z2645⟩,⟨Z3614,Z6895,Z3614,Z3614⟩⟩,⟨⟨(R Z594 u80 80),(R Z4944 u90 90),(R Z7777 u40 40),(R Z594 u80 80)⟩,⟨Z1744,(R (R Z5439 u91 91) u117 117),Z1744,Z1744⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6386 u44 44),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3828,Z7020,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1971,Z5627,Z1971,Z1971⟩,⟨Z3104,(R Z6660 u44 44),Z3104,Z3104⟩,⟨Z4071,(R Z7200 u80 80),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4442,(R (R Z7474 u40 40) u80 80),(R Z188 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5231 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2485,(R Z5848 u117 117),Z2485,Z2485⟩,⟨Z3455,(R Z6835 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z450,(R (R Z4761 u20 20) u84 84),(R (R Z7693 u28 28) u44 44),Z450⟩,⟨(R u63 Z1571 63),(R Z5366 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u56 Z2667 56),Z6148,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3663,(R (R Z6941 u40 40) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z652,(R (R Z5017 u106 106) u117 117),(R Z7812 u44 44),Z652⟩,⟨Z1787,(R (R Z5466 u91 91) u106 106),Z1787,Z1787⟩,⟨(R u57 Z2939 57),Z6442,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3868,(R (R Z7072 u28 28) u80 80),Z3868,Z3868⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5125 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R (R Z5678 u100 100) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z6721 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4135 u20 20) u84 84),(R (R Z7252 u28 28) u40 40),(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4227,(R Z7285 u40 40),(R u65 Z23 65)⟩,⟨Z1049,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1049,Z1049⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),Z5730,(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3317,(R Z6759 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4554 u106 106) u107 107),(R Z7558 u40 40),(R Z295 u69 69)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5277 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2560,Z5996,Z2560,Z2560⟩,⟨Z3524,Z6861,Z3524,Z3524⟩⟩,⟨⟨Z503,Z4851,(R Z7729 u44 44),Z503⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5392 u90 90),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2743 u61 61),Z6226,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3738,Z6979,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5071 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1895,(R Z5509 u100 100),Z1895,Z1895⟩,⟨(R u121 Z2962 121),(R Z6536 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3923,(R Z7128 u28 28),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4319 u91 91),(R (R Z7418 u40 40) u80 80),(R u1 Z43 1)⟩,⟨(R Z1098 u30 30),(R (R Z5172 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u126 Z2377 126),(R Z5766 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R Z6791 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R Z4607 u107 107) u117 117),(R Z7607 u40 40),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1355,(R (R Z5313 u90 90) u91 91),Z1355,Z1355⟩,⟨Z2612,Z6029,Z2612,Z2612⟩,⟨Z3572,Z6881,Z3572,Z3572⟩⟩,⟨⟨Z557,(R (R (R Z4909 u20 20) u84 84) u100 100),(R (R (R Z7759 u28 28) u40 40) u44 44),Z557⟩,⟨(R u65 Z1701 65),(R Z5425 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6340 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3784,(R Z7005 u44 44),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1954,(R (R Z5594 u100 100) u117 117),Z1954,Z1954⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6614 u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4014 u107 107),Z7160,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4379,(R (R Z7452 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5206 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R Z5812 u107 107) u117 117),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3413,Z6818,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z389 1),Z4746,(R Z7645 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R Z5348 u90 90) u117 117),(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨Z2649,Z6104,Z2649,Z2649⟩,⟨Z3619,Z6899,Z3619,Z3619⟩⟩,⟨⟨(R Z598 u80 80),(R Z4952 u91 91),(R Z7788 u40 40),(R Z598 u80 80)⟩,⟨(R Z1761 u100 100),(R (R Z5446 u91 91) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6404,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z3835,Z7026,Z3835,Z3835⟩⟩,⟨⟨Z882,(R (R Z5109 u20 20) u84 84),Z882,Z882⟩,⟨(R u7 Z1990 7),(R Z5634 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3115,(R (R Z6674 u40 40) u44 44),Z3115,Z3115⟩,⟨(R Z4083 u106 106),Z7213,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4455 u117 117),(R (R Z7484 u44 44) u80 80),(R (R Z192 u84 84) u100 100)⟩,⟨(R u71 Z1165 71),(R Z5243 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2497,Z5954,Z2497,Z2497⟩,⟨Z3470,(R (R Z6843 u28 28) u40 40),Z3470,Z3470⟩⟩,⟨⟨Z459,(R (R Z4766 u20 20) u84 84),Z7698,Z459⟩,⟨(R Z1600 u91 91),(R Z5371 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u56 Z2678 56),Z6162,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3671,Z6946,Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),Z5031,(R (R Z7823 u40 40) u44 44),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5473 u91 91) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2946 57),Z6460,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3876,(R (R Z7078 u44 44) u80 80),Z3876,Z3876⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5130 u20 20) u84 84) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5696 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3202 126),(R Z6726 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨(R (R Z4147 u20 20) u84 84),(R Z7256 u28 28),(R (R Z4147 u20 20) u84 84),(R (R Z4147 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30243 ok30243)
