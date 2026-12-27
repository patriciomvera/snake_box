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
private def s36165 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 8781541968785162420236) (lf 90117)) (node (lf 87046201075363972919820304) (lf 83569997955096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979639883) (lf 136347495776308) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 1130525562327777302) (lf 2023651) (lf 2023651))) (node (node (lf 10268844169) (lf 13690830855) (lf 1071975468637208598) (lf 10268844169)) (node (lf 26941055131661) (lf 1026906484061798428) (lf 26941055131661) (lf 26941055131661)) (node (lf 136904298930329) (lf 8486484160886587736122) (lf 136904298930329) (lf 136904298930329)) (node (lf 210014103650366) (lf 138002669289510) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3422773267) (lf 9060401206) (lf 855785096081817648) (lf 3422773267)) (node (lf 102266595197074) (lf 704596) (lf 102266595197074) (lf 102266595197074)) (node (lf 6778806339) (lf 125351439925332) (lf 6778806339) (lf 6778806339)) (node (lf 3227943) (lf 134704134668358) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 9060565078) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1116987273641623596) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 1130534357481406472) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359063) (lf 999917873659625480) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335429) (lf 83572212531224) (lf 7453178241490100633620) (lf 1335429)) (node (lf 15235080355) (lf 10469851164) (lf 15235080355) (lf 15235080355)) (node (lf 1495254455082893324) (lf 1035933474257109046) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007269) (lf 1103509462390210586) (lf 2007269) (lf 2007269))) (node (node (lf 112709673787525) (lf 1138794) (lf 8191246166121964421146) (lf 112709673787525)) (node (lf 792728653582860428) (lf 442420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9224371956933029675210) (lf 1026926274868330560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 1130525563669954602) (lf 3449251) (lf 3449251))) (node (node (lf 46732801187861) (lf 102263910219834) (lf 114362766786634) (lf 46732801187861)) (node (lf 136352328261784) (lf 14630600794) (lf 136352328261784) (lf 136352328261784)) (node (lf 107598678076773038304280612) (lf 8412724223781565628506) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 16846094544) (lf 3309873) (lf 3309873))) (node (node (lf 120409073868947) (lf 125351439925259) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042021381) (lf 1026915280154820652) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315497005) (lf 138002669076492) (lf 7315497005) (lf 7315497005)) (node (lf 3539297) (lf 972858892767887372) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483101701) (lf 85765396856843) (lf 891813891221798932) (lf 2483101701)) (node (lf 125355399856260) (lf 981870486713974812) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 119852807929910) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 16443441184) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647199) (lf 1026915282369413164) (lf 127555697704992) (lf 647199)) (node (lf 11879702699) (lf 704566) (lf 11879702699) (lf 11879702699)) (node (lf 6510338127) (lf 1035940071327039564) (lf 6510338127) (lf 6510338127)) (node (lf 3211535) (lf 1130534360165761072) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 1008911876090232843) (lf 1071978771064406110) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 981879282806980652) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 16845283360) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 936825697433911304) (lf 3522875) (lf 3522875))) (node (node (lf 86322065875085) (lf 10201251864) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 981886979388424244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 138001058529300) (lf 7449960527) (lf 7449960527)) (node (lf 3375473) (lf 8781343810401557757964) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 85769020735499) (lf 972870988067061782) (lf 13221666949)) (node (lf 58827831877675) (lf 918820093004709916) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586579) (lf 136347495776310) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 134704134389796) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 119852807651339) (lf 891813892429758502) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 112163071557696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 193520556818464) (lf 9150611993433217990732) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277083) (lf 134704134602814) (lf 3277083) (lf 3277083))) (node (node (lf 84122774184073) (lf 123151745449991) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015844126878) (lf 837764095804915756) (lf 105015844126878) (lf 105015844126878)) (node (lf 7047274597) (lf 1130496974085505032) (lf 7047274597) (lf 7047274597)) (node (lf 3227975) (lf 8781397851398063046664) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 83568655515672) (lf 6375596055) (lf 6375596055)) (node (lf 14564237449) (lf 7114227764) (lf 14564237449) (lf 14564237449)) (node (lf 974965) (lf 1130493676490096662) (lf 974965) (lf 974965)) (node (lf 3539321) (lf 8191120057635816423436) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286727) (lf 10201653272) (lf 8781559983183671934988) (lf 286727)) (node (lf 2617548835) (lf 8486511163792654336024) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 102260353220662) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 1130493676758532122) (lf 2056403) (lf 2056403))) (node (node (lf 221195) (lf 1106004) (lf 855768595756744730) (lf 221195)) (node (lf 11068532859376786292748) (lf 11543167020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232909905995) (lf 1035930175990972474) (lf 52232909905995) (lf 52232909905995)) (node (lf 141303889002688) (lf 1103509463195516966) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013707411) (lf 123154362794038) (lf 8191210149419573297200) (lf 12013707411)) (node (lf 1387172460461588500) (lf 15435874388) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181459523) (lf 1008926169741606998) (lf 7181459523) (lf 7181459523)) (node (lf 3162411) (lf 1103509465343000646) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 1008926169741606923) (lf 50031738740763) (lf 50031738740763)) (node (lf 5570650179) (lf 94565114232876) (lf 5570650179) (lf 5570650179)) (node (lf 13355938164705535279146) (lf 1130485979237498892) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359067) (lf 5682263784414951669772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 981868290710913048) (lf 101165002129428) (lf 1335431)) (node (lf 1351717) (lf 8043555121041219354652) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 1008918473160097846) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 137999715434528) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093893) (lf 94567060111404) (lf 882795691481792544) (lf 112710479093893)) (node (lf 1062946280693858444) (lf 688180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101305051) (lf 8412697187890150195264) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 134702523875376) (lf 3383707) (lf 3383707))) (node (node (lf 86321931657349) (lf 1008908580441292858) (lf 130855843856494) (lf 86321931657349)) (node (lf 34638576050203) (lf 15033253984) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474179749) (lf 1026940568922259546) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 134706148016238) (lf 3473717) (lf 3473717))) (node (node (lf 8043618171440365453450) (lf 6346382606463792283672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 102258474139700) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307430383788) (lf 1130534357749841932) (lf 130307430383788) (lf 130307430383788)) (node (lf 3457381) (lf 5682272791614206427148) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 837755301926486044) (lf 7453367392674450538516) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 85769020948508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 136347495612470) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 138004682096672) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187975) (lf 9328574516) (lf 127557308317728) (lf 1187975)) (node (lf 11745452199) (lf 15435874358) (lf 11745452199) (lf 11745452199)) (node (lf 6376087583) (lf 1008918473160179788) (lf 6376087583) (lf 6376087583)) (node (lf 3326223) (lf 138002266783818) (lf 3326223) (lf 3326223))) (node (node (lf 711652314142883974) (lf 112155823800331) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356211759) (lf 837764092583657516) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407277777063) (lf 138001460928574) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 7231799291609604079624) (lf 3350935) (lf 3350935))) (node (node (lf 120956816408716) (lf 126454038577176) (lf 120956816408716) (lf 120956816408716)) (node (lf 15637995717) (lf 105560230330420) (lf 15637995717) (lf 15637995717)) (node (lf 1958118) (lf 134704134258708) (lf 1958118) (lf 1958118)) (node (lf 3482023) (lf 882782497342226444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 11543863340) (lf 114361558548502) (lf 319495)) (node (lf 90068884532267570048622602) (lf 85769021194268) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 46734814781461) (lf 8043645209526441345082) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105565) (lf 1130534359360454692) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 126452897726516) (lf 999900283486847014) (lf 9731940489)) (node (lf 105564995961004) (lf 123158187999296) (lf 105564995961004) (lf 105564995961004)) (node (lf 141302345490641) (lf 119852807929940) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490077) (lf 1044939575007182910) (lf 3490077) (lf 3490077))) (node (node (lf 119307280507017) (lf 125351037141003) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926223028256) (lf 864785693569187884) (lf 175926223028256) (lf 175926223028256)) (node (lf 1621361843598311524) (lf 138001058430984) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195211) (lf 114361558433800) (lf 3195211) (lf 3195211))) (node (node (lf 14966579355) (lf 83569997692952) (lf 14966579355) (lf 14966579355)) (node (lf 15638077577) (lf 125351037157428) (lf 15638077577) (lf 15638077577)) (node (lf 974931) (lf 1103478675795738646) (lf 974931) (lf 974931)) (node (lf 3391869) (lf 882806691430170636) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548875) (lf 83572212269080) (lf 6272568606372032331796) (lf 548875)) (node (lf 6644097059) (lf 10469425180) (lf 6644097059) (lf 6644097059)) (node (lf 112163810721930) (lf 102261695397942) (lf 112163810721930) (lf 112163810721930)) (node (lf 1728691) (lf 138001058578458) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 14630871130) (lf 936839992293244954) (lf 1269899)) (node (lf 130304007577771) (lf 11543412780) (lf 130304007577771) (lf 130304007577771)) (node (lf 1558297154224275530) (lf 8412634137495366893632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3219847) (lf 1103478677137915946) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 136348502523958) (lf 1071975470382039088) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 15033172054) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 1117012562409111638) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 134704134701130) (lf 3375405) (lf 3375405))) (node (node (lf 85232590957989897477251082) (lf 119856096428122) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 8486484153190006341676) (lf 13624729795) (lf 13624729795)) (node (lf 7315742821) (lf 1130494775330652172) (lf 7315742821) (lf 7315742821)) (node (lf 3490139) (lf 6272559594774731063308) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 1008889885857349643) (lf 1071938082556870676) (lf 1597579)) (node (lf 55528894275589) (lf 85767544537116) (lf 55528894275589) (lf 55528894275589)) (node (lf 121510062301325) (lf 1117004865827602486) (lf 121510062301325) (lf 121510062301325)) (node (lf 974903) (lf 16443179040) (lf 974903) (lf 974903))) (node (node (lf 7526974222789667537028) (lf 837764092583575563) (lf 118758396182560) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 15301640244) (lf 4228259887) (lf 4228259887)) (node (lf 15101304989) (lf 8412724209487914467392) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 1130514568956166192) (lf 3260681) (lf 3260681))) (node (node (lf 83572884127876) (lf 918839882200645643) (lf 999917877283504190) (lf 83572884127876)) (node (lf 1414164371814563866) (lf 136354743648356) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003074083391570215076) (lf 1026943867457142880) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408183) (lf 134706148081774) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236557) (lf 8412417942723020161048) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 5771804724) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960527) (lf 137998641659924) (lf 7449960527) (lf 7449960527)) (node (lf 3228009) (lf 8781325796003048243212) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9463472261) (lf 85771235786780) (lf 1044953870738718740) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 8043618171436002656284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085556881) (lf 119853881704502) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445854497302812360888) (lf 1130500274499485732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1433739) (lf 105562444922932) (lf 972870989006585892) (lf 1433739)) (node (lf 16040452263) (lf 112162668904506) (lf 16040452263) (lf 16040452263)) (node (lf 15034212570) (lf 8265123241897275113548) (lf 15034212570) (lf 15034212570)) (node (lf 3227927) (lf 16846094520) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 981896878281670732) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228309039) (lf 981879282806997036) (lf 4228309039) (lf 4228309039)) (node (lf 135805189808295) (lf 1130480481410842632) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473729) (lf 882780298318970888) (lf 3473729) (lf 3473729))) (node (node (lf 2214846491) (lf 774702704428941336) (lf 2214846491) (lf 2214846491)) (node (lf 14027382921) (lf 1008918473160097844) (lf 14027382921) (lf 14027382921)) (node (lf 7449976881) (lf 1103509461987557396) (lf 7449976881) (lf 7449976881)) (node (lf 3506547) (lf 7453223273088327909388) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1368199) (lf 1105974) (lf 1071957876451164182) (lf 1368199)) (node (lf 102816082649251) (lf 85769021210652) (lf 102816082649251) (lf 102816082649251)) (node (lf 1531287650685190164) (lf 9150449853951027707962) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1153058959936815324) (lf 134702523793446) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 14026940553) (lf 136347495333899) (lf 999917875672891430) (lf 14026940553)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 1013431976714764496) (lf 136347495612500) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244321) (lf 1130534361105285182) (lf 3244321) (lf 3244321))) (node (node (lf 119309428007061) (lf 136348770959444) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197744817) (lf 8412634126500250615852) (lf 141300197744817) (lf 141300197744817)) (node (lf 16712016101) (lf 1130512367248523272) (lf 16712016101) (lf 16712016101)) (node (lf 3457357) (lf 7305793433487435923464) (lf 3457357) (lf 3457357))) (node (node (lf 999903581552459926) (lf 918817892505059352) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044949476048404616) (lf 1008926169741606964) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 679987) (lf 1103486372377247766) (lf 679987) (lf 679987)) (node (lf 3506557) (lf 1071957875780075532) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774700399067160) (lf 6125012668180596998164) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 119857237147676) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 105558888153142) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 1130514567479771162) (lf 958565) (lf 958565))) (node (node (lf 42334217805837) (lf 15436144742) (lf 936845489851465754) (lf 42334217805837)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765570287405265141786) (lf 981890277923520576) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3285391) (lf 1130512369530224682) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122323) (lf 102260219002891) (lf 999903583229689918) (lf 46732801122323)) (node (lf 12886417560) (lf 16643981398) (lf 12886417560) (lf 12886417560)) (node (lf 57731139264581) (lf 125351439925334) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178801) (lf 1130525565817438282) (lf 3178801) (lf 3178801))) (node (node (lf 102814874558611) (lf 123154631311456) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 8486511174787770613804) (lf 1613893) (lf 1613893)) (node (lf 893005) (lf 1130507969470382092) (lf 893005) (lf 893005)) (node (lf 3408225) (lf 7231790286609372577804) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 10469212171) (lf 972867689397911572) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 837755296490635292) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707800064226900869260) (lf 125351037141046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130791) (lf 138001997414432) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 981879282806915079) (lf 1044931877552914464) (lf 253969)) (node (lf 7449468971) (lf 12482723894) (lf 7449468971) (lf 7449468971)) (node (lf 6510338139) (lf 1035933474525855808) (lf 6510338139) (lf 6510338139)) (node (lf 3244301) (lf 138003206242352) (lf 3244301) (lf 3244301))) (node (node (lf 47830433718291) (lf 105562445103168) (lf 8560289158177139441734) (lf 47830433718291)) (node (lf 1126004372998078634) (lf 94561624293420) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 61029942616135) (lf 1117018059967381604) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391803) (lf 1071984262515638376) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305635348) (lf 10200973336) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12027664488512300269574) (lf 7113982004) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909391) (lf 1130496974890811412) (lf 909391) (lf 909391)) (node (lf 3457387) (lf 7010456379322219577356) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 981870486713761803) (lf 118757322391574) (lf 10000375941)) (node (lf 126455515504774) (lf 8043645193033766928412) (lf 126455515504774) (lf 126455515504774)) (node (lf 5839167571) (lf 1117015860944044086) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 1103489671851704356) (lf 2056411) (lf 2056411))) (node (node (lf 783713206245867654) (lf 9060401204) (lf 828755801064947750) (lf 783713206245867654)) (node (lf 4362477615) (lf 123157785346106) (lf 4362477615) (lf 4362477615)) (node (lf 14967062686) (lf 9150566957436944203852) (lf 14967062686) (lf 14967062686)) (node (lf 3408153) (lf 138004682702958) (lf 3408153) (lf 3408153))) (node (node (lf 18143619768329) (lf 9060401236) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935583406) (lf 94565113970732) (lf 105565935583406) (lf 105565935583406)) (node (lf 9076843046387410583718) (lf 137997836353544) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 828753600028393480) (lf 3178821) (lf 3178821))) (node (node (lf 2080595991) (lf 1035911484024455192) (lf 2080595991) (lf 2080595991)) (node (lf 14564335813) (lf 119852807913524) (lf 14564335813) (lf 14564335813)) (node (lf 1657385143260479536) (lf 1130488178931875862) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3424633) (lf 8191102043237306908684) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9739988966106397196292) (lf 12483387450) (lf 118761215672342) (lf 9739988966106397196292)) (node (lf 837764100167843978) (lf 9150566931048665137180) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12618104422856248672278) (lf 1035930175722389562) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7449862207) (lf 1103490771497566246) (lf 7449862207) (lf 7449862207))) (node (node (lf 1543675923) (lf 112155286749191) (lf 7453340383171314171946) (lf 1543675923)) (node (lf 3691405347) (lf 123158993305676) (lf 3691405347) (lf 3691405347)) (node (lf 1153045214430691536) (lf 119853881704532) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227941) (lf 1103509465208782916) (lf 3227941) (lf 3227941))) (node (node (lf 972878684850667668) (lf 123151745466379) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922744) (lf 1008900880974118956) (lf 140750441922744) (lf 140750441922744)) (node (lf 59930565173323) (lf 134704671031304) (lf 59930565173323) (lf 59930565173323)) (node (lf 3424597) (lf 8781541966586139164680) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293657) (lf 1116976278525345816) (lf 53330676293657) (lf 53330676293657)) (node (lf 50033081294923) (lf 1117012562409111604) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 134704134275094) (lf 2007267) (lf 2007267)) (node (lf 3408255) (lf 7453367388276404027404) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 83571943604235) (lf 972888579582279692) (lf 155653)) (node (lf 87046201075363972919787536) (lf 8265123213309972791320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979607107) (lf 864793387331960886) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 1103509462121775126) (lf 2023635) (lf 2023635))) (node (node (lf 684626317392527492) (lf 13691314252) (lf 747682203089240090) (lf 684626317392527492)) (node (lf 24741897609229) (lf 1035913683316555804) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711884953) (lf 981886980462428218) (lf 16711884953) (lf 16711884953)) (node (lf 17249018081) (lf 134704671277094) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570256915) (lf 5771804683) (lf 114361558761520) (lf 5570256915)) (node (lf 1387172460461703204) (lf 14630469716) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6778806307) (lf 1117018059967332436) (lf 6778806307) (lf 6778806307)) (node (lf 3260711) (lf 138002669551686) (lf 3260711) (lf 3260711))) (node (node (lf 32437539397651) (lf 7114244107) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033730115) (lf 981879282807259180) (lf 5033730115) (lf 5033730115)) (node (lf 58830516477995) (lf 666609718516678668) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408215) (lf 1044953869933412360) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597573) (lf 83571944112152) (lf 972862191839690772) (lf 1597573)) (node (lf 12013887651) (lf 136349911810076) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 105560230330422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023543) (lf 1130531060154433562) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 16644104312) (lf 1044949473094860826) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 12482723892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9224371956933029675162) (lf 105560230510656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 1103509463463952426) (lf 3482023) (lf 3482023))) (node (node (lf 46732801122309) (lf 981886982408585274) (lf 14497218744) (lf 46732801122309)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 1008926170412744794) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 138003609157726) (lf 3375413) (lf 3375413))) (node (node (lf 6862900449933387776138) (lf 1117019159478976519) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11953940561512599404548) (lf 9150611975841031946284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676941) (lf 134704671064076) (lf 15906676941) (lf 15906676941)) (node (lf 3375461) (lf 8191020978444014092300) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 85771235524636) (lf 114361558532116) (lf 4630585349)) (node (lf 1026915284114751620) (lf 1008892084880850972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 125351037157430) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161204) (lf 16846094368) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 647215) (lf 94567328989228) (lf 130854232637472) (lf 647215)) (node (lf 11879702695) (lf 14630469686) (lf 11879702695) (lf 11879702695)) (node (lf 6510338079) (lf 112157300260940) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 134702926594110) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279848181766) (lf 1026926274868150283) (lf 8781695136252470034526) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 1026915279751774252) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 137999850315814) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244351) (lf 828743704423596040) (lf 3244351) (lf 3244351))) (node (node (lf 121506572181645) (lf 119856968712216) (lf 121506572181645) (lf 121506572181645)) (node (lf 126457193447558) (lf 105558753935412) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449960495) (lf 1130507970007253012) (lf 7449960495) (lf 7449960495)) (node (lf 3408241) (lf 765688905285763084) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 972874286601994262) (lf 13221798021)) (node (lf 58827831894059) (lf 981870486714220572) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 7527136375461634375738) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 134704671260708) (lf 2056413) (lf 2056413))) (node (node (lf 2214731785) (lf 119856096297012) (lf 909828290939273254) (lf 2214731785)) (node (lf 106114751783085) (lf 12885590080) (lf 106114751783085) (lf 106114751783085)) (node (lf 23623114784) (lf 1035940071595622476) (lf 23623114784) (lf 23623114784)) (node (lf 3375389) (lf 138002669486142) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462613) (lf 123154362794068) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 1103478674856214536) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260743) (lf 855785093397463048) (lf 3260743) (lf 3260743))) (node (node (lf 6375858207) (lf 981868287690719256) (lf 6375858207) (lf 6375858207)) (node (lf 15637979273) (lf 136347495596084) (lf 15637979273) (lf 15637979273)) (node (lf 958563) (lf 1103473178237517846) (lf 958563) (lf 958563)) (node (lf 3187075) (lf 8781415867995595816972) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548871) (lf 10200743947) (lf 1044953870201847820) (lf 548871)) (node (lf 2885984291) (lf 1116976278525526040) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 981886979388424246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 1130494776270176282) (lf 2056371) (lf 2056371))) (node (node (lf 352267) (lf 688139) (lf 909811792090497050) (lf 352267)) (node (lf 11068532857727317475340) (lf 102266124582956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909905947) (lf 1116994970223198266) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 1130531060959739942) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 123151745204235) (lf 8560145030894435418160) (lf 14161191059)) (node (lf 34638307680279) (lf 868436) (lf 34638307680279) (lf 34638307680279)) (node (lf 15504023779) (lf 1026940568519524438) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 1130531063107223622) (lf 3195179) (lf 3195179))) (node (node (lf 50031738707987) (lf 1026940568519524363) (lf 50031738707987) (lf 50031738707987)) (node (lf 6644392003) (lf 1116987273641639980) (lf 6644392003) (lf 6644392003)) (node (lf 13355929156955920744490) (lf 1130488178260787212) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391835) (lf 666609712812425228) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 981868287690473483) (lf 855765297221861396) (lf 1597575)) (node (lf 29140078338083) (lf 774704904928591900) (lf 29140078338083) (lf 29140078338083)) (node (lf 112713566560397) (lf 1026932871938015286) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 137999849668640) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552835717) (lf 94567328546860) (lf 118758261948448) (lf 112711552835717)) (node (lf 1433647) (lf 704564) (lf 1433647) (lf 1433647)) (node (lf 14832853197) (lf 8486484164185122619456) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 1130507971886301232) (lf 3178761) (lf 3178761))) (node (node (lf 702645114753925252) (lf 1035930177937129530) (lf 122060287705182) (lf 702645114753925252)) (node (lf 32439015923739) (lf 136354475212896) (lf 32439015923739) (lf 32439015923739)) (node (lf 9003074085041039229124) (lf 9150612001129799385178) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506485) (lf 138004682899566) (lf 3506485) (lf 3506485))) (node (node (lf 8043618172539877081226) (lf 702645108377616408) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369609413) (lf 105557411676212) (lf 15369609413) (lf 15369609413)) (node (lf 1957999) (lf 1103464382010146836) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 6272568601973985820684) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 864776894657298443) (lf 936856484565254164) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 7084387479601361141788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 1008926169741606966) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185273) (lf 1130494776941264932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302673) (lf 102258474123275) (lf 122060286967840) (lf 1302673)) (node (lf 12819226795) (lf 868406) (lf 12819226795) (lf 12819226795)) (node (lf 6376054863) (lf 1026932871938097228) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 16443375800) (lf 3277077) (lf 3277077))) (node (node (lf 711652314142883974) (lf 112159514853452) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592311) (lf 864785690750533676) (lf 4362592311) (lf 4362592311)) (node (lf 128108608413863) (lf 138002266234954) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375425) (lf 972859992011096072) (lf 3375425) (lf 3375425))) (node (node (lf 990878240020267148) (lf 10201415704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277897) (lf 1116998268757737524) (lf 13356277897) (lf 13356277897)) (node (lf 1958062) (lf 134704671129620) (lf 1958062) (lf 1958062)) (node (lf 3359091) (lf 909804095509102604) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1105972) (lf 118759605059606) (lf 581639)) (node (lf 90068884532267569981440010) (lf 1116978477548601372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531287650685304900) (lf 8412580091001303466042) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007277) (lf 1130496976098770982) (lf 2007277) (lf 2007277))) (node (node (lf 11879456909) (lf 9329000500) (lf 1044936279760633894) (lf 11879456909)) (node (lf 97318457409680) (lf 125357211287616) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709890961617) (lf 123151745466452) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522845) (lf 1103509464806129726) (lf 3522845) (lf 3522845))) (node (node (lf 119309428007063) (lf 9060565076) (lf 119309428007063) (lf 119309428007063)) (node (lf 175926222913568) (lf 9150449846254446313516) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904835916005) (lf 1130507969201946632) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260747) (lf 118759604944904) (lf 3260747) (lf 3260747))) (node (node (lf 12819095703) (lf 837753099212242968) (lf 12819095703) (lf 12819095703)) (node (lf 15638143113) (lf 126450683002932) (lf 15638143113) (lf 15638143113)) (node (lf 974899) (lf 1130500273559961622) (lf 974899) (lf 974899)) (node (lf 3416479) (lf 114361558466572) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 83571943850008) (lf 828744804740546580) (lf 286739)) (node (lf 3422904355) (lf 105563585773596) (lf 3422904355) (lf 3422904355)) (node (lf 119860459298954) (lf 1116994970222805046) (lf 119860459298954) (lf 119860459298954)) (node (lf 9224480056518695862450) (lf 1130507970409906202) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1400971) (lf 15033491552) (lf 8191102050933888303130) (lf 1400971)) (node (lf 95119232770189) (lf 11543429164) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224275482) (lf 8486421113790339317824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 1130500274902138922) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 864793387331960843) (lf 8781650074967428808752) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 15301640278) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 1026943867054456918) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 138002669584458) (lf 3391789) (lf 3391789))) (node (node (lf 85232590957989897410068490) (lf 1035951068658057312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 981879283881033772) (lf 14161633475) (lf 14161633475)) (node (lf 7315742797) (lf 1130496974353940492) (lf 7315742797) (lf 7315742797)) (node (lf 3539291) (lf 6493920523659648335884) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 1008889888743620632) (lf 828752501322055700) (lf 1335443)) (node (lf 10773132750418740527108) (lf 1026906483658752028) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130306155323533) (lf 5772050486) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798679) (lf 16845832224) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046280383705464964) (lf 864785690750451723) (lf 882798990016725024) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 15435874356) (lf 7449485359) (lf 7449485359)) (node (lf 14832738461) (lf 8486511185782886891584) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 134704134488112) (lf 3293449) (lf 3293449))) (node (node (lf 85771907383428) (lf 105558753935371) (lf 1044953873557291070) (lf 85771907383428)) (node (lf 1414162721943142426) (lf 15435907174) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074085041038983332) (lf 9150612004428334268512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424567) (lf 1103509466953613406) (lf 3424567) (lf 3424567))) (node (node (lf 15944730714125) (lf 8486204919017992585240) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 119852807667764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960495) (lf 1103472078591655956) (lf 7449960495) (lf 7449960495)) (node (lf 3359083) (lf 6125012663782550487052) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000343173) (lf 85770967367708) (lf 8781650059574266019860) (lf 10000343173)) (node (lf 95668720124038) (lf 8412553052910864777244) (lf 95668720124038) (lf 95668720124038)) (node (lf 15101206673) (lf 1117012562409111606) (lf 15101206673) (lf 15101206673)) (node (lf 9445854497302812229816) (lf 134702523777060) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302663) (lf 112159514787892) (lf 828759099465662500) (lf 1302663)) (node (lf 16040583343) (lf 12482936890) (lf 16040583343) (lf 16040583343)) (node (lf 123160269373598) (lf 8412697194487219961932) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277079) (lf 134705074077790) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 1008918473160097803) (lf 1253401) (lf 1253401)) (node (lf 96111964126363120197550110) (lf 1008900880973873196) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870068535266394310) (lf 1130484879457419272) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506497) (lf 118756382867464) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 8486276976612030644248) (lf 2214846487) (lf 2214846487)) (node (lf 15638143175) (lf 1026932871938015284) (lf 15638143175) (lf 15638143175)) (node (lf 7449944113) (lf 1130531059751780372) (lf 7449944113) (lf 7449944113)) (node (lf 3252619) (lf 828753600296828940) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 442379) (lf 972885281718435862) (lf 1630343)) (node (lf 6862972516324592599178) (lf 8412697168098940895260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232641470487) (lf 8043699252721969889338) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986864223) (lf 138001058676774) (lf 7986864223) (lf 7986864223))) (node (node (lf 14027202705) (lf 102258474139659) (lf 8560289140584953397286) (lf 14027202705)) (node (lf 3691421747) (lf 13690896460) (lf 3691421747) (lf 3691421747)) (node (lf 1153045214564942040) (lf 1008926169741606996) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277089) (lf 134704134651972) (lf 3277089) (lf 3277089))) (node (node (lf 119309428007049) (lf 119855827861590) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197695665) (lf 918828889097732140) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080093924) (lf 1130514566271811592) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490125) (lf 7453367386077380771848) (lf 3490125) (lf 3490125))) (node (node (lf 35736342732825) (lf 1026904284635758616) (lf 35736342732825) (lf 35736342732825)) (node (lf 1044953874094915720) (lf 1026940568519524404) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13651122103079349665842) (lf 1130507970141470742) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3539325) (lf 7305766414088694906892) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 864774700667502616) (lf 6272586620770541846548) (lf 1106053)) (node (lf 12013838499) (lf 123155772080156) (lf 12013838499) (lf 12013838499)) (node (lf 59928551710789) (lf 981890277923356726) (lf 59928551710789) (lf 59928551710789)) (node (lf 958549) (lf 138002669191194) (lf 958549) (lf 958549))) (node (node (lf 80999653353768227677749252) (lf 15435874315) (lf 114361558581274) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 126455380754476) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610245066955) (lf 105560230494272) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 1130514568553513002) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 102263910203450) (lf 1044939579503476798) (lf 29139004497941)) (node (lf 16644571321) (lf 123159932829786) (lf 16644571321) (lf 16644571321)) (node (lf 59930162520133) (lf 1117018059967332438) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211569) (lf 1103509465611436106) (lf 3211569) (lf 3211569))) (node (node (lf 120407060603027) (lf 1117015860944044039) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412128323) (lf 1008900881645305900) (lf 46734412128323) (lf 46734412128323)) (node (lf 892973) (lf 1130512367516958732) (lf 892973) (lf 892973)) (node (lf 3440993) (lf 7305577262904345001996) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 10470121500) (lf 828753600833699860) (lf 1089541)) (node (lf 94569074278532) (lf 864776894657511452) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898132620) (lf 126450682986550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16645021926) (lf 138002265882656) (lf 16645021926) (lf 16645021926))) (node (node (lf 385041) (lf 981879286095626284) (lf 107764488110112) (lf 385041)) (node (lf 4228243495) (lf 12885426230) (lf 4228243495) (lf 4228243495)) (node (lf 53332690034719) (lf 1116998268758081600) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260685) (lf 1130525564072607792) (lf 3260685) (lf 3260685))) (node (node (lf 47832447000599) (lf 981890277923356679) (lf 8781650087062056714310) (lf 47832447000599)) (node (lf 1126004372998078618) (lf 918828887084269612) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029942616103) (lf 1117019159479009382) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440955) (lf 1103512766159634536) (lf 3440955) (lf 3440955))) (node (node (lf 1279039888305635340) (lf 105563317338136) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027736546106338197510) (lf 136347495350324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909359) (lf 1103478675661520916) (lf 909359) (lf 909359)) (node (lf 3506539) (lf 7453178237092054122508) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074117765) (lf 1008892084880637963) (lf 972867689532129302) (lf 11074117765)) (node (lf 1035923583015338118) (lf 864776897476165660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 125351439925302) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 1130511269615927332) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 5771788299) (lf 828759099599880230) (lf 1187857)) (node (lf 4362477613) (lf 126456320278586) (lf 4362477613) (lf 4362477613)) (node (lf 1843297) (lf 1008918473831350348) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 1130511271360757822) (lf 3162395) (lf 3162395))) (node (node (lf 18143619751945) (lf 5772050443) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935583390) (lf 1116987273641377836) (lf 105565935583390) (lf 105565935583390)) (node (lf 9076870068535266164902) (lf 1103472077786349576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 7305658325498614562824) (lf 3195205) (lf 3195205))) (node (node (lf 4228112411) (lf 83569997676568) (lf 4228112411) (lf 4228112411)) (node (lf 15638077637) (lf 123151745450036) (lf 15638077637) (lf 15638077637)) (node (lf 202317522370608) (lf 134700240994326) (lf 202317522370608) (lf 202317522370608)) (node (lf 3449251) (lf 7010528436916257636364) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188959098322862084) (lf 12886007872) (lf 1044949472826425366) (lf 1188959098322862084)) (node (lf 837765199679471754) (lf 8486511165991677591580) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12618104419007622332438) (lf 102261695627322) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 210014640652382) (lf 1130512369261789222) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1812111379) (lf 112155286749195) (lf 8191210146121038413866) (lf 1812111379)) (node (lf 3691405331) (lf 125358016593996) (lf 3691405331) (lf 3691405331)) (node (lf 1859683) (lf 1117012562409111636) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 1130531062973005892) (lf 3309861) (lf 3309861))) (node (node (lf 7969822186296669536392) (lf 123154631229526) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750441922736) (lf 1026915279752036396) (lf 140750441922736) (lf 140750441922736)) (node (lf 59930564976683) (lf 138003205914632) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473749) (lf 8560199052099731406856) (lf 3473749) (lf 3473749))) (node (node (lf 87045020344130017658339344) (lf 981868287690981400) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829174317131) (lf 123152416636980) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 138002669158422) (lf 2007251) (lf 2007251)) (node (lf 3441023) (lf 8560172032700990390284) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 702645106632753163) (lf 8191264172823892541452) (lf 286725)) (node (lf 87046201075363972785569808) (lf 8412697165899917639704) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99739700883462732043010058) (lf 918836583665713206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 1130534358420930582) (lf 2023603) (lf 2023603))) (node (node (lf 1138699) (lf 13690830859) (lf 765696601867157530) (lf 1138699)) (node (lf 26941055082509) (lf 1116978477548781596) (lf 26941055082509) (lf 26941055082509)) (node (lf 136354476007576) (lf 1008908578226700346) (lf 136354476007576) (lf 136354476007576)) (node (lf 17249018049) (lf 138003206160422) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659219) (lf 9328836662) (lf 118759605272624) (lf 10134659219)) (node (lf 1387172460461703188) (lf 15033172052) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181492323) (lf 126450951569492) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 134704671539270) (lf 3309863) (lf 3309863))) (node (node (lf 50029725442067) (lf 136348502523990) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 1026915279752052780) (lf 5033746499) (lf 5033746499)) (node (lf 13355938164705535475786) (lf 1103463281961631756) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424599) (lf 8781695088973470040072) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138823) (lf 83568655269899) (lf 8781343814799604269076) (lf 1138823)) (node (lf 15235113123) (lf 774704901304713244) (lf 15235113123) (lf 15235113123)) (node (lf 1495254455082844172) (lf 1116998268757737526) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 991351) (lf 1130534358689366042) (lf 991351) (lf 991351))) (node (node (lf 112710479126669) (lf 16643981323) (lf 1071971070859132954) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 12885426228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9224371956933029609626) (lf 1116998268757917760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 1130534359763107882) (lf 3514795) (lf 3514795))) (node (node (lf 83417800140907063963435012) (lf 981886982677020730) (lf 122059750834270) (lf 83417800140907063963435012)) (node (lf 34638576115755) (lf 125359358771296) (lf 34638576115755) (lf 34638576115755)) (node (lf 107598678076773038304034852) (lf 9150593986731289870426) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391797) (lf 134705745363048) (lf 3391797) (lf 3391797))) (node (node (lf 8043492070650799079562) (lf 136348770959466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940565910645915652) (lf 1035922479409578028) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676909) (lf 1130525561656688652) (lf 15906676909) (lf 15906676909)) (node (lf 3391845) (lf 8559955859918876213260) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 85765531074571) (lf 118759605043220) (lf 1409392645)) (node (lf 125355869642884) (lf 1026906483658768412) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 126450683002934) (lf 7449731147) (lf 7449731147)) (node (lf 141303956300009) (lf 138003608223776) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 1044942872669356064) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 15033172022) (lf 12819243183) (lf 12819243183)) (node (lf 6376087639) (lf 1117004865827668044) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 138001461477438) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 105560230330375) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 94565113954348) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214782563847118798886) (lf 138000118751274) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277119) (lf 972858892499451912) (lf 3277119) (lf 3277119))) (node (node (lf 86321998758028) (lf 123155503644696) (lf 86321998758028) (lf 86321998758028)) (node (lf 14027382981) (lf 105558888153140) (lf 14027382981) (lf 14027382981)) (node (lf 7449927759) (lf 1130512368053829652) (lf 7449927759) (lf 7449927759)) (node (lf 3441009) (lf 101164465258508) (lf 3441009) (lf 3441009)))) (node (node (node (lf 73735) (lf 11543830572) (lf 882806692101259286) (lf 73735)) (node (lf 90067113590792198824411146) (lf 1026906483659014172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 864793388674187322) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 1130525563267301412) (lf 2105589) (lf 2105589))) (node (node (lf 3288473609) (lf 123154362794036) (lf 114361558679590) (lf 3288473609)) (node (lf 106114751766673) (lf 12885606464) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025212113) (lf 9150621000632472748108) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440925) (lf 138003206357054) (lf 3440925) (lf 3440925))) (node (node (lf 119307280507029) (lf 123151745449995) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738356162593) (lf 864785692227010604) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032807) (lf 1130500272620437512) (lf 8121032807) (lf 8121032807)) (node (lf 3293511) (lf 882806691161735176) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 1008889885857595416) (lf 10671579287) (lf 10671579287)) (node (lf 15638143185) (lf 119852807929908) (lf 15638143185) (lf 15638143185)) (node (lf 958547) (lf 1130494776001740822) (lf 958547) (lf 958547)) (node (lf 3219847) (lf 7453277316283856453644) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 10201686040) (lf 8781650055176219508748) (lf 155659)) (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1026922976333217846) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 1130496975293464602) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 1138772) (lf 118757590827034) (lf 614411)) (node (lf 97318390292645) (lf 105564659515436) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909840411) (lf 918839882737614912) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 1103512761730449446) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 126452897726518) (lf 972886382974910512) (lf 10403111059)) (node (lf 34638307581975) (lf 16643981396) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 1035947767908483158) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 1103512763877933126) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 119853881704455) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 8265123224305089069100) (lf 13356277955) (lf 13356277955)) (node (lf 1941613) (lf 137998104789004) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 6051198665889813790732) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 981868290979348504) (lf 909808493555613716) (lf 1204363)) (node (lf 29140078338053) (lf 837755296490618908) (lf 29140078338053) (lf 29140078338053)) (node (lf 130305886871693) (lf 1035940071326974006) (lf 130305886871693) (lf 130305886871693)) (node (lf 974951) (lf 138000118136864) (lf 974951) (lf 974951))) (node (node (lf 112711552966797) (lf 94561624227851) (lf 1044925280483049504) (lf 112711552966797)) (node (lf 3288719403) (lf 14630469684) (lf 3288719403) (lf 3288719403)) (node (lf 14832853149) (lf 981890278997311552) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1130511270421233712) (lf 3211529) (lf 3211529))) (node (node (lf 702645114753925252) (lf 102261695397899) (lf 127557845844072) (lf 702645114753925252)) (node (lf 1414164371814629418) (lf 126459138850916) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003074085041039229092) (lf 1035947768177016922) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522869) (lf 134705074339934) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 6862891440528599253016) (lf 1286173) (lf 1286173)) (node (lf 13758931077) (lf 112155286749236) (lf 13758931077) (lf 13758931077)) (node (lf 7449960551) (lf 1130485979774369812) (lf 7449960551) (lf 7449960551)) (node (lf 3539301) (lf 7453160222693544607756) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 918820090991050763) (lf 972885281584218132) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 7527109337371195686940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101206733) (lf 1026940568519524406) (lf 15101206733) (lf 15101206733)) (node (lf 136904835801273) (lf 1130496975964553252) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433745) (lf 102263909990452) (lf 127557845188640) (lf 1433745)) (node (lf 16040452267) (lf 16643981366) (lf 16040452267) (lf 16040452267)) (node (lf 6376054815) (lf 112157300277324) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 16846028984) (lf 3162391) (lf 3162391))) (node (node (lf 83573018345606) (lf 112159246434380) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638576148527) (lf 918828887084285996) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941351) (lf 138003608412254) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408193) (lf 7231817306008113594376) (lf 3408193) (lf 3408193))) (node (node (lf 120956816359564) (lf 136349643374616) (lf 120956816359564) (lf 120956816359564)) (node (lf 14564335815) (lf 112155823800372) (lf 14564335815) (lf 14564335815)) (node (lf 16040902830) (lf 138003206012948) (lf 16040902830) (lf 16040902830)) (node (lf 3391859) (lf 118756651302924) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 425995) (lf 999900282413105174) (lf 1122439)) (node (lf 102816082665643) (lf 1008892084881113116) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531287650685304852) (lf 8486367067296275890234) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007261) (lf 1103478676869480486) (lf 2007261) (lf 2007261))) (node (node (lf 14026940557) (lf 136347495333895) (lf 1071957877524906022) (lf 14026940557)) (node (lf 105564995960976) (lf 126456722931776) (lf 105564995960976) (lf 105564995960976)) (node (lf 141302345441489) (lf 126450683002964) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178785) (lf 1130531062570352702) (lf 3178785) (lf 3178785))) (node (node (lf 101715094446217) (lf 7114227723) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691389105) (lf 918828887621337132) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257893) (lf 1103489669972656136) (lf 15638257893) (lf 15638257893)) (node (lf 3342667) (lf 1044936277747367944) (lf 3342667) (lf 3342667))) (node (node (lf 14966579351) (lf 8486340027006813945880) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874766020804) (lf 7114244148) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 811091) (lf 134702523662358) (lf 811091) (lf 811091)) (node (lf 3441021) (lf 118759604977676) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548883) (lf 837753097467133963) (lf 972859992816402452) (lf 548883)) (node (lf 6644129827) (lf 10469670940) (lf 6644129827) (lf 6644129827)) (node (lf 981896882577490058) (lf 918839882200645686) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007157) (lf 1130511268944838682) (lf 2007157) (lf 2007157))) (node (node (lf 1663115) (lf 15301927012) (lf 936842191316533274) (lf 1663115)) (node (lf 130303739125925) (lf 119858310889516) (lf 130303739125925) (lf 130303739125925)) (node (lf 1558297154224209946) (lf 918839884214009920) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3252619) (lf 138001058709546) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 864793392365174842) (lf 891817192172601406) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 15435874390) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1035953273856082082) (lf 123152416637014) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457325) (lf 134704671572042) (lf 3457325) (lf 3457325))) (node (node (lf 102815008792731) (lf 123154362876000) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 9150566939844758159404) (lf 15235375299) (lf 15235375299)) (node (lf 7315742765) (lf 1130500272888872972) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 828743704692031500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 1035911486239457304) (lf 7453223277486374420500) (lf 1597587)) (node (lf 10773348923200854310916) (lf 1035913683047710748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854109071898132676) (lf 119852807913526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798647) (lf 138001460477984) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980976582794) (lf 94567328809004) (lf 1044928579017981984) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 868404) (lf 3154468903) (lf 3154468903)) (node (lf 1826911) (lf 1008911876761583680) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 138002669371440) (lf 3178765) (lf 3178765))) (node (node (lf 85772108734596) (lf 105562445086784) (lf 1044953873959944260) (lf 85772108734596)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 1035951066711900256) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 1130531064717836382) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 9150287705672744402968) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 125351036895284) (lf 1630279) (lf 1630279)) (node (lf 909415) (lf 1130493676355878932) (lf 909415) (lf 909415)) (node (lf 3391851) (lf 6272586616372495335436) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074084997) (lf 85767678558219) (lf 693636808134836246) (lf 11074084997)) (node (lf 1035923583015338118) (lf 837755299711893532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123159329734800) (lf 1035951066443415606) (lf 123159329734800) (lf 123159329734800)) (node (lf 9187586568371679461560) (lf 138001058660388) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1433735) (lf 5637570571) (lf 8560081973902582349860) (lf 1433735)) (node (lf 8781505959783715651750) (lf 12482953274) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123160269373598) (lf 8486484170782192386124) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293463) (lf 138003608961118) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768341) (lf 112157300195335) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405487) (lf 1026915279751790636) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870068535266394278) (lf 1130485978969063432) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 1044909887320227848) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 837753097467363352) (lf 4228128799) (lf 4228128799)) (node (lf 14564253833) (lf 112157300195380) (lf 14564253833) (lf 14564253833)) (node (lf 7315726385) (lf 1103512760522489876) (lf 7315726385) (lf 7315726385)) (node (lf 3375481) (lf 7010510422517748121612) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 1138742) (lf 972886381230080022) (lf 1122313)) (node (lf 783720904639398026) (lf 8486484144393913319452) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232641372183) (lf 918836585679126586) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986864191) (lf 1130507971215212582) (lf 7986864191) (lf 7986864191))) (node (node (lf 936845489248239752) (lf 102263909990454) (lf 8781650069469870669862) (lf 936845489248239752)) (node (lf 3959857203) (lf 13690912844) (lf 3959857203) (lf 3959857203)) (node (lf 1153045214564942032) (lf 1026940568519524436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 134704671522884) (lf 3178789) (lf 3178789))) (node (node (lf 828746454143238280) (lf 119852807929867) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624272048) (lf 9150503889449974857772) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030211084363) (lf 134704134160392) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375445) (lf 8560172030501967134728) (lf 3375445) (lf 3375445))) (node (node (lf 53328528777241) (lf 1035911484024717336) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044953874766020744) (lf 1035947767908483124) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 2023669) (lf 1130512368188047382) (lf 2023669) (lf 2023669)) (node (lf 3359103) (lf 7453340366678639755276) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 918817891967762443) (lf 828747003763834900) (lf 1138821)) (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1008911876090232886) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 138003206062106) (lf 958517) (lf 958517))) (node (node (lf 81000833945388945089052676) (lf 15436177510) (lf 7305766421785276301338) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 11543593004) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610245001371) (lf 1116998268757901376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 138002669322282) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 102263641784378) (lf 1071961177267748926) (lf 46731190542357)) (node (lf 136352328261784) (lf 125358956118106) (lf 136352328261784) (lf 136352328261784)) (node (lf 57731139018789) (lf 126450951569494) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 1130534361910591562) (lf 3244337) (lf 3244337))) (node (node (lf 120409073885339) (lf 1117015861950873696) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021443) (lf 9150593961442522431532) (lf 55531042021443) (lf 55531042021443)) (node (lf 7315693645) (lf 1130514566540247052) (lf 7315693645) (lf 7315693645)) (node (lf 3490145) (lf 7453151215494289850380) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 774704900767711243) (lf 972868788909555732) (lf 872488965)) (node (lf 125355869642914) (lf 85767544553500) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854107422429315212) (lf 7114227766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 16443375648) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 1008900880973791243) (lf 13960151072) (lf 647185)) (node (lf 7449468967) (lf 13690830902) (lf 7449468967) (lf 7449468967)) (node (lf 53332690001999) (lf 112155958083660) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293453) (lf 1103509463866605616) (lf 3293453) (lf 3293453))) (node (node (lf 47832446984211) (lf 981890277923356683) (lf 127557846040680) (lf 47832446984211)) (node (lf 1126004372998013082) (lf 94563637559340) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 57731273252903) (lf 137997837049864) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 1130534363923857512) (lf 3473723) (lf 3473723))) (node (node (lf 1279038238836817932) (lf 112160387203096) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027736550504384708614) (lf 864793387331960884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960551) (lf 1130500273425743892) (lf 7449960551) (lf 7449960551)) (node (lf 3539307) (lf 972862191302819852) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221601413) (lf 1026906486276390940) (lf 828753600967917590) (lf 13221601413)) (node (lf 1400875) (lf 8043699236229295472668) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1117018059967332406) (lf 6107619411) (lf 6107619411)) (node (lf 25502318700) (lf 1130512369127571492) (lf 25502318700) (lf 25502318700))) (node (node (lf 1140957193) (lf 9328836660) (lf 855785095410728998) (lf 1140957193)) (node (lf 3288702993) (lf 12483117114) (lf 3288702993) (lf 3288702993)) (node (lf 23623114846) (lf 9150593979034708475980) (lf 23623114846) (lf 23623114846)) (node (lf 3195163) (lf 1130512370872401982) (lf 3195163) (lf 3195163))) (node (node (lf 1261025489527685140) (lf 9328836692) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 864796144299262110) (lf 7084387488397454164012) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870067985174806694) (lf 1130493675550572552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 972868788104249352) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 1116976278525083672) (lf 6375596059) (lf 6375596059)) (node (lf 14027366537) (lf 125351037141044) (lf 14027366537) (lf 14027366537)) (node (lf 202317522337840) (lf 137998775877654) (lf 202317522337840) (lf 202317522337840)) (node (lf 3473785) (lf 7305676342096147333132) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1188963496369373188) (lf 12885426187) (lf 999917874599149590) (lf 1188963496369373188)) (node (lf 1417261) (lf 1008892085552283676) (lf 1417261) (lf 1417261)) (node (lf 16711950553) (lf 8265123232001670463546) (lf 16711950553) (lf 16711950553)) (node (lf 210014640652350) (lf 1130514568285077542) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5570207763) (lf 5637586955) (lf 8781505956480817807402) (lf 5570207763)) (node (lf 12550824099) (lf 13691076684) (lf 12550824099) (lf 12550824099)) (node (lf 6913040483) (lf 123152416637012) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 1130534361507938372) (lf 3162407) (lf 3162407))) (node (node (lf 972878684850667656) (lf 126452897726550) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140750441873584) (lf 1035922479140995116) (lf 140750441873584) (lf 140750441873584)) (node (lf 61030076801099) (lf 1130525561388253192) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490133) (lf 118761215557640) (lf 3490133) (lf 3490133))) (node (node (lf 87046200935750735069642768) (lf 1008889885857857560) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 50032947060803) (lf 1117015860944044084) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 134704671146006) (lf 2007219) (lf 2007219)) (node (lf 3473791) (lf 7453376395475658784780) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 548869) (lf 702645114081869848) (lf 8560199054298754662412) (lf 548869)) (node (lf 1335331) (lf 981868288764755992) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 102260219002934) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 137999044313114) (lf 2056419) (lf 2056419))) (node (node (lf 106507) (lf 13691347020) (lf 101165404782618) (lf 106507)) (node (lf 11068532859376786292772) (lf 11543150636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794139) (lf 1026922976736215098) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 1130525563401519142) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094675) (lf 119852807667723) (lf 7453340386469849055280) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 15301640276) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6913024067) (lf 136347495776340) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 1130525565549002822) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 1008926172358901850) (lf 50031738724379) (lf 50031738724379)) (node (lf 6644359235) (lf 1035922479141011500) (lf 6644359235) (lf 6644359235)) (node (lf 13355938164705535475754) (lf 1130484879725854732) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3490135) (lf 5534689831825006821388) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204359) (lf 83572212547608) (lf 765693303332274196) (lf 1204359)) (node (lf 8338730055520019054755) (lf 774704903452196892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 112155823800374) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 134701180551200) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293049477) (lf 16644137080) (lf 8781650062872800903194) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 13690830900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9224362949183415074970) (lf 8265123235300205346880) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 101166881873968) (lf 3547567) (lf 3547567))) (node (node (lf 86321931657363) (lf 1008908580172857402) (lf 127557308973160) (lf 86321931657363)) (node (lf 34638576115739) (lf 126458870415456) (lf 34638576115739) (lf 34638576115739)) (node (lf 128108474425509) (lf 8486529214475047567450) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424565) (lf 138004280246376) (lf 3424565) (lf 3424565))) (node (node (lf 8043618172539944263818) (lf 85772107743256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15369543875) (lf 1116987273641803820) (lf 15369543875) (lf 15369543875)) (node (lf 15906480301) (lf 1103509461450686476) (lf 15906480301) (lf 15906480301)) (node (lf 3424613) (lf 8781316788803793485836) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 837755296490422283) (lf 1044936278552674324) (lf 2483134469)) (node (lf 1368103) (lf 1035913683047727132) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 7114244150) (lf 6375989319) (lf 6375989319)) (node (lf 136905775456473) (lf 134705744511008) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187979) (lf 3624304651) (lf 14497218592) (lf 1187979)) (node (lf 16040468655) (lf 15301640246) (lf 16040468655) (lf 16040468655)) (node (lf 6376087631) (lf 981896874993303628) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 138001998348358) (lf 3293455) (lf 3293455))) (node (node (lf 87421443301523) (lf 105560230330379) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592315) (lf 1116987273641361452) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 138000521404464) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309887) (lf 828744803935240200) (lf 3309887) (lf 3309887))) (node (node (lf 120956816408724) (lf 125354526933016) (lf 120956816408724) (lf 120956816408724)) (node (lf 14564253893) (lf 981890277923356724) (lf 14564253893) (lf 14564253893)) (node (lf 7449927727) (lf 1130514567077117972) (lf 7449927727) (lf 7449927727)) (node (lf 3457393) (lf 855760899175350284) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 11543085067) (lf 891813891356016662) (lf 188423)) (node (lf 90068884478223274941366282) (lf 1035913683047972892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119860928987282) (lf 864793388808405050) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105581) (lf 1103509463061299236) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 123154631229492) (lf 118759605190694) (lf 3288604689)) (node (lf 864788446912544912) (lf 119859653066816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025179345) (lf 1117004865827848268) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473693) (lf 1130525565012131902) (lf 3473693) (lf 3473693))) (node (node (lf 101715094462601) (lf 123154631229524) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 8043645201829859950636) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032805) (lf 134702523547656) (lf 8121032805) (lf 8121032805)) (node (lf 3342663) (lf 891813890416492552) (lf 3342663) (lf 3342663))) (node (node (lf 12819095707) (lf 1035911484024471576) (lf 12819095707) (lf 12819095707)) (node (lf 14564335753) (lf 123151745466420) (lf 14564335753) (lf 14564335753)) (node (lf 974947) (lf 1130496975025029142) (lf 974947) (lf 974947)) (node (lf 3375485) (lf 936845488911941644) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286731) (lf 83571943833624) (lf 5682272796012252938260) (lf 286731)) (node (lf 3422871587) (lf 10469408796) (lf 3422871587) (lf 3422871587)) (node (lf 981896882577490058) (lf 1035930175722176566) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 1130500273828397082) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 1106006) (lf 828753601236353050) (lf 1155211)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033349713947) (lf 8265060184905422045248) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 1130534359494672422) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 7113981963) (lf 118761215885360) (lf 12013723795)) (node (lf 65425170161687) (lf 14630469718) (lf 65425170161687) (lf 65425170161687)) (node (lf 15369789603) (lf 119853881704534) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 1130534361642156102) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 119853881704459) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 8412697176895033917484) (lf 13624713411) (lf 13624713411)) (node (lf 893035) (lf 1130493675819008012) (lf 893035) (lf 893035)) (node (lf 3473755) (lf 6124985642184786214924) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 1008889888475185176) (lf 118757188173844) (lf 1335435)) (node (lf 55528894341157) (lf 864776894657495068) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 112157300195382) (lf 114912724033677) (lf 114912724033677)) (node (lf 974935) (lf 138000520839200) (lf 974935) (lf 974935))) (node (node (lf 6346382602072256233604) (lf 94567328563244) (lf 101166210138144) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 15033172020) (lf 3288719399) (lf 3288719399)) (node (lf 15101305037) (lf 9150566950839874437184) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 1130512369932877872) (lf 3227913) (lf 3227913))) (node (node (lf 85772108734610) (lf 102263910383674) (lf 130856380727406) (lf 85772108734610)) (node (lf 1414164371814629402) (lf 15301689444) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003056068993060733092) (lf 1117012562409242714) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359031) (lf 134705745428584) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236565) (lf 7084252369413516525592) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543813) (lf 5637586996) (lf 15369543813) (lf 15369543813)) (node (lf 909419) (lf 1130488178797658132) (lf 909419) (lf 909419)) (node (lf 3424615) (lf 972859992279531532) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630814725) (lf 85767544340491) (lf 118761215655956) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 837755298235498524) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027432081) (lf 1035947767908483126) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812360920) (lf 1103478676735262756) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302667) (lf 105557411659787) (lf 828753601907441700) (lf 1302667)) (node (lf 12819226791) (lf 105565599039546) (lf 12819226791) (lf 12819226791)) (node (lf 123710025195679) (lf 1117004865827684428) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211543) (lf 16443441336) (lf 3211543) (lf 3211543))) (node (node (lf 86871620378758) (lf 981896874993221643) (lf 86871620378758) (lf 86871620378758)) (node (lf 4228341815) (lf 94563771793452) (lf 4228341815) (lf 4228341815)) (node (lf 131407143297191) (lf 138004682154094) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 101164196823048) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 774702702281457688) (lf 1302559) (lf 1302559)) (node (lf 15638077639) (lf 981896874993221684) (lf 15638077639) (lf 15638077639)) (node (lf 16040902830) (lf 1130525562193559572) (lf 16040902830) (lf 16040902830)) (node (lf 3424627) (lf 1044912086343483404) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 1138740) (lf 1044936278686892054) (lf 1237127)) (node (lf 102815948431523) (lf 1035913683047989276) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308434414017740820) (lf 864793390150582330) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941725) (lf 1130500274633703462) (lf 1941725) (lf 1941725))) (node (node (lf 11879456905) (lf 136348502523956) (lf 8191246172719034187814) (lf 11879456905)) (node (lf 105564995944592) (lf 12885770304) (lf 105564995944592) (lf 105564995944592)) (node (lf 9445746397716005191888) (lf 7114244180) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211553) (lf 1103512763341062206) (lf 3211553) (lf 3211553))) (node (node (lf 119307280490633) (lf 136348502523988) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744825) (lf 8265060173910305767468) (lf 141300197744825) (lf 141300197744825)) (node (lf 16712016103) (lf 1130511267736879112) (lf 16712016103) (lf 16712016103)) (node (lf 3375437) (lf 1071957875511640072) (lf 3375437) (lf 3375437))) (node (node (lf 14966841503) (lf 864774696976515096) (lf 14966841503) (lf 14966841503)) (node (lf 972891882010476680) (lf 136347495612468) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 811059) (lf 138001058545686) (lf 811059) (lf 811059)) (node (lf 3473789) (lf 1044936278015803404) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548899) (lf 837753102903230488) (lf 693635708623208468) (lf 548899)) (node (lf 11208532131) (lf 10469687324) (lf 11208532131) (lf 11208532131)) (node (lf 119860392116362) (lf 105558753935414) (lf 119860392116362) (lf 119860392116362)) (node (lf 991349) (lf 1130512368456482842) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 15301959780) (lf 8781415875692177211418) (lf 1155085)) (node (lf 130303739125901) (lf 123156845821996) (lf 130303739125901) (lf 130303739125901)) (node (lf 1558295504352788506) (lf 105558888316992) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 1130507971483648042) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 918836583665713163) (lf 118760007991358) (lf 1220629)) (node (lf 136902151184537) (lf 868438) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876069) (lf 1117015860944044118) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 138003206455370) (lf 3522861) (lf 3522861))) (node (node (lf 120407194837147) (lf 123152416636939) (lf 120407194837147) (lf 120407194837147)) (node (lf 8338874188302428700867) (lf 8412724198492798189612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893029) (lf 138001058463756) (lf 893029) (lf 893029)) (node (lf 3375457) (lf 7010429357724455305228) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 936838892378947604) (lf 1597603)) (node (lf 125905692565667) (lf 1116978477548339228) (lf 125905692565667) (lf 125905692565667)) (node (lf 8117504253868195217548) (lf 123151745450038) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986667575) (lf 138001863180320) (lf 7986667575) (lf 7986667575))) (node (node (lf 7527046286980775231620) (lf 94563771711499) (lf 882802288551657504) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 16643981364) (lf 4228243499) (lf 4228243499)) (node (lf 53332690034775) (lf 1026926275271098432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 134704671359024) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 105558888153099) (lf 8781650085962545086532) (lf 1237015)) (node (lf 102816351084699) (lf 16643981418) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273482279) (lf 1117015860944126048) (lf 57731273482279) (lf 57731273482279)) (node (lf 3359035) (lf 1130534363252768862) (lf 3359035) (lf 3359035))) (node (node (lf 10477894764999764770828) (lf 94568200896536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 56630687883331) (lf 126450682740788) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449927759) (lf 1130494775867523092) (lf 7449927759) (lf 7449927759)) (node (lf 3441003) (lf 828747003226963980) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221568645) (lf 85771235803164) (lf 101165136347158) (lf 13221568645)) (node (lf 126455045701766) (lf 864776895999770652) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 123152416636982) (lf 1728595) (lf 1728595)) (node (lf 9445854496202495295672) (lf 1130507971080994852) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1433759) (lf 9328820276) (lf 8560172045895129923620) (lf 1433759)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (node (lf 15034212510) (lf 981896876067078220) (lf 15034212510) (lf 15034212510)) (node (lf 3326231) (lf 134705745166440) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 112157300195339) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405471) (lf 1035922479140749356) (lf 106115691405471) (lf 106115691405471)) (node (lf 8781695141208057757862) (lf 1130488177992351752) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 972867688592605192) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 1026904284635496472) (lf 6375612447) (lf 6375612447)) (node (lf 15637995657) (lf 1117004865827602484) (lf 15637995657) (lf 15637995657)) (node (lf 202317522370664) (lf 1130534358286712852) (lf 202317522370664) (lf 202317522370664)) (node (lf 3408249) (lf 7453232280287582666764) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9739988966106397196292) (lf 12482723851) (lf 972888580253368342) (lf 9739988966106397196292)) (node (lf 837765199746654346) (lf 981870487788011548) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12618104422856248672326) (lf 1026922976333430842) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986733119) (lf 1130511269750145062) (lf 7986733119) (lf 7986733119))) (node (node (lf 1204243) (lf 105557411676171) (lf 7453277332776530870314) (lf 1204243)) (node (lf 3959873587) (lf 119860458373196) (lf 3959873587) (lf 3959873587)) (node (lf 1153045214564909264) (lf 1035947767908483156) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195173) (lf 1130525565414785092) (lf 3195173) (lf 3195173))) (node (node (lf 972861642219094152) (lf 119856096297046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231119024) (lf 981879282807242796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61030211084331) (lf 138002669043720) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391829) (lf 8560181037701221892104) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293661) (lf 83569997938712) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 119853881704500) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 1130514567211335702) (lf 2056437) (lf 2056437)) (node (lf 3383707) (lf 8781505939988143390732) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 83568521052171) (lf 7010456383720266088468) (lf 1204357)) (node (lf 12013854883) (lf 126454307012636) (lf 12013854883) (lf 12013854883)) (node (lf 1495254455082893380) (lf 1026926274868150326) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2040053) (lf 1130525562596212762) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017446539126980612) (lf 868363) (lf 8781505947684724785178) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 136350985551916) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410684874907) (lf 981890277923536960) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 134704671309866) (lf 3416479) (lf 3416479))) (node (node (lf 46732801155093) (lf 102260353220619) (lf 1071965575314260038) (lf 46732801155093)) (node (lf 16644513944) (lf 126458467762266) (lf 16644513944) (lf 16644513944)) (node (lf 107598678076773038304280644) (lf 136347495776342) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260721) (lf 16443441360) (lf 3260721) (lf 3260721))) (node (node (lf 120409073901723) (lf 1117015860944044043) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 8486529189186280128556) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693613) (lf 134704134193164) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 936830095748923404) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 774704907143184412) (lf 936842190913880084) (lf 1409359877)) (node (lf 1026915284114751620) (lf 85767678771228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898083468) (lf 136347495596086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264583272) (lf 16846028832) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385035) (lf 1026915279751708683) (lf 14497021984) (lf 385035)) (node (lf 7449600047) (lf 688182) (lf 7449600047) (lf 7449600047)) (node (lf 6510338135) (lf 1008918473160163404) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 1130531061630828592) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 1008911878707740736) (lf 130856380924014) (lf 84022336846697872777953286)) (node (lf 1126002723126591642) (lf 94563771777068) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 56631493189671) (lf 137998776573974) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506491) (lf 5460866824533992112136) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888305586188) (lf 10201235480) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027736550504854511622) (lf 102260219002932) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076833871) (lf 134702523645972) (lf 61030076833871) (lf 61030076833871)) (node (lf 3285391) (lf 8191048000041778364428) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 85769020735495) (lf 972868789043773462) (lf 11074183301)) (node (lf 58827026571307) (lf 8486421093999130017820) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107586627) (lf 126450951569462) (lf 6107586627) (lf 6107586627)) (node (lf 2105595) (lf 1130514568150859812) (lf 2105595) (lf 2105595))) (node (node (lf 2214731789) (lf 119855827861556) (lf 882806693175001126) (lf 2214731789)) (node (lf 4362477585) (lf 136351925076026) (lf 4362477585) (lf 4362477585)) (node (lf 193520556818464) (lf 1026932872340865100) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244315) (lf 1130514569895690302) (lf 3244315) (lf 3244315))) (node (node (lf 1261021641035644936) (lf 119852807913483) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565935485086) (lf 8043618180232095678508) (lf 105565935485086) (lf 105565935485086)) (node (lf 1908841) (lf 1130494775062216712) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 8560036922513145774088) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 864774695634255896) (lf 4228112407) (lf 4228112407)) (node (lf 15638143173) (lf 126450682986548) (lf 15638143173) (lf 15638143173)) (node (lf 202317388120112) (lf 1103472078725873686) (lf 202317388120112) (lf 202317388120112)) (node (lf 3506553) (lf 7453250294686092181516) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1188963496839159814) (lf 12886040640) (lf 1044953870872936470) (lf 1188963496839159814)) (node (lf 26941055131685) (lf 8486529180390187106332) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101272217) (lf 8412697184591615311930) (lf 15101272217) (lf 15101272217)) (node (lf 210014640521278) (lf 134704134406182) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1812127763) (lf 9328820278) (lf 8781650071668893925418) (lf 1812127763)) (node (lf 12550824083) (lf 136353133035596) (lf 12550824083) (lf 12550824083)) (node (lf 7181475939) (lf 1117015860944044116) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 1130514570432561222) (lf 3211559) (lf 3211559))) (node (node (lf 972878684850651272) (lf 126450683002891) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1597507) (lf 94565114216492) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 1103509461182251016) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539285) (lf 1044949471886901256) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919820312) (lf 1035911484024733720) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 58829979623499) (lf 125351439925300) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 138003206029334) (lf 2056439) (lf 2056439)) (node (lf 3506559) (lf 8191246158425383026700) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p36165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c91dd1f124730d8c1ac4ed98cb63b648fdc2cf06c13b663b5826305323b0476c8d8101ca0a4c7528e8f041a01a48fd81ad2432389402d91dd011e02c4156808b04fa196c1ac836305c21c64795868d085e10a434587091dfa3c7413280430706060c00c5237a4161bf276cc76b23f606b490c8e2500b6477476c806d010605b472481af1bad47ee8fd8e48a42715b412051fba43603541678e8f2426360491b815300d21dac13182991d82039c8fd82931d4a0ab4045865b0cb20d641b181fb0dda1a3435f80c523ce47d2909c76b04c6486c1678e8f01aa0a64760865b06b20d8c90952378ed6016c91ad1dd010548ce3f186fca45f01b4041476b8ed6033c919476b9b52098c9158e4901be0b140438661245e3a94153876b2466034c0f781eb03ce3cdc7028e25036248dc0a9815902aa48d291bc06723ce47ec90e80c5056a094c747523384c648ac162865b246548d66eb8d8100be46523b5c26324560b1432d876b2467481c1ae476b9b52098c7248033242e38940d8922f1d4a198415382171d1e0ad4034803701be47ec043865903de07ac20b8f371c0a3c748f380ff091a1daa918c7e50db948be6d482632456392406f91fb058a021c13e865b0cb20a3413d8e69006600dc02392171c4a06c404d86b50d1a1b6c917835d03de07ac20b8f371c0a3c7407f848d031d48be1319207245548b60a981faa457198432d82a50552024c1659229843209ea913c4291e5548963f1875c8ed7063c06286dd0d331f94360400b831e1b7437086910d321b043b580c500161012131c2631db1487607f80672439488e073922183f603148f786eca433196c32c92158122069a8f5d1eb0362023c6d44263a4023a9432d8263004a009c03680c901a603548ad8d8106ba38941b68e4923d6488476042638cb648541318ec106da0d7406582e684c74804752826304fe39a41408da900b6023c90a8e492432360491081ad23ba02ba910c06501ce47ec156808b243607bc0f581e71e6e381471291e702b2487e07f80c5243b1afc36086c30d1a1a4434a86ed0dba1b440fe818f096e050290dc65b06c1486602d808f0cc603a411d80af010600cc0b681c7242f079c8ad521584c6480475286630cb6033406880d7059e0b147478ec104fe0a047348da900b602bc0d6835906c639249098d81010608ec0b6803322b6071a909d21302a6056c0ac8dd71c0a04140a4521381ce47ec03481fb0de21a54357807ea4231b4c3df8702a41f04fc03b920d8d9a482e3f186aaa4131fdc3e5520786da3b62900c65b23ff024c8ff51ed8852104a8efc69d0e09098e32c8a9504c607bc8ef8f3684c7196c13183589517014404148638ff21ed63f587b484c73b641b18a9d0cb62a2c43492011d4a098c43188670cb22a548fe836d1c923b040738f2b23e2479c20091ed1e6e3c7426a84510825481638280c50d3a1b1a901c65b06b147ce32d865923e5480632d91ff859609da8fed1fb1c9108f611e8021048947ee0e7865b0cb207440e98e251c0a47e604891f2a3ef083412451f589b23cda8f9c10d035547c617080c50e3247be3f186bea3db196c32c80e705c21c6438f868d0d321afc37980c523ce3cdc26a84db040206b48f581a71c4947ae0d681af0362375c6d491e980b202ba8f3c659088e110c8f2cf0f23223c728f1c65b01a603541b051e1a3b239a28efc4c51525477632d80cb019a0d828edc071059e476610b8252a3af1ff43e3c5d90d471a8c3e351d5804600dc11d51d38c5a1fd633e86a98fea1aa43f3c7e70cb9456e32d86590e6b02440d5435b8c4a456a1acc35b01ae0d62353c6a70e69088610f82210c251a9635287dea3a307d426f40a5814a10fa8e7c6250cfd47363eb87258fd61c928e5c61b08b211b23a9c75306d14726318867ea38f07e41b451c58e961cbe3fb872ea3871374393c7770fd61e62350c72706d21a843a751c18fea1fdc39151bf860a462632e91890e4d190e30b8642a37b11648d451bb82760c4a3e7c7cf0be51de63ed8778a3731dd43c4c7f70f1146de3508733062546d63ba87818fee1e028d9c65b06760cf417e8274a3631b948d7c7db0e4d145601980350a2946b625991ab814a07228d4c637234f04ec23c51a58c0e17e48b951a3859609ca8d0c2c904e9467e33d85d70fea1fdc3e0519d89ba1f643ed879aa33718c41a58310a333186c22c846a8437086c10c833ea32f0cec19f809304320b2c13a519580da03bc04151938722103a8c8c0950722105a32bc6830cad0cfe32d833ea31f1d8c8c6c7bf0da5462e32e87a723131f6c3f6518780e6193c31c83c2a30b1a1432b51838c7219528c0c4b909c145fe257843ea2fb11f432b517b8c3e195a274c2c70b99103e04a840e89cb13a42728670a2f3032c26a51779ae612346be51758cba0d9c3f487eb0e9945ce2598670a2e30ffc2c9849122df19743c4916d8fee1f9a8b5c2cd04ed45a610e8272a2cf164c1ff85888f4b1fac3d242878b420a1c8b2c65d0e2a1f243f75163895e19c28b0c4c70932111433d515f87fe125a8aec45301b1456e32091598cfa455e3ea91558fee1fd28a9c6170c52190a8a8c2d104a5453e30b862b0c85453630b86430bd60c0a2d9c5b10b6603128a5c2f706860cb28a4c21d0592096a8a3c4b708ba12428a2c2db0b360a1a31fc6170c7d) (ReplayFast.packedGroup 6 0x272a971c65923224acc6fa803d25c3056403b52df8cb23a6c8c88e98a5b3022c40581591bcd1a5607380690566031435f86c30d1a1a54355870125ae379c0ac8077139600142de824aa5af01a415980c50d861a5438092d6a5970024131800b0cb2181c2ff92cb25624b6471d91910aba38e42a092dd8b5e2cca96cc0690566023422280c50d861a5438092d91c5a4b6e04982cb0cb609dc13e923aa5b301a415992d78b6a49f296ac65908264acc20c803d01394b4e106854104a14b463e98700a59f055c09f52cd850a0a0472652cb80da4b2c04180f11c7d4b2e331801f00a201540299217245636340e48e291b62381c0d982851419482e32d806f03d60d648ee836106c60344165920b01ce03849588d8d00a24b160b38082a41747cc927806f0cc6482c7068e2d258a052400f8105010636e40e38d61035e056c4d352c5a3e638340a9816702c605ac6b08db9258a217c964c6f1258f1f4c357520ba3e64b1c70392c902a6059c0b18d57255636bc905885ea59347cc03786590292007c01a81050106105c6d78d571c32056c2c089caa58f01bc0a7815302ce058c0b592ab0d1a1aac37692c51ab2217c6d852c583f606bc6e652ab80d20acc35f86fd018a171493e52778cb235cc8c88d7090bf01a4955400984c60acc005865b257a4b0c93b800900de07ac8f98e0b06b20d84715836301a20b2c0e88e6b10be05240a9816702c6357c6db8065035e488242fd1f31c1638ac0e892bd0cc6196401a8105082e36dc0e38e7d035e160442f8a77018a123435f8e870d1a135437684db040149de32d80850112022c7058e6b03ce49da961c0e71c554b062c08e7c8013002c6f28263257a0acc32d80091cd6024c165827b0066086471592171c96074c70580892492357c2e98e8124d70fa47454009801637940338263257a0acc32d808b04ba38ac07381d3018a1afc34686ed06b247741b1926b0012364413e827f0ba6023c7258e811d16016c1f480af1abe06b495fc15903f54af632c844508924aee73e91911cf54ae603380c524ae051295bc65908ea4ad626c8e868e6f1fdc39b4f278ba63c9a785c53b0a823c2a959c659012a46442098d9b08523c0a958c0e701ca3562957c27f1b1d4ab62da8c5ea55700fc03b52a99cfa150477f52a78fca1ada952c6591c1638642a091911c2d45b62f9865d22da1f2a951c6a90cfd4a8630b86a9239d1e8e8aa87a2a53f49e479152098be648243d1529d81da4a6e02d80aea533022c034820d24fa099c37f87e50e15495692a8700a52f01a493e529583a206c4062809d25271afc3f186b4a523023c02880aea51f196c2d78c88a51b198c028805303954a2e22284491dfd1a7637e87050d1a1a74355876524a54a2634a92878d860312942c0c50d7e1b0c34686950d561d84929d25300f54a0e3e98760a50301a40358e7aa4ff081c13d527d841a092a8f6c08f0cb247b293dc38508ea0f0293cc65909b149de8ad82cb24eb00cc13d5273859609ea938c659088a1124937ceb123223aba936c581070a123420551f3812247ca935c08b050203840045269a3223c1a348c6d1027d002e131800b0d21499e70b91911c31499603b8003027d498e04d82e10d6e49863f2871a9db3014c041476b812a0362348d22b24020b3c03886630cb619641ac836104a60d8c06781cf03de079c01b8207042e072420b876b0d2238bc7078d951ca23a4c75d8eb1036212341418a288d23019c9308ed90d2209fc1408d8e9db3019c76c52618cc6072432c8d931c9a38347168e9b1d420a140d8848d14511dae0f580cf24021dac6f3400b859e01c48ec800aa4bf197c32d837d06b1497692b80c4a4b71f4c36852598b5e2bba92bc6d124ab1f4c36147218d3a1c82929c00707750026159865905c247c438c800900ce01ac3468de71bea1c248c8826724a316046fb524f8112022c706524d80b608ea925c7e30d99487e033921ea493019c02080e302b247be03b80c523de1aaa005c00b248f0b3c903c07104a51b863df86e08d230ae40458659088a16045c982670e161a4436080c501ce381c2468e4491730b3c90d476b8066485c01b865903de07ac20b8deb1bc237646fb8e0104fe16042468b928017002c131469f8cb609842de8ada848f2a742de8a9a801700cc90b803700421984167808f0ed60a8c123865b0cb20d041ac91dd06c20d8c05980af039e07bc0f58419035a105c0058deb1bce37747008de11bb237dc159808b01ce112c246827f117247c2005c6610546019c0058ed90b021a7c5654ed98572022c7588e5f1c763c6413f80e7089647c234fc65b0cb2160454e8add16420bdc31883110e621a7c39c832f091a399413f8eba801738b47498e0d1d423a6c07382b3011203fc225848d00151dae32d924684c7198432d82630ed6023c76c91fd059e481c1519247843a09ea922c20b011610bc2148efd1e3a013c1c18018a4870d8c0fd523d8cb60db41ac51fda3fa48f2920c2cb06c148f691e8ec1240f196c9038358a47f0b1490d523d9db23a3c3b5808f04c609f4330865b05ae0a8c165827b0066485c7128089247a48ec0738e48a47b196c165876b011e09ec01491dd23ce03640f78f36a4770abc034865b24753b663b5826304fa196c14982991d4a3b0404582ad1db2073c0f781eb1e6e381472491e700ce)) (q (ReplayFast.packedGroup 6 0x4e2474c53959de239247529389856e4922929d26503024b9c0f481e723e6073c0328de51bba37cc700932b01c64e3c6f3808b056e031435f86c30fc61f4c3558761271237dc2c092531c094e2606b80d3019e019432c9191082e37d401b837f2677096c29a83baa4a7035c03285cf0a9e14d49298df4a62b035c2a485cea4cb4c5403a926526764cf607192b11c5d4cee9c481e923e6073c06780650cb2196c9ca82bb241e4cc40ac8db11c8a4bac0838d8d0352021c0d6927f0e0a1e5499e527f81ae033c32d91f7049249fc716520f80ca1b543ca87050492004c002920ea4cb4e240f481cf01ae033c032865b272a0aec9cf933b1c8a056436a87950e0a47dc124927f1d411b5603286b30daa49929cfd39505764e240e780d700ca038c06e8d8d25d64dc46d88e2d02ae03e48fb9211027d4cee9ca82bb2712073c06b806526761efc36287030492093c0078535018a173c9cec44b23cd4cee9ca9389273a4e5c99d5255a4aa093a99dc0d726754e769c4865915854e569c481e703d2073c06780650cb2196c9768e351dce038c0ac80770d561abc3f187d30d9a1bc409f814301ee12fc9ca539b8cb2196c1a38c0aa73338ec8c88e38a72f1bcc36981cf019e019432c865b02b204fc0a180f7096e4e560d481ad03f94e4e716935b1c514e360e780cf00ca196432d8159027e07ec07b938ca7134e2498ad1f303ce37cc06b9314a7234dc46c4538f8cb2110c2238df7232237d29c4c1e701ae033c03286590cb60c349768e3501c6056403b86ab0d5a1f8c3f286bf0d9a1adc9c480bf055e0ad47558e9725e24dc413d827d1b3200cc04d938d835a06a29c4c1e71c6a056407181e91dce073c03286592712370c07c814108ea3b748c88edf011a4e2e22180c4a713079c71a80e303d23b9c0e780cf00ca196432d92eb020e36640d48087035a0314221844725aa3b7a9c3ceab061a37aa921c1cf0196035c33082a71c52490c17353858cb64e0e16292cca4534bfc6374e518cb63944749809324514e06082937ea6fb4df4712535b84324d6a9bfc06f03da052a9bec3291d494dee20b8eb0977f047408d8bbea6f308641525377820a48d29bac06f02991d9e3a48766a6e70db41765371811e196c1478276a6df0414098536da57a3a3c9b5c2c70b954a4e94980c4a6d3016c1499367843208ea9b2c6c101894d8e0718e2aa6c303ec07c8e0b23e63792384c6590cb61c2409f809101ee06a29afce9306523aaa995c09326510dae995836aa6bb03ac1734d97835a06c494d8d96a6b7196c049828d04f14cc60ab9330a6b34b240fd5357865206329aac06501ba026c03c9353a58e1ae29a8c0ff027d4d3e1948264a69b117425b8492a69701c498853498b963b02997c0d7265d4d1e0458264a63b4c74062530f8c2e4c3a9a2c2c50545069e04886630cb2196c16182e7019603ac0d39343a2b6041c0e653418122198c32c865b003e017c02d931ea67f0b0413d53298cb64ca299ec6c70d7a0314221844725aa38ea99dc6792673172c7245337885e3c8a99ac7f90e731fac39c533380ca038c0e981fb027e496c378533182b63772997c0cb05d94cb602f8130a537023c075829925354cae3ec874ea6530874164827aa64f136c268470f8e1e00643ca869aa62b47cc98a53258586094a320c641264719743eb87eb0fd14c8600f8051263f07340d4531d8f7e1b1298dcdff1c8605646bd53198cbe05b41bc4ed98196034c76c531780de04140a6531583d2380433c93138b963812352c6a50ef94c4616191d8a61f1894320530d801239ba985c7f90f171fac3c547d98fb61f62984c6c701894c1e70991f31be54b9e32d8add25ce0d3c56553058f0e1e7c3ff52e78cb62b7432c8b21162e18bc262867f0ff21fac39c92e68eef1fac3bb53018c3a0bd41824c87882e3b7a642c27b1d2d158e32c865b1906322c6428c87191212e42b18f34a5ff0d8c32d930125fd4c0e32d930296c3196c5b0834716d14c0e6379301869e0d1c61152ff8696304297ec26b0e1a1f4c38092fba4fa4be629a85c8a5ef18bc25f867ea5eb0bd418152f39dbe111477852f18122196c13c82770066035c8ad52ef820e06aa8f9c1e523e54bae04886590cb64baa976c0910cb2196c01e803f1b32370c975c107038206a2974c2f7069e0cba973c32f05ea2ad2972ce0d0b0238628bbd1771aad13260c484c91c3d4b6615682af1cd54aee223844325754b360f38360a597041c90b51e98196033c8f452afa55e4b2c6c381af1b154b2e0da81b11b5d4abe6d88e0703663632955c2d30b9548d603781eb0291480671d81d31bed3c9e0e78e2d03a2074c70691f31bcd1c2609f80ff01f236ba34cc267018a1a64385468d8fc61c22123c2630016181c2ff868d1e4e157491a805100aa48ac900824724774b349578d92a46b1a3403692349e4f098c1eb83d11e4d482e0748082901707bc26c46958cb246441e88f128d1b4b2c131800924161a3434a8445089249da34ac2630012482c965868d01ce1a546b0808b25ad1a5632d8093059609dc13d827d0066485c91d80891aad1a36073865b0d1a024c165827704f648ac0148033006e485c34a92db0112202c0ac8dd88d2b1964222844b082e3c4c78c80ed03de0362346c0e700d24b6434a844508924b7c955868d0d564b8c6fb81590b82) (q (ReplayFast.packedGroup 6 0x4dc0a181f1049a0564071806524ca382c73a92ed1b220d340d692bd1cea197c1bd9303267a16bc747533d81ae172a998c27d00ca4dc41498e6f1c960ac402082e100ee1c7e963871c869b4bb46c881431c1609340ac80e3039e035c067865b03f6096c379834d06521efc735871f04ee4dc413e82e11cdd4bb60a18e0b011209340ac80e3039e035c067865b036207ec12d86f306521efc73586bb04ee09f401e809aa57b02240e780d726e24a6c7358e4b056e0ca4105825b035e36dc8f4827d04ca172c3858e8f0fca4af49b2425b81fe02246d8818c849b196c1b1824d06b2096c932c30d24a5321606b80cf0cb6081c1068c84a4a704dc0a181f10cb2494a92ec42f0161494e2688ee309ce3b92921c0e300ff019403f4db18cb21b743f286ef0ebb4c9c0fe425b86c6196c1268359069639d2126c36302b2038c0a181cf00ca096c1268e0b01124d4436686d30fc61efc35586c50eba03146d88e4b1ca3010403b4db181c6032c067806500ee00ec01e8d91253602bc737829325b10ef601e83bc8ebb4aec74381ef1cea0d949b68e6e849b050c0e780cb01ae1a4412682ed1c1d09360e78691049a0564071806526a21b343f186ab265e365401e80768d23056407182af241d0ef60d8809a86933a949ad8e6885cf173c760425b84b6198c0a181c9049b01940ac81cf05ce4d4436687e30d561b4c3df870302b2038c0e780d700ca483c03b82af056a0af400280411ca209349b885350b9e3a92173c15901c6050c0e780d7241e0abc15a8e0f26e2383212dc663028607240d6815901c6073c0328e0b011203fc9a886d30da21efc3e986c50dbe06340c7825b1cfa47b4740425b8112073c2468e8703de39d497f8345080203120a1c1cf01ae033c32c865b03ce07a4932925304b6050c9b18e751d0e38ac9d393951cd64bc413d827d006600dc0d48417035a39f404682e706ca4e6c737939726e21efc6c886bb01350b9e0ac93a726c607ec99986f326c21efc6db86bb25d6026c6c8414381ae4cac1a4825f2712050a12fc08b010e02346c98e9b23da3a720a1d32b04b6494c0f381cf00ca050c74b8e2d01c6056417380c50d86097c3e980030d210b9e99580d7057e172c752425fa4a64cac716815901c6079c74b834904b6073c06580d7019e019432c865b0d7e1b0c3f187d30d6a1bb4368813f271a03dc1b1836503523a4c0d682e7275e09f404d4143a4a6079c8f981cf019e019432c865b04be050c99881591c6a490c6d882b7007a041c06281a90d7e06b43f186b5013609f414183bd1c51050e12f825b24a6079c0e780650286000c976813f056e49720a1c25f0692096c92981e7039e035c06980cf00ca196432d8143035200cc01a80f7082e04fc36987bf0d8a1d8c06282b70572095476f8ef10a6a153c93d8edc84bf03743ae414380ea097c99e81e704be4ec40d6834904b6494c0e78065018a1afc36193af0fc61f4c9aa86ed0da20a040a193a51c5d4ec615b82ad1d55097e0d6834903ce073c06b806504be1d749d780c5056e0ae42e58ef0a75f096c92981cf00ca1afc36187e30fa61bb4368813f028603e492193a5897e07f2921cd8d25d636c23aec18125ce035c0718e3f1b1a47b49d28e3a84bf06b4995818125ce073c032809701ba4d5413e825f0506031435f87e30dda490c1dec217268208ea1a4d32b04b6494c0f481e7039e032c06b80cf00ca196432d8ee71c8a3a84071815901160adc1a480c50d7e1b0c3f187d30d6a1bb4368938d027e0d8c1b280f7000603e475d81a91b9e0b9c0d692eb04fa026c6d2434983d2035c32c93ad1e32464478384490b963cda12dd25324ca07a40f381cf01ae034c06780650cb20d247438ee71c8a4cac07181591d42022c15b939f1cca0104105924900ee1aac3f1875d0d164eb478c9191082e3c1c01b837f04b6006429a813d07794eb606b8441088a3c1c79b92e18a9e173a35bc5811e310d26929926503ce073c06b80cf00ca196432d92e126c639d4715815925764e9c9ca8e6b25e209ec13e8033006e06a420b81ad1cfa02341a487e50d6e026c6c893711cde0d9415891f086931b0437780c5069207ea9cad2652576079c73a936303024b9c0e780d700ca022c15b80c50d861f4c3b093951cfa16042e58e8ea74f00f401f8d9125d636da9d1c065008601e29cad2652576494c06780650cb2464420b93a71cf54aee32c92baa5c3035c97093898896172c8f352e1a4a6079c03293950eba1f8c35593a300824e249708e34a7134e8c02093950eba1f8c355932b24a601949c48e2d25c3038c97053ab857e3a929c4d3a3272a1d843e986c303024b9c0e780d700ca022c15b80c501c64e249d2c58126714e8e9ca87610fa61b0c0f381cf00ca4e7c9d28e571c52022c15b80e301894e5692980d701a64e549d191d92753033c03286591cbe464420b8e5d274f0dfc23a83b8a74b4cac9cf8e4ca7474e549c4d32b24a6079c0e780d701a6033c32c8253006e105c71d8edf1d36022c9c45395a656494c0c092e703ce073c04693950b023a5c71682bf273e4e869248e4ca73f035c06991d8a72b494c06b80d300ca4e549cf853524f647842a791d91cb9478606b80d323c14e7e06b80d304b6173c10b8e68a72b0234995925303ce073c06b93950b9e023499580650a6a49ec2a78edd1c72) (ReplayFast.packedGroup 6 0x110c22392668d77196422184471dbe05368c88edc801300240f5814d0b6716cc15e82bf1ce916ce74782bb1de1053635d800903d616cc0a181cf01ae033c032865b029a3a3c7128e491de23cdc8f38089018a1afc3f186ab1caa3a9413d82191cd23ab6020807a9cab050c7128089039e01948f380c50d821f9438586dd0196033c32c8329041a099413e91eb031a0644001848d1e3a104c20c92950d8f36a48f68f2a829b1aec00481eb0b66050c32c814d1d0e3b9c70f86c71d420ca472a8445089239de9348f189cab1b1c750820d0286387c04481cf019e019432c80c50d821b0c3f287d30e161d8413585811e32464420b8f0706fe34fa363c1431c3e02240e780d7019e019432c865b04f600dc10c84171cca3c6402084450779053635d800903d605343638e551cee07ac33c8c849cef112c0e78065011207ac2df85410cf214d406b80d3019e196c76e8e9704f600dc1e146c7801207ac0a186791c2505360a6844b0286073c04586c71c16383c1068eac829b112c35d8143039e033c0328659029a4b9c73b924f1c1a4b9406285812322105c36192a51c2e0dfc3e9925d8ec20eea73bc143039e035c03293711b16021c01e83bd818a1afc3f186ab00f5053622586bb0012073c06b80d3019e019432d8089018a1afc3f186ab0d8e0ef4716939304f63944019815302990ef622586bb039e019404480c50d8e1afc3f186b5001207ac33c808901ae033c32d8e9704ee4dc413e83bd1b31395633c8e748d9b19e474b46c788961aec0e780650112031436187d30e021d8436087e50ed21c2c35f87e30d6a00240f580cf0cb21b1c8c88413082e10641bf86cd071e47b472a8e7724ba366c0d892d49cef022473b8d91008606c404e525d80ca48162a0927c9cab01947158e391a7f15041dd46cd801207ac33c8ee28d8f022422586590cb619e473a8c851a923b7c24683898b02320c133840908160cac33983888717196432d838b1c691af62c08c828d7700240f585b30286035c32c865b01c6039406e8e071c6a39147248e2f1b1a38fc9b891ed1c5a0e2e71d83290b02123464140098b6600240a181cf01ae033c032865b1bb2379470080890d7a4e3c1c58de704f600dc99e8e05057a1aec2df80e501ba4e446f546bb81a614d42a083c31be916fe902824a8717002406b93130012379415a85b31c024e3c35e81431bb2022469f81cf00ca196432d85bf1bee12342c08c830ce60cac6ee80e3018a1b043f2870b0ed2099c204840b071316841c4838b22d916fe0a18dd90112073c06780650cb2464420b8df506fe15041dd87610fa61b0c06280e31bb916ce00481ed1bca07bc6f98ddd01ae16cc97f85b726261af40a18dd901120aec07181cf00ca16fc38287950d8e1acc062840108924b8c6fb45bf85760d2c12445b3801207b46f286bd0286376404481ef1be60aec6ee80e3039e035c03286590b66092c29a85bf0b9e37ac70285411bea46446fb8445018a1afc36087e30fca1ad438586bb1bce0ca42c0826a8b7f1af40a18dd9011237cc0e7865f05ae0dec981933d1c0a16fc75646bd81ae033c32d8207041a09ec6f345b380ca00240f681ef1be6050c6ec8ddd01c602240e780d70cbe1c143ca86c70d7a0dec98185b326251af60f680091bba038c0a18dd9011237940f78df30576073c03287050f2a1b1c06287010fa61c3435e80d70d76379c106832904d6170498946bb828607b46ec80891bba038c06b80cf0cb609dc9b8827d077a3622004c0090d7639543668341026e050c0f8521d8cb2111422493988d9b1b340a18e069cab39540048e34a407160474b4ead857a019407280c50d861f4c38085b5049539560048e1d1c8a1aec90181431c0e02240e780d71c660db471780e5267238bc22592db25ae38b270ec1ef1c691f363f587cd0be538461a38ab88d9b0c3415d8137039e019403a86cd26364d4436987bf0e0649fa6cbc27d04c91b3632c84d109ce38fa35dc0091c5516de1a5939a869b196432d8c1b069e31a2126c4c518cd0026126834d0b6e002491e8e7280130d3412685b701ae39bc92f85cb001116de2db86f10fa61abc0ac92428b6f1aec0ac80e3039e01940fd81ad1b2e1b3436987e30f7e1aac38c86c50e0601dc01d8001000a00f40218e11039e032c06b80cf055e0b84062824b04fa16dc05785cb1b51384606580cf1b2a3ab492e8eb49b2f073c071815903f606b41018e110cbe196c1ac86bb06fa07bc0a180cb019e019470e80ff0362365c0a0871d097e1f4c6d28e650d5e016c058807700864cdc77b4e1d9c12387c25f8e1d028203dc07c8daf00be05c40954e118cb61aec0ac80e30286073c06b80cf00ca394435586af0fc61f4c36686f10e3a080c0fd8d971c1e0abc170827d04fe09dc7064d97835a07bc0e780ff035e06c40a084bf1d7636946e782af05c209f48f446bb83de05640718143039e019491e8e111daa03fc35d8e551ca21aac3f186cd028211d47638ed1079a3b3235dc1431c2202240ac80e3039e033c032935b1b2e3a540fd921d056a1bcc06287bf0886111c35d92d51d9139460328e50869b494c95e81cf02b20d3407182bb241d4af61a68137028607c4126815901c6073c06b80651c1639d407f935125da4ccc3688d91035a06bc3e98db70e8647a49988e6b056e49961948352869b)))) (q (q (ReplayFast.packedGroup 6 0xae406286c30fa61d8436087e50e1619642468eff232238ec6fb81af0362371c6ce929b23d209f47324eff891a38e477f939183624aca942c2150012050c0f8923d0306035c9708ec6a3cb00240c1938f2656062c0a1924f039e019432c81eb0b860ca415b80c5250a1b043f286dd0e164cf40c6801304d647947838f3723221ada8f2c18323c94e3e06b86590b964e7478393ad26614a160d680092656060c0c581eb0b860adc1948143249e073c0328659018a1b043f2870b267a4a147838f3725db39148c881af03623c646e78da50b0247a413e8268a50b170c8f2c48d0cf23ab632c91e48b87196476e8ee72322123476f418ba5be1234750418382860024995924f039e019499e928503063894706938f057203120c1cead267a002499586590cb6060c0c58c830b8607bc74b8ef1272649b62c08ede8b8719640c1865b0316320c936933d028607c4173c5af04c5062e0c1926d1d5a073c0c582e703de38748c78df285cf49b4942933d02860024995924f039e01940f8826305ce031415c939901fe379a173d395031749b4942933d030a4bb40f793992721060e0c1926d1d5a4a1499e814300124cac92781cf00ca062c17380c5273e19640f885c304c50b9e9368ead042a050c004932b249e073c36087e50dba063c07f82e71be5062e0c1926d1d5a4a1499e814300124cac92781cf00ca062c9cb80c527324e7e0f7939b9d2e0ae4778539980124cac0a181cf019e019432c81f104c60ae47168de71d4211d4246931b1d361b4c20b87bf06fe1d8c1dc53979d5a073c32c86bf0fc61bb49ca84b503de1d7670e92bd02b21d729cac6bf0fc61bb493682150286073c32d81f1247a38cc9ca923982b248e40fd5395a4da4a1400480d701a6033c32c8e01091a4ccc6fb526d9d5a4a1499e814300124cac92781cf00ca04dc0f592bd1d2e3bc415c80c50d821f943b4939324da3b7a9c9c14300124cac9279285039e0194756933d1de23a5c15c80c501ae034c06786592665060e0c3818325da07bc99e92ed04c607ac004932b0cb24e442e1c2b91bce3a8423a85c31a1d4e4697681eb042a002491e928502864cac92781cf00ca031436187d30da238cc6f7931b08ea3b52976c1ad1d5a4a1499e821502860024995924f039e019474b8ef11c6a0ae40d781b1018a370c6cc86c1253647a43f28e5704fa1a3c38592ec9ccb050c004932b249e0994134820b1cd239942c093a8a71f4a1499e800901ae034c067865926c24cce9998416a71b09f417553898832104a9bdc15702814db66f38d891bc247a46cbc20b1b2d4c6e032815902813ab60a180092656493c94281cf00ca4cf499b80c50d861f4c36886bf0fc61bb498d8ea51c5a4ce4756825b0cf23a82756c6bf0fc61aac10a8009265601940d6929b1d5a393298dd33d26364d840a180092656493c94281cf00ca4cdc06286c10fca1c2c194937b04ca09f49b6537b8012035c069820704a54db610a93638196035c175536180124cac0a19349a5ce4b94712440b8b02102a99dc32722d9096e0a18009265638340e7806504b54ce6004932b1c5a050c70681cf00ca364c0d886791d42096e0f68de702b24d4412d834303f54cde15b93aaa637033c32c8417006e4c6a999c6c30fa61d841bf803700ca4cea942d33d076a00249958143039e1124223928b1c4a3a941318f371e5647b477881ed1b520ca47248e050362463e0ac825a9d7f3874722430fa47a3b52173d23d1bdd08560048143039e035c032830f1c1e085475581eb03de002c7178deb1d76173c970815901fe14d4757844708ea05048c783be842b0c3c06b821524e24d2210ac00926560c3c74982b70286383c1948d47249e073c06b80650cb2196c06286c10fca1b74385876905ce3abc8c88eb108064b847608581190609ac13484070cea123c109c215042616848b64403856e0ca400a80170326100c13542e782860024995924f061e3a4c15b81cf00ca031436187d30ec2033c32c92851d7e0b9c1dd837f070a4dea173c0d70a6a14e4173528582860c3c707800926563a4c19481cf0cc24c547608e2f0cf23aec0f68deb02b2096c0d681af036236f46ca939f054647a2187c0d70b960c3a2dcc06525090c3e2dc8009001638d499980092656002c92f85b90286493c0e780650cbe196c724921d018a1b0c7038e2d06f61f4c1948c6f0ec2160418753338b7239240328143001216e4005932b24be38d492781cf25fe38b42c0921d018a1b0c3e98761061f487406780650cb216f471d9191082e38e41bf83ba86170c3c185916ca663464478c52ed80124cac74b8143249e033c03286590082082c00c826706fe4b8e2c08c868b73002499580d7019e196432f86610b96002c1bd92e30b720d947788e97263600dc10b841705463b7c2c08a9c8b73002406b85cb0016197c1bd92e32656497c0a186610cb64bb42dc8e251d4a499c151821726370024989c0d701a6094a2dcc14300124cac92781cf00ca16e2976c14300124cac92781cf00ca3bc42dcc5b923e14b8e06b85cb05b64b8c92c8ef0a5c70b6c32d8acf05b6035c2e5814300124cac92c937ca5ab0564999528ba5163c3c2208f1ca57b3b9c0f68df2a4ff1afc0625269a3da3b7a933c36506522d7292fd3b105623a5a004c0d70b9600228f3d24f1c1a08342df4e558cb2) (ReplayFast.packedGroup 6 0x39f407284c69dff0394223853d0b71131e10685c90a6a131c2df4ec78b960b1c155848d0cb23c4c8c892f903ba022475a8f0301ca111c2dc4e95a5f216fa72ec3611dbd366e32d809304f600a46cd4e398502499a6cdc6610cb6024c13b827b01b208646cd4db180f21c3e0a9814a8313062438782d31b623b9a387c0090cb636c41b08ee68313061c0c4808900ca1c3c2e582ab058e0b4c166838b1d2e1aec75580dd007a0a04949809a9c6f00ac06c4e2985a60d826d8c32902863a82387c3290e1e050c0c54d9b81da0aa26cbc65b01260b3413d80370cb2105a63ac5350b7d1c3e1948447091a0224032865902863a6c7168215012a104c071803d08324a540c1c2ab0b95050e16685ca8013035c0a1818301ba00246c58e1b23da172c9b045779e6e11d470243fb8cb23b9c6f98ef11dc6366423a91ed24da343a1fccda523da3c8a1c5cee71dc636642469268842b3a846c98e9d091a47b474d4009830603940718e2f001248f471940098306038c06e8d8d1c7e47b471d8009265638b499e8e490b02196432d8e35042a0ca41c18c831c6e0ff42178c74842b060c07180dd1b1a38fc8f68e3b00124cac716933d1c9216040728e2f0176050c9278e3507160ca472281ed1bba03fc10a8e29042e0a64926421580ca0104105870f04d5060e004814301ae19640c182151c2e4644970936084b7381477880ff0652064a10ac3f90306050c004932b249e073c06b80650cb2196c74a81ef03da397499e82150aee464412d83fb0dba1f9436080c51b624bcc1948c83231e170472443fb831e064407f83291be5096e06b8009030607bc72e81432656493c0e780651b36096c0624215a67a3a540f681ef07f2060c0a180092656493c0e780650cb2196c0d68ec7042a365c8c88db125e603fc1948c830326170436f8e491d5a1f4c0d883fb0d2636a47958c73248a47826cbce3927224a2a10ac1ad1d8e4cf406b800903063a540f78e5d03da0fe410a81432656493c0e780cb00ca196406286c10fca1b7438587691dfe365c8c891e501fe064c1949252a3cb37cc6fb84030815365e76e83291b2d3b1e99e80d70012060c74a81ef1cba07b49958d9b23c93a56004932b1d8e4cf406b81831cba098c15c8215247a3a52763d33d001208540c1938f07f2050c995924f039e019406291e9247a07ac1318ec723d638cc32c919102860024995924f039e019406286c10fca1da435f87e30d560fe46f78159243a102c764521d80ca001c03c4ec783063b1a8f5c00926563a528f4c6c10fca1da438586dd249e073c32c91e90322063c00a8e6506523b74778919108163b7a8f4c1cf0196033c32c81ad1cca3bfc8f48edd1c6a46440d781b11dbe370c6cc858100b2102420c80b0a3d3196432d83291b2e320c8c886b78cf21ada77fce491de247ac194827d0326004c1324e659d2e1d7675086c98cf23a92134c6c90189084e1948581091a123c201826904d6101c6a6867504251abe700848d1bed0fe60c18009039e035c32c8e6503de07b41fc8e5d0eba3bfc2bb919125c24bcc1948db1231e1aba6d8ce05088a37da2bbc1ed03de060c0a180092656493c0e78e391bea15dc0ac8db09dff4cac74c92e11b35397672e82b705723b749708ef09cbb4cac74b8e9925c24cda3aec3f91cca07b40f7818302860024995924f039e035c0328659018a1b043f286dd0e1615dc8c892e104b61d740c6801301fe09ac9288e048ebb39941fc825b0d7e1f8c37681ef096a073c32c83290eb9096e36187d30da21afc3f186ed03de00249958e9704b638b22bbcdf51d323b7407f935687f339940f68577267a0fe4357d21d1c910fe6004932b0306366c0618187035a08540a1924f019601940d781b107f211149598df71b8e36740ac929b23d2397c13e80410416099438687d30d5e01e21fcc1b1018606140c3865b1d5a47ac6d4840107f209f414c8f2b18ea09a473492450e1a38763e986929b374b7c2228ea48aef39940f681ef00124cac77f85771a974cdc9cd45779cca07bc0f68eff030e06b40c1821502860024995924f039e032c06780650cb2031435f86c10d861f8c3f287d30dda1b7438587690da247946cb91910aee392470e8e3b0806160420382690832026413e80b51b1915de0c28187035a07b40f78183042a050c004932b249e073c0328659035e06c46cd815926364d4422e84d109b6080c72e921f0aee15fc2c08edf1a960c2a90fd2ff24a539766a78ef11d5a4bfc2c1857b0615366e6d68d8925364db26cbc1ad1c7206bc0d88dc51b364a6c8f48d971cb947960a180092656493c0e78065018a1b0c3e986d10d7e1f8c37682151d2e38b46f38ea526724a6c9d04eff835a060c10a814300124cac92781cf01ae4b8471c8df51d323b740d882b71b364a6c9248e5c9ccb060c0a180092656493c0e780650cb6062c9c791e503e24a1413182b9018a1afc3f186ed1cca3bfc70092391c893bfe73280092656060c0c5814323ca07c4942826305724e3c92781cf0cb2123490f91911c763bfc6fb521f8306050c004932b249e073c71c8df51dff056490f4e6582860024995924f03064e3c0e78065031647940f8928504c60ae406286c10fca1c2c32c81ad030e39949768f069ccb061c0d6814300124cac927821503064e3c0e78065031647940f8928504c6)) (q (ReplayFast.packedGroup 6 0x1aac03d80050b7d49a678386791e1d497673a92511de1495e73582131b21494e2ae92518a8216bc696524d9b32084c74b5245a5563bc291cc0c524ae05020c2c3490309489e32d81d106c238d2902c2c52409487632c91e5812a105a8f1d1e301b1463e2da928ea2ff0acc15e8e6e9e6b0c34766c58118213abe03882c301b138de71682131b1936866d082131d3931d619485810cb62b72495c0950cb2105c1c7802b0826198416186c901b203ac8bf46c786ca31ba2e1c2c30b9513260328c748313076c0448188898f0b442e543f9840e16fa1a4c00924f109ae36187d30e021afc3f186ab1d4a024c9948e8f068216cc00480650cb60d2416082091ca209ec1248153005200cc18681491c09083e186920e83170ac415d8e6e831303fc18692b8830b19640c4818b030a4644783820f07f21054773826b03a23912135cf3704d60ae4224808900ca08342a085be882b0fe404481db065210521fcc0dd07f1105679b82b90cb246447838449012a019406286bf0fc61ad420a8ebb1e4647b469f8da4882b19648c88f371e0e112415c8065018a1afc3f186ab0d861f4c3b08701082a002416186c91e45105679b82b91e0e112400480650c0e17fc32d8e870aba08342a0825112560eec18680071c0201e40a9814e841f06240c58f370cb206148c88f07089202540448ea126523a1c15e8541098e083c77381db0829131e0c58ea1030a039490e82c11d75105632c91910b723c1a0c2c18b030a038c72243fd8a7232221c5ce871e6e181c2ff865b1e0e1574187c5411911084e1609370830b06240c58f371e3211140c28ee7041e3a842c0821304d73a1c187800a842706240c58f37041e3a8404481810cb6084c75d92d709922b72109c0090cb60b148c7835c841f002432d9240830b06240c58f37088a022403281db057e031436087e50dba1c2c3b481852656084c75041858312062c79b84450112076c03282bf018a1b043f2870b1d0e0614750858106520834135418583163a1c0c48f37088a02240ed8065057e03142478d4d030a3aec2e885d31e463cd410783cf1e0d08462be916c841f111404481db057e031436187d30e021d841c285410b7e0f04127820f042218dc8b6418581261b043f2868f0d7e1f8c35a818b0112019432d82c126e209dc13d8da504fa081c01e8e5d01360ff40c280188317062400484c7031610542e186c701c603741c582cf240a002a363c18b0312131c20a85c31de20ae404a939d03ba02240328659018a1afc3f186b50d8e002c7558d3f07151b1e0c4818b098e10542e1800905861b24771923d1d99170e0ee80890b860b0c92285c305861b1a2e1d2510b861b1e33c939d056e019406286bf0fc61ad476080950cb21b1c69fc281271239722e1c6791c6d10562638189082a489c2e180e501ba0e2c16292388b870624263818b082a489c77880950cb2105c1bf82ab23224e740ee808900ca031436187d30ec2170c1628eaf23ca150492645c383123bc403285c31a7e39d2913c0950cb2105c1bf82ab23224e740ee808900ca489c062925181ba19e436352278cf21b0c3e98761273a019478784c5077110562638009082a038c0729239240b1b2471f44158316062420a8659098e46449ce81dd0112489c757939d0112077477882b900ca031436187d30e02481473a924da61a39ca757cef11cf64b5c7575227882a131c00492270d93025432c86c8a44f002432d83611dc510560c484c70316077404483290cf2105406e86c6882b3a3c10682b70cb202549ce8065018a1afc36087e30fca1aac38582651c6e3b0477e8281071e36a421584149c6f196404a80091e561b260798e37082d062e004865b03161b2499591fb1d2d1b260c4818b1de24e740ee80890d92489c15582cb0582170c73a8eab0a8203942dc52278d92131c32c80950cb609ec01b8416a3c316bc2da928f030e2a0a778c2631de11b260c48ea51cd60af48f0418b898e062c15586c90582489c922c0e5247347a48f68eb4a44f062432c84c7012a105c1c7939d03ba022403280c50d7e1f8c35586791dfb019477e870d808601ea364c1890d91062e263809503124e740ee808900ca196490e870d00e24cac0c593372666031290fc07104b1487604a80090cb6036c06e821504f6486e01480d88e1b06241a085b3098e4e740ee808900ca031435f87e30d6a19e43864e5d807a027a386c0950112196432d8ea504ee09ec13e8037043210547348419244e010404f8da8898f12340c4939d03ba022478e8e5d24363a6c3868edf059e0b1477b84c68e1b12340c4870ca43739740c4848d1e3a0b2c33c8ede9def038c71d4e5d83121234004865b1cba1c3633c8f1c898f39f496b8eb08313022403286590312131c90d80951b2e105c750838f1dee010c79191ed1b4a03742e582ab058e0b4475d8e8705020834132807b258e1c3290dc4c7031202240328f190b960aac16382d105a60b3475d8e871dce3a84072820d03b647ac20092fca3d7019474a518f86da3b52763c0092435131e76385cb059a0b4416382ab01a212340ee80890cb2463c8c891ed082e0dfc8f091e900ca172429a91e5098e39ea8f2c065088e4a248f251e981ca03746ca51e580ca49728f0c48d03ba0224032821525be037401e84470779463e16682d1058e0aac0328e9b1d62) (q (ReplayFast.packedGroup 6 0x181c2ff855d1dba1504696426b8cb619640c2826b069b000c07280e31c5e000c06e80e31c6d02be32c86070bfe196c75a8ee31e5636841948679190616042de8f1319024644366855c80274dac00180e50012196c32c8185002609ac7554003830a000c05792ab0005096e1b28c688007000c004865904b61aec6a442678b6e0d320a4c3650699040e32c8e768203196432f8ef106f639241b28ae6816b49c476040139d6a3a4c1668d9a800706140018013015f098c32c85af1641004e00182d31d8d000e0818101030a022400480650cb23644001932b24be031436087e50dba1c2c3b48149080a10540098ee31de23b748c88edf1a9e16042058409002a005c20c818f04ce06b413e82811b3203b405a4013a4be364404486590cb60ca4492819303221af400980fb035a099413e828104fe02bc33c92f2882b10140a48d9101120194081810100064cac92f80c50d821f943b486bf0fc61ad40c28659082a3b8c77892691dbe02548f68d3f1b31105620281491b22022403281030202000c995925f018a1b043f287690e161b740c280090cb2196c19489250326064400980fb035a099413e828104fe1af40578679082902be6eb8da91cd2017c05746bd8cb6196464185af1e551016001932b1d2e096e08081850307197c2db837b0699052626380039b22040c0c2808900ca19640c185b3018a1afc36086c30fc61f943e986ab0dba1c2c3b487011dfa10140018ee31dba3bc48c88edf08160e0c1e28eda800706142d98d910112196432d83291906064c009826505024acc00192c11d1d000e6c88089030a0ca40c9800301ee196c32c89230012019493e80770b6a054c0a4825a880b3bf46c8808900ca060c2d980c50d7e1f8c35584051dc63b741e2870d1db510160c191fd1dfa36440448065030616cc08181850d7a024c38c85b50206022403280c50d7e1f8c3558ead080a01ea35ecefd0306061475283490d791c6604980c50d7e1f8c38c865b0b7e081c2db827904fa0b82057c0ed015d3bf62ff81830c0e0ed42ae81850cb249740c18efd23fb3a3c1a486791d0d3bf60c18d910b6617fc30383b50aba061432c9251030a47f40448065018a1afc3f186ab02060d2477e8f371dfe0f6c79e51fd8bfe181c1da855d0cb23a049288f2a8307060c6c8c1db03a238d20c1c18323fa04049d88103030a022403286590cb6031436087e50dba1c2c9138e75065224940c98191002606b4132827d050209fc6c8929d1c95489e36187d30e02019497d51fd830a196432d826b1dc5060e0a181831d2e076c8fe41038202061400486591d6a489c97c8ec1020649bc994d329261a3a4a994c2cb1b35040e0058e6f02063b0297cd227068216ac92252278202489c1a492f8a44f040475581db0286489c749531b86520c34605526f8cb249ba986c581164110160448065018a1b043f287690dba061401d8007000600f4202818f261a36a420c81ad04fa02da986c08900ca06142db91f0a5f33aac76086791d75489e044806502024ec406286c10fca1b7435f87e30d5609740c280090cb2196c9af8923032603dc00180ff00f21c3c6f551fd811239ac97c926ca2ff3aec23a8dea925716cc8bf91fc84d70ca456b4101830a002432c810100e24cac161826b1256172c9ce92271de2111436680f301b217044c85227a73a4c32495c2c3076a110422386cd0d924dac94546cd8cb23c8c789892b09a909ae08082c30012489c08082c30012196c1b0826b02020b0c9958071030a00242e5932926364ce436653299dc63bc407986c92652036299cc6590cb64d42366c6cd1d491af633c86bc84d7040416180090cb60d8413552e1818a4a24360426b82020b0c99581850112002403285cb1a96031436087e50ed24ce4970808900ca040499582c30b96352c0628071030a002432c865b04d64d4619489250cf203640798f2aa6733a5c7718ef10d9249a476f426b8cf209aa999c327266315f42ba916ca44f076c91353299a9e3b7a98dd32b261b061400492f38cb2136435ec6590cb63c1c7508f3723220ca435e8f18a5c31b043f2876902024cac0048659082b13640c280891e6e3a8420a8f1924d30e142055255897e343a929c1db03ba3b9a91fc009058a196c1ae836d1c65480e92a80c487130ad48fb410182020536004923e8203061432c810107124dac979853f02990e2608080090cb20e246a4c4d91dcd0e260808ee301e6352473a81850112002403286590cb607749b585b31de2031436087e50e161da429f8edd00e6464476f8d4f01b20b0474b820d0711353e32c80932406264229fcef11cea040e32c86070bfe0ed492941018012196408084d90cb24dac9ce8f3708921114998926882030d249b592e103b60224032936b0b6603140c286590cb604041da9191020614fc19486b7190514fe03980090cf23c8c750840381e64a12081c1db0112019406286c10fca1da438586dd030a196432d8f2b04d63ab40798329041a100c20289250322099420c8099035a09f405a8da8820316cc0c286590c0e17fc2ae926924a21b043f2870b0dba076c0c280890cb2196c79b8d4f04d60ca41068c83032609946408677020604042ca853f22d94bf679192ed8cf23caa970ce870cf23a3a944c7e50ed14a1604982c101b1104e04a8412a4db019406286bf0fc6) (ReplayFast.packedGroup 6 0x31435f87e30d56487401a838f1c2a010c6d841018cb2000c0048dad015e062c32c8013232202541fb80030012196c080926f1c2e39ec07291f30356041c36a4101815e004c32c80950012196c0808349835600d420b4101831602d41fb800300ca38947078e0b254a1124072926d0d3a003c12540b5800600240328d97243a00d41c7915b1c2a383c7058e0d0086039403d86ab0fc61bf497d401380064b9c00980b526561b348f986bb002602d499586cd0cb2196c04880090356041c0578da923e64cdc03281011bee371c74d803f02ae022c1a480c5273a0d3626c8f188693019435f87e30d5601e2080c013016a4cac36686590cb6024400481ab020e02bc6d491f3266e01940468101018a110c22291f48203000c973932b082a019435f87e30d560d242c081011b710d2635f87e30d5601946eb8101807e1ad205ac003001219646d680af00260d342d984c90cb2196c04880090356041c6d491f31d5a004c2d980af069a132400192e70692102c05a844508020402205d2f1011a196432d8091001206ac08380f71b5247cc03280c50d7e1b0c3f187d30d561b4435e840b0b6e4e9c6f28db70d6b055c03b45b7811a019406286c30fa61c0435f87e30d6a09f400192e723e216b42db85bf049e0ffc0028209061a027c6f082931b11102e0328deb1b7a102c7374349924a0d2449144c98006002471286cd1c1e386470b8e0b011a111471b80e500064b9c03280c50d7e1f8c35584c91bb20c342d692028993039400184c9020a36bc42f815b1c0d13260398093000601942648e5100ee382401d8043043200e41c68e1489930024039870e869b004c057800325ce132499586cd23e636a435d933706920d322bbc36503f50d3636686590cb6024400481ab020e03dc8f983b52516000c97380650e0a023406286c30fa61b4420a834d0b0215dc9bd8dd6869b01946dc834d1d41105620a8e048e0b019474d8df71b8e3c64045815708ea48e2364ceb11d26160476044c99cd2196400484d9002616cc05784c9012247cc6d486590cb600240d580f7020e0ed494580650e32031436187d30da2368400980af0b6613248f987190cb2196c0488009035603dc6d483b525161b2438292f104fa1c3238cc5ff076a181c2ae808d1e3a37dc78c92a908ea25fa386c3b50bfe181c2ae80651a7e47c42a0928f0686480a382ceb1270e37ac8bf808d25711b262648da9076a4a2c03287190eba248c045820d255216fa264c0031c4a000c1a4870c8027131c73480090cb213640578013012247cc0048da90cb2196c0d581070b960b340c58065099239ac9d38de51b6e3a1c0458157257647ba264c0af0d92004c04891f3001236a432c865b0356009c08385cb059a00d40c58edb0daa0f0c2648e948dab37d473b8dc48993083404580650a6a132493e84430e0a38046e78795061a055c36a4edb9b7239dc6f340138316000c00486591c32382c26c800302863834106808d1c1e03940098e1f1caa47aa763c48922d91b2626386c923e639a40578da90cb2196c04880090356041c0c585cb059a1c64756ce7d1d2b37dc6e38e77861a055c9074e698006002471bc6591b5b13640094da981c603947174719870a1104046818b0cb2196c04880090356041c07b91f300ca031435f86c10d861f8c3f287d30d561a3c368870104d61c646d0cde51b6e4adc9bd47198cb2196c04880090356041c07b91f300ca083400c803f1b5a0c348fb426b8cb2196c04880090356041c8f98db91bce09ac73546c98006386426380af0006383c004865909b2000c70585cb059a38341068441011a0ac4072806500263a5235bd3b124be3a4a135c15710bd02be00192e70012196432d936b04d6384c7788091035600d4971826b015e0b0474b426ba6d6002435b932b058609ac36446b78006002432c865b0d6e1c6404a91911b37105c70b803503551c6635b936b0b66002432c871904d6136416086590cb6024400481ab020e03dc8f9800325ce01940098923124a4b7c73e8df71b8e08341868157027e1b4c3df87030b5a0942492c6590cb6024400481ab020e03dc8f9800325ce019404684450b0239ac6dc8de702ae0c3409f86d30f7e1b1406280e31c59248e00180130cb2196c04880090356041c07b91f300ca3a9479b86bd01164e7436987bf0d8a2494062471980064b9c00480651c4a382c70c86cd011a11149ad821324f238246c58013041203742d685be8d6f002432c84d926d6000c00486590d6e025420b803522b61c6235bd36b076a16cc00192e700124a2c491826b05821d7404586b71a7d353e33c8f189a7f196432d8091001206ac07b91f30006004c70285771d1e0c3495c892581c63922491c0030e333894386c6791c3d09ae33186590cb609aa366c00326911b2600192e70012386c71286c925c91af60328e051bae102c74746bb83be38146fb84158b02379a205c30d259d102675285411cd50d3623a937a84d7024490c81ab004e041c06c80eb0399061691286aa815f000c00486590cb6384c74b809124ea06aa009c1df03c638048f98e1e8007002432c81850006036c0728013015e47a475a808f23da3bdc135932904c509ae16991e2815f004c00180e3247d004e1a68009030a000c07280dd002602bc32c826b1b323bc48f6930d1dbd101673a8ef10cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x292494a83ff14810e2e1878663042617fc26484170012181c330814d08760f5c2aa869e861f004c2d884c9082e002420483d10812181c2ff830f07ae15541c58329231e19843318e8f1c0a0c3408183cb086916c638284c9882e002400981ed09920f4435d44c9802607b497e8417a67a004a202ca8b02e60ff627c84d08717032c06980030cc6196432f8d6100a21344041834988fe13e2187c6630cc210ec74e83290992040e32c865b1822302c1ff8c048013022400981cf25024dac94585b300123b7c73a8ef11dba32141c28541020637cc07f830f0b023a5c926935b1cae011c00c868f0fca1b043af80c524f6037c75f430f8bfe39d49b58ef11dba15040018d6b0c0e1574331865b080a32240c38a831d8a071c0b68ed8820739d49b58ef11dba15042ff86070aba198c32c8137257a38d424684050b023a5c92682130362072453a40098bfe004c9b586070aba002473e8f1d25521b349b58f1d03da353a004c41700264dac2d985ff0c0e157494592810112073c06b80cf0cc6196c0048103061e09749ad821304ee09ec0e4827d040e0d241c58e7b1bca38ac92b8e4b070a03fc0d8804701be00642d8809a87170c346fa8ddd1b12150406f85be8693000c1c583491cf6357c29c926a86930e2c1a483e91e150e2e32c865b181e313c0c38a468693000c6b88d511ab215040d88a46861f17fc303855d0cb610241a483e9061e39ec7358e8b065216041fe41038bfe181c2ae80030cc6196432d8d811d1e381478783e9061a3cf429e8c0f189e4df40c382130392291a004c01326d6035c067865f0cb607b435d838b1cca09ec08183790012099a20bc4171e251b366fb830d0b5e317a20bd36b0bfe181c2ae86fd082e084c79583491d020c3e186830f0652379a1a4c65b06921b2e1948ecc8813000c6b083290811105e2ff86070aba3cac74086610cc610ec20b86cd0d951c160f880128dfb004c9b580d7019e197c32d81ed0d760e2c732827b02060de436ac267091a3c8a34fcdfb1e561a7c36585ad2559040e07781028d9719643658c4e8d9b150478146cb98be0ffc61640138cb6004c04982c104f600a4365867581de0362193c3270cea45b2365c14d0d7b03cc06c46bb8006360435ac6791af91a7e1868e808b63387435c4103805200849624101a526027a009c10126d64d2400981030b62102e001840b1ad516c632c834d0652196432d85b10d3e320c20a8581061a3a3a34fc5b10cb213642dbc48d0d5e0c3474345b18652196432d8c0b182212342c091f48207004c9b5934902063b7c7788581080a123493c8ee6820717fc9b586070aba004c9a481010cb60ca40818e7d1bee3c74954830d181d040e009936b2692040493c81028a7f28e41a58a4a861f196c1868df51c0a105418744c99d02105e1868dfa8813000c32d8d5f1aaa3cd46c041038716040a1a4cea51a8a196430385ff0cb63a642ae8409181e313c62f8327091e19d499843258cee0c9476341038006196432d8d5f1aaa35ac8bb931a8203004c9b5934902020d24081840b87a23b8a081d279076a4d2420584170cf2040a20bc3290cb2196c2c08c83091a0f4494f440b87a23caa080c5ff0c0e15741a480ef00de198c32d840b1dbe39d476e8ef10a7e15042c08c89030e2a0c946810088171964205834d9e3a19e41a6440b8cb213641c5c3290816160433c838a881717fc303855d1e1e3cdc246840b07d23caa205c6590cb60ca433c8c811d1e14f479e43498006196432d8d6b1ae636041948581190649e48bb414d800635da009d36b002504060e380b582c2020a009c65909b23992004c48d1da9000e32d8009002647ec00486590cb602d404a83490026000c004865b0202490470641018202000c32c80b523220fdc00992e70c0e17fc20582630aba4a9434f8a9b245647b470d40b58026002432c865b029a02440d5803324e605348f98013081602d4131426b8f7e1b2a05ac0b500064b9c79385812401053600980090cb6490400980090cb6053205ac01304d6105c05a80091171105e009800901c648146d440b584d6025400486590cb60d2413581010cb24644009800300ca181c2ff8e0b1c2e383c15780b504c61574224854123ce226c96d426b8026002432d91fb002609ac20b93851b51105e07180031c0d09ae00980090cb609ac155836084d709ac009800325ce102c2d8826288174aac009426b8026105c165826b0116023474d426b80064b9c08080130816105c16582d30d92098c03280c50d7e1f8c355826b0b024b5c73e44178cb600241b080128817040400983410006383c70c8e0b08161114922440b8006386404680130012196c96d814d9c521b32080c14d002502be16283608027000c00486590cb6004c7098091035600d464380030026384c32c865b012200240d5802700664b9c0578e7526563a5c2c091511de102be0018013260e02bc0e98e34815f02bc0098eab00064c1c70986590cb6024400481ab020e370c0ab8da910be1aac3f186bf055e023403280c508863522009c0af0006002432c8013020201c499586b7098e36b432c9191012a000c004865b1b36196404a80090cb6102c1a480030012019432c8e0f1bb2493c71280e50892031436187d30ec248741bf83b908ea136470f440b8006002403291f31c1e493c71280e50892) (ReplayFast.packedGroup 6 0x198470482a304fe2a320edc07123b10626009800926564dac9a4418387aa154a0b4c21705a2481a009c009002605a426381831de23aac0018d6b07d20c2a0c1cee302d3197c009837b00124cac32d81691d6238ec74d8365065231bc26385af1e3905a632f801306f600240b4834d07a20024009865f06f605a40c1834d03b60ca40c48201011e05a4194818901e24cac2fb86590c0e17fc33083dd07d20f9c2a9852b042a08fc15180b3089a134211fc217048108562ff865f0bee193c194866304ca13cc2b186c90b020d947244201a656198415283290bee181c2ff83dd07d2154c2958201231e1984152865b1d82392491d92668403085c11f41db8cbe0dec99586b71d4a0f449958e931c5a0d9433c8ea101ce11140ed924f0cb23a6403580c50d7e1f8c3768215011e0804268421580d619e475086630cb20724993821487171114795434d8012004c32f837b02d24cac0c18e9d065206241a6838b0cb2032c26c438ba656197c1bd834d00e2198c32c808307fa196423f84d0869b3a7497683291d7639141b282648313198c32c86610cb6014c028928d00ae4abc21e8a5114aa0ffc5264183898e00220b4d32b000635942638182802700240018189069a35ac009834d0012000c6b5838b02d10d360c4800900060d346b9801302d20d340018d73071600221a6c18902d200241a68013071703bc161932b00e2198c32c865f0cc20bb4175837926961014153434d80063604001932b18ea35820c4c5c3001105a6004932b249e01c4001865924a606246b58edf1d2e38d477380ef088612349b58ef11a9616044c6840b1dba49a43b487e50d82031406f8d9907f6014404181691dc90626004936b03121aea126c443088a3cda0c4d2fd00270b0c03886070bfe0fa41e8855304b100260098e0b00d2386404680091c26062c70792e70cb6381c0ea836501ce062412693491c4a024c22291f104fa16b41fc8278861f024c8b541898012004c7098e0b0316383c70380e703aa387c72a80031aae386c0c48e2507d2174c711418980d2172c2e482cd0a6a479a009c01300123b7c0c4830f000635ac1f48ee2864f18c48b6430f9de23aac185c5d31dd9062673a824d0311096e16685ce849b4cf493c41899c6a07440448ee70886050c75580e700d20abc06286c30fa61c0474b82af00d24bea081c34702050526247916c8027004c004865f06f605247588f1d1c760d942d793028293093406b80cf0cbe00241bd80130cb605240f6818904ee096c7158d411c923774186830e84b709f4133848f0316076c044832706ca039c9818401071615f42ba834d1a863794185825a87173a3c1a6c06923e10c9e7378d471d824e1c187c25b0b5e4bfa12dc267091e196c12d93028313197c1bd818b0cb60c3c0c48e2b1c5a39246ee830d0d950626133848f03b6022432d836501ce4c0c200841500ce031436287bf0e8a0c9c2c0857d0aea3514735830d0312300c317933a864f076c7478ea5061a4992187c65b0d924d7c91441498cbe00241bd81490715099632c865b18d231bc24685811e6d09360098659069a002432c824d09b2052212dc57d0aea0c9c601420189b603a40288201035a113405841498cbe00241bd80130d76096c0a4830f1d0d096e32f837b061e39120a4c65f06f619641b2814904b616bc656425b83b6022407380690316111406286c30fa61d8432f837b061e0d9413283d104b509962478d4d088a01a430385ff0cb6157478383850a820f046368cb90c5e4cca0a4cf37091a052212dc65f06f61b52126c65f06f6196418784d91d75060e001865b1b0235846ac858106521b1a009c143267a00240098e9b06523ac432c865f06f638ec1b284d90cb2196c634824d1e31004e00980090cb2197c32d837b030639ac7378e2b06520d946378c6907fe12346318e87089a13520c1c65909b2060a10ac1db011219647498d931c5a06c407083650402296c52c86f308024c720c8c6c50189060e034865f00120dec0c581db0112196c0c8806d04b6014410a83290716060c2468e4506ca039c6378401018a1b143df874524ca16dc1328ed487173aec187c48d04cd085604b865f06f63a4c7168215029109960b3920a84b7198c330865b054a072412d832904ca0c3c2468e451c723692187c6590cb631a45af836505023632132c6590cb638bc6ca8ebb03621234528425b8cb23a4c6c98e2d1d4206c41b2848d14b1064600186590cb635846b28d5922ee0ca412d4013802639ac19480091cde196432f865b06f638ac1b28c69091a4ad2009c009029a062c32c801309b203a403481db01123a74194820d07161b043f286dd0e16099413e9291061e06b40c8818d01fe1aba1c5ceb51c7e3c8c073938a861f03a403686632522071c08281610295004e32f800906f6198c32c86610876072426c8661054a198c32c865f0cb613d474e83291e4612345288c7318fa31a45af809903ee3632004c65b0026033c06b81cf0012384c70c8e0b011a01a415d933d269238949ad821304ee11147048d8b04fa011c187810101be381a187c0031aae107470a83dd1c35002618780031ad600241e88ee3061f0c3c00480030d2a35ca187c4170b66002433184c9061e4d6c10981c907160f4404480030cb2357c6aa8d811ab235746a88069061a111402381b101be)) (q (ReplayFast.packedGroup 6 0x1f9434746d18fca1d6a366c7e50ded19763f9865c8d971fc432e46c98fd21972363c7ef0cb91b163f6865c8be71f442f9469b8f9617ca00cc69b00311a5e34b80188d271a4c00c468f8d1e0062345c68b003101de071806500ed0e2603483888617074418546c381d2014491746c18c3a4bd235fc09323411aee04991a28caf187c32b46b78c3e460a35ac61f230902de04780b68167023c059452d8c4214b2208c0950821095e038825684ab01c412a427b812609ea139c09304e509d6049827484ef024c13b46af812645a213cc09304f10cee32d833a8c9f187c32744a38cb2128a252c6590949129e32c84a689431964250415180de0542058c08f0161052e037814a8a57188429545338c4214ca297c6210a5d14c631085308ca3187c32846558c3e1952329c61f0ca50cf632d833c8673196c19c41a5812206920d1c091034506a604881a8844f024c113469f800649da34ac0712291170e0018d808b6f000c6be45b1800635ea2bac0031ae5158e0018d708993000c6b7448f8006359220bc0031ac110560018d5e8817000c6ac440980063552202c0031aa510060018d5087fb000c6ab43fb800635aa1fcc2d301b10f0e0b193168717054c98b4077a6b201da185c08901f606bc0c642678f921c520a7c06f029d096612c81b1035e3e7212ccfcb036640b2129c2b101ce0d941704215a4c21c2a101c0730785080692d874283571e543a3418b83be483a081c10325cd060e25f8b82820719648f085b51a5903163a4876c816b01548ca408380a602d2009c7e30db500260628ec90012004c0628213030247cc973865f06ee062c762810301064cac35b40838012004c062821303160914036818123e64b9c32f83770122198c32c86610cb6099c20081032656060c8ad81a901ae032c1298083042e054c15180b3039a05bc101838b1c65060e03691f30c0e17fc019810704a6095c185817905a20fac0c1418b8012091403680c523e6198c33081ab0196020c10092eb03150806331866108760f7421e41ab801203148f980910cc61964330865b0356041c185818b82f20f9c1f08434818b002400182010012000c10a801303164cac35b865f06f6002406283f90616054c0b9820304b2035c0f483fb1c860e2e0ef8eb901ce0d941c543fb88864eb21c5c067011a024432c865b064a06a40d69220864b01c4019825284b30024009865f06f64cac35b80c50122198c90c81cd01d20c9412c8e42864b01c406c82d107160f449454259801248640d680130cbe0dec99586b7018a0c2c0a9820303be019c046825901ce0d94910425980263ae2101c3fb0011031604691f3000635949588d551ab2019c0ef836504b2354c07c8155064a07a46be8443018a1afc36187e30fa61bb43688203028212dc1334325800647cc6aa8067011a196490c81ad03f61bcc3df86c5018a110c26c8d7c84b3000c6b08d651a7a1964330865b25d6041c6a882a522b60a045b08b6703d22d742bd8583064a35f20c5c0090006062c100cd6b07f20804185418b8012000c0c582159ae60fe418581731e2d062e00480130bfe197c1bd826703024b9c200825907f20c2c0a981730bee062c1f4864f0635062e8f9818903160fec0ef84050d861f4c3688215035a0ff407c8dcc842b077c8f98189042a1c22202c08d018a3ad40738e3e87fb077c35f86c30fc61f4c37686d1027e0c347378e2b258615da1fdd1f31bfd0c2e122806d0cc6020c90580cb06150fe6083816d1db2456a12cc26703024b9c200808d031647cc0c480910006196432d8d5f1aca4ac46aa8d59061a077c1b280c50d7e1b0c3f187d30dda1b440d38d53020e06a418c81ad2459069e07c8155027d004e00982c3265601c4004865f0cc209641bc81a726220d36153826581d60bb212cc013058601c400481810c0e17fc973825904ca0d341e8936b07d2154a1a6c009002601c4992803322b6060497382650042032c04181731e2e4cac2e183f884cb004c99580031ae635849b585811b01089e32d933e8427000c6b440138012004c0018d6b048a01b407780831d8a000c6b5820182e63b92081c10304cd004e0048013048a03bc03680910cc6196432d80830402084c160827b006606a40e6931905d9080600491f30c16004c03680ef048a020c9b585b303024b9c04886070cbe1824100837904ca089c1fd83dd07a20f9c0bc8397020e00e2132c01301de0992122c0530489099604886590cb60bb41a680d725dd091604886630cb2196c990420180260804303860b07fa0914113815302da03bc03691f30312060497380910c12101402883dd07a20e5c01c80f704ca39f46fb830d081109960c4841504ca10260ef813f0da61efc38185af1d1e47dc75244058cc6198415381cd05d6035c90c4245802608040b685f70c0e198402a83e907ba14ac04886630cb2196c120824500660a6498f43fd83024b9c1fdcf1307f33a742c08f2a869b198c17682ef01ae0a64185c1cd243109961868e6b0b023a3a081c3ff1bde040c1868e728207040c60a4215861a3a12100c0ef00da024433186590cb6020c545801f00a64c7a0c4c06700d23792009c18125ce0244001865b1ae64dac6c085811ac20b0413d803322b607a435a400980124cac00993490312384c7038e0f06ca197c1bd82d100e24764707932b1c1a) (q (ReplayFast.packedGroup 6 0x1a9e18986430d4e1f8277fc2f5237d3bf6016801d02653bde25c84928eb700f403c93530eb53bc6047809109620722776c7450ff53b9e06880c705d53b9622d8db99b721b12771ce0108d5190630b86409dbf1f8431f4edda03e06d47dc4edb835e06c47cb4ed983663f3276ac05d01653b362ca85bd23a53b262ca82610fce1cdc1964223844608943094ec789ae3b1606584549d8303cc22a4ebf80d208243454ebb811a110c38b41e38576078c9434eb980b23ad6075828f0165068e0f3833503453ac6316867c9d5b0b04175427385820a3410c82729c87165c7214eab88b6124a752c4ff0a453a8630b8e9da646453a74cc2db22e93a5e2ec86a30fb93a5627e850518b53a4e9858492880f16042034e8f83b203fc0c64e8ba6a6026a743c7090d953a1604982cb01b13a0607c80ff1f11044e08987349cfb019c91c4215855a0b8410a9346816f14c42d185a5016d39ee0f2810d02a139de0f383351b611aee19a86ba9ceb0d0412e83389cdf1c143ff878f0dee16bc2c282ef8bce19ea174c2ef019a0ba2735d1af0e9d39a613085af21f9399625980ad0399397623f84f29caf2adc2b38ab09cab0df40f580ae9c8b39141be4e4ba2aa19ea724c4810cad391635e84f89c8713f42904e3b88b238ea71fc7090ffd38ee97b846d0ef21fea71cc4811c6f12c427941358d0a19c2097c135003e04ba71ac5af0cf938ce2cb87e69c5f0d041bc4e2d85960d7a715c0ed08a938a618b86529c471bac0de4e1f8e5a1eda70ec61d0d8d386e36386a30bbd38563de870b2289384e07680b29c1f193c300852c9c0f0bcc38683029c0b183c2984e018dfa1b2a6fdc7770f4a147c2f6846a8933131424c4df788b21ddc2354de78b1e379a6fac347066136062cc8d809be70bcc1a583129bdf1b1c37b858a8e231b6c3884deb9b8a11b26f3c5af0b1137961a0833a9baf12b46eb4de18db61dba6eec777097e37663cc84dc9baf06742514dcf8a1e00e26e3c4b90929371637e87df0c85370e044808d1ade36f622d878d1b731de42364db78c4a190a6d8c2cb06b936be3eb86429b5b1f6423685e90c8536a62cc84209b4b143c28680389b4311b408b81cc9b370234045858f0b11366616d82889b2b04840de4d8d8dee1b1a199c7e705ea1cdc1994d8b85ea0cca6c4c21904e936060468087084135f63ec87b69af74c8c32141bb8112021c0fb81ba9aef1e346b9c7d90c8535c627f858a9adf116c24b4d6b85960cd49664d698de61b9a3b2c0690eca4a0c8ef9287001e092a6b2c01f0475358625991ad01b2023c0e44d5f8956129a52dc1fb14b6026a6aec05f0481356606e80e51fcd355e1c28d558776061403d4d53836a026a1a9c2b106ca0d4a6a8c6210481353e0218d4d81ca01ea0d5c2b106ca4c240d583529a9712c40e64d4980860eec0c280789a8f01440584d458b4e10f227bc47f09e313dc33484f0827f077c186813e9a8701640984d4181960baa69fc04100f534f624384d28fb71f6c23d4c898d860712643d23704951fae14e87ea990b0dcc3384c8381e60bb2640c1b103f531f603781eb01b11f4601e80788e93017c3e8874898eb4d4c04e4c73a38a0d9a637c0ef0fed31a600f922e8fef014c3fb4c0b858a0bb25b0c35701b11af616281ef0d790fe60f783f896bf0e041dc4b5d820a0542545c1eb00de0fe252dd2a70ddd295617a832c94970c0c392874d06cd2636382849092ff0a7c338443181da070c21880b0924b1cdc3f3492388ea051245cc2d30b99217e10d823a8fef05b4917426b84d61a5a3f9c38d04051fc634d87228fdf015491747ed8a7a0e041dd47eb886602ca3f4c5970d911f968c58522848700cc12147e38756168c8d2852a8fb71c042f947d383d6053a3e8c03302651f3e076842f01651f2e32e87c98e2a0da23dfc2d306bd1ee6354867a8f671b2c3d8c70909b91ebe15787a68f533b640a547a781c2011c14287948f3f107c37d86ca8f3b04140a54795810e498a080c087020116fe03485be8f2301a4901478781be4a523c2c2af1dfd1a76035869c8efb074c924477381164d3a3b8c08d24d11db603592d28ed3021c9aa424785ae091a3b0c61f230d1d7e32d9196834f074c0d3475d80e61af2348c1d30d211d6e0438e5c8eaf0ad494c4755800645da3a4c05f04751d1e30f917c80f7019403d407d80ca01f203cc06500f1148e30c8522831b02240c6424980d2092204fc087013d063e044818e832702240c943bb80d60eea04dc0870135101e0468406877301ac1dc43c180d60f021dfc06b077d09460348250849701a4125424f80d2093a0a2c067028905060338140827f019c09f409d810e0272183c61d060d0c1630e83048613187418444718c3611c2237c61b08dd11b630d846c86071874181446b8c3611aa292c6190a49147e30c851e8a431864290408380de020a3a2c7db0f9d1d0e3ed87ae8e831f6c3c247338fb61cca396c7db0f4d1b263f586c88e271fac38946938fa61a4a38cc7d30f611be63e986f88e2f1f8c93f468b8fc61a2a38ac7570ea91c3e3ab87408e1b1d5c396470b8eae1c5a375c7570dd51c263cf879c8e0b1e7c3c847018f3e1e1a37ec79f0ef91bee3cf87728dd31e7c37446f78f921ee2379c7c90ee11b763e487a88d371fdc34d46db8fee1eca36ac7950df51b4e3df86f28d1f) (ReplayFast.packedGroup 6 0x1bc83e80d501a621c4186835f226140a6324912b1f8f034c26b490d906a24347a1806f00da392e0aa8f46921b01bc41a806d1e9d20d641a815902b6404a41ad02902ae415a0a2c25124220512409c027003604c2324c81301a6135c41a806f21de1924417890d1f8e25f2324c0d309ae20d487786491026034c26b8835111e222472591b510d543be06a807300e214d42e6913921e643bc29c90f4a273450489c853b2275450629e8541228520d632683e52249204e06a80d3102620d429a83e50b9a135c2da9140906b204c241856f1069204e2418812a23318c491f4e4b80e601c44848901121a18bc2ad84dd0b56392c3cb482f81aa01cc03886390b96156a40cc68506f1204e417923b10262064342837906821ec48e4481990260354069881906be0d2c26b9118a48b1ec433f52418b6a19ea91dc82f0c92204c318923b247f1ec433d523b80e601c42d5855b0b6a20d23d8c7b10ffd48e61a591c9245b0d9c914c7151001489e256819d038d48863928304a43312b4338501fa03e4c02907c30d1025482e404888f027621c2902c5a50a65480e2858558a40313743c08796a36b11648fe91b5235147f608f91ca86a707541a951fb855e16fa34ec69d049547de25681cca3eb08248f5c2bd0495030e1dd80c3049507ee37681faa3d30acc0709286a3cf12340c951e383b203fc0a251e1872a184a8ecc49d232546ee15a8250a36f01841d94a6582220542519c6c70dee16124f9c6f70f1d146630c87230e1a1a6c3f085190c7d26c651989f31362047c53249f3823604844f94a3393ae28cc08e8bdca34b01bc0368176a347196c33851a18d0e19c28cbc20307e5463e27f851ea0ab17a42f59054a30f12c427a45238b1e12e429185ed0bd216148c2c8630cf5460e45c82628a4712e42c78e6f22f911a62f684690a454076285901ca2ff1bec3d5517d897212428bbc5ad0a0a16128b5c5a7015a0a928b4c3a7075e00e28a8c34b06d145261bb82d70bb1252e30e894a8f8b1cb43e250fd8aca2272836c87906260344067836101a221d41a788a10b9616bc88e50278c72404634286509dfb1b148d78302990f321c03d49a58c2e35ea1b9c37310f125c63ba878108f1231608e91ca86e70dcc77e88c510ea25c480889a4a03b15b429550198c6a14148b650118c36403e17b834f1d913f9e25681c89f8f04ec8364fc381a23cde01792069dfb0c4c34280d1018e0bac1be4905889a13e247ad1550cf9238e08b846e916b17cc457c6fd08d522ae047802d003a024409881ca904f12cc21d4373904e0dca41fc6430fae166c3644373862622bc45a8373107e023c016801d012222ac0998121117740a480e81b11f290dce31588ba862723d47e38313114e241443c8373115e238c17b862b116a20fc455812112a30c1438687e10c85238e457862b116a22ee32187d70eee023c04881c9038a12b408b88211175234e08b88d286e721d478e80d1005e481c1b6837311c63f9c6ae8d6091c720ec77e895086e73c74068802f240e0db41b9808f0126024431085a5054e19c411488e3038a254441d48e3822e3bf431584ad0c861f5c39287770d82235c41088e292a323fc76d832912a13c760478093054a0a842d28f129dcb1b743944e2385e6046c1824dad85e60c126b0c08f01220712482c90510f125de08b81ca86b7185c1a7835a912f159c44b495d9c4619724a8c08f01223cdc76d494ba3121b02482c313114e209e4138efd107623fc13088a091ff024c78e88ff036206cc81348ff9e3a023c0498f91035e3f0a47ac0d1019e02541b0800891a7185c36586c50dfa36b2413c0d1019e00940478091038a07246b08117095a234c980872b0e1a1bf4413894b10422542413c617104d234e30b88d311ae238c2d08ee486270c5c80d831291930ffc2c2482da03e2082413c5a10cb9208622d846c86270c5c408831311ea232447f82f5060a1cac37e91cb12092046413882d10220484410482d823a046c46b4827900e210c08f88508627209c0168317003a04ac7e380930122208448d88d705ee0c14391872f12ba18dc09d900f0625209e41d8879005a0c5c00e812b01a200bc9038fc7104e20b417b809301224524182872321fa403c09d830d12ee061c80c500fa0220ca480751498122238c46e81870276403a87ec2f70e5e1cdc197818712ee422631b91ba905b0bdc0488811105a0c140c38723201e406439b830d065d209e18b80950122209c253845705ee415443750858e561bf4236482785ee00b400e812b095212ac41388e7060a1cac37e91cb12f5209e17b886f060a1cac37e91cb104e025404781f508e23e2c816841d110d420e31b813b023a11e48da846ca0ab11b4815c305203f1c343bf501b811e00b400e8091026207127f3c08f012602441538fcd8cde07227d4c01d005e08ea79bcf37061a403c82a81b51f513f1e067802d02a13cf625a84929e6f023c0489083203206d47d94f358d8e1a8c2eb4f2b9aa20a9a793c6f70e791f1e3e386c69e471b1c36e851e9e3b023c04980911f6a42140da901a9e331bdc2c34f17854a034406382ec9aaf11046ab4f13803a00bc1204f0b9b1a161a783c6c71dbb1a8c2ed48c38b1e166c4614edb811e024476d8edc8d4f18ac3534edb9db640ac0d98fc69e0746dc3fd4edd9dba422276fc70d1dbd)))) (q (q (ReplayFast.packedGroup 6 0x4f460909054a79f016c05853cd86961f2a976c2d70545415682a92eca6db0d2c9b653cb85ae0a929e4c6cb23120c1437e85f108dd4f1e2c9859119c111c637e8470a06308a41815025a04a40c40d88fa6a78b18746bd53c3872210429e0c3ed00ae0fd23e4c7c910014efe1a58c34a77b13fc2c8918b0a4141f6179907c946713fc2c88a32a7770e4c8f253b98c5e131495153b7897e342a9dac7b70e5a463a9d9c4bf13014ec63148d7aa75f0b0413d53ad806a47929a7c0d7269d4eae16581e706b937663c58dd89b1706046c5535f8b2e4d7a9d4c035004604c29d3c2f3060d4e9622780d8a743047c182539f805647929cdc61f0d0619c21b5c36b0c8535c62c88d70a733045c73253978c620d2c33e5395832a07226d0c4b30fae1ddc6d053938e0a1ffc33d50f38a0a189c8794eff8c3a3bfa9c8c46f0dfa1eaa9c7c2cd269d4b5e96b85e30bca162c4f98496a5af1f9c6f7878925ad4e2e11282190a594d3e13d803723c9385e5ec934f17c135f63138d7d1c2d35de3128d77266d4e261d5901ca70f0e64295538586962ee2976c6430fae1c943bb92eca6fb08a41cc8530a373451c8dc91caa6f7481c2ae5371a0fa4c3a9b6c6a11b594d869ac8d2e9b7b36f499b535f8ace4a329a4c56b0a164d229adc4c51a2949262b59248a6b345bc99b535783020d043a2935585e20cea9a9c7b50f86175a9a8c4b9266e4c2c920c62d24814d3e2918bdaa69318e42a953478b6a32e299fc5b51a094cee25c84bf19d14ce68a38ceea66f116c8be533388b635bc8dc846a935f048408f89aea6471164991533180460902995c5f50ce137ae22c8dea96bb2d740be41358c3e04d2994c2190a614c9e2b78554a64b04840fb9273a4e6472a277c44d08fa13ba991c1211bd718a46f55321889e4c7e1d6843ea607187468c8c470b2e4c0a8a1c2f30242450c8a7531d9bce16bc98dc6f70ffa19f298cc3b1047214c2988d1af06094c3630b861b17c54c1e2da8eb0a6071b148d78daca5ff08a4184480f82ea203a6c6cde70b1e363297ec7d70c7d4bee30c92ea837307dc0dc52f9843a0b2413d52f5879e15742b952f384320902977c34106f54bae2c892eaa5db11b42f88304a5d713fc6f752e58c3604844ae52d38c4a35ea95ec5971a714a36991930ea4fb116480c52538b2e163c5ff479581c21e52926c0e724a53cae3358f2aa3d3021c8f441e380d2078a90ac5912519011e023924c8d1f01a434745238b5e148a8f3c1dd23cd39be2c78e6ea10711648414d53808a354a24cc45d093143be0b683188ee70adc3b9477188821dc23b6c2b90ed91da601e87689d4b12b4969421f843e095a721c1e924f913b60f484ec9c4b12cc8774e198b223a9270bc58f22ed38362b08e429c170d2c8e447bf83de1efa3f5c0ed0fd5069e03381a68e8f1a0c3a34d97811219640468e192322385c0458e0d2656382c6cb8e250c0e17fc95e41a98cb2196c0d48035242a47940f38008a49f034c03680730ac6196492784d90b6d10c602c84308d5f0b2435752e3885a0a5c960d2c101664b7e0118410a5b7150434e52d78bda125a969c19d09494b3e0ce92c58946184419f52c38112022c6c552c1819a09d401b8410a57b15042ae889aa57746c418252b7837a04844b652b5811a260c8a3898ea54b4a9443652b3845e0a2a952c58d254a18740468087255b1b1c3798420a54b18742c6808d01164a942d189571b1a379a8b2d16505114a96952861d0b1a26846c692a9811a022c6f352a5a54a219c2d38884a54b16340458087045e0a2c385861d0cb94a7e161921ea53b00cc00f8240a533085c12b4d7d9afa190a94bc60f0ab14a560ac820ea527483403c4b5d829e2d740bf4d5584fe094a34ecd550d3913560f784d4a37708348dd529180be04ca946c39f1d4942362c785990b2e337a7dec59b16fd3b667de8ed921194a2e07782ec9a8f03a46a3528980a604140b0812c8a27144c01c527f867e0d8235fc21d0d7d49f624e84d4941b283450e822f141d15162da867d0ff61ccc3a183110bde151293dc59d0a3d49e6179916ca3d715048f5527789660732929c1b524a51be635c86f9046949d622d846aa4e71ddc3cc84e2a2af19ec8ab8642a3f708248fd52718b2e1492937d1df04953a1e74384e2a4d7139c69e44ed893a0692275c4eb09d949a60e980e71cf9499e11d8530a4cb06d452dc0df14b53ef60da81af1f79498e0908958a4c30a3c17546d58daa08d292fc1e124bb11d40a0525786c60c72929c285013549462cb865c8d1f022c106868ea49f12d4069806f00da00ac0138659081248748ad84750eaa25ca348c30d0d214936142809ea493142c29546a58d4a4c3a91fc5b506963ac291dc70d061113b62768670a39b18fc8a1d1cd0609450610685bea2770ad494b513990ca0b6c43d471b8d9a1c6a898cedf1b5943ce31f869b0fa91d8e3b19283231a4a1c0068140a177142c296478781121e1a2add2890dfd083e15d820e8aaf156c3008556a0cb41940ac90baa1e3189433d50ef8b4e02b421f507d8fae1c941815057804e006c0a981311219355600b80051aa940a602180790da30e8c36886ac921b01bc036890c9f8f16943384a4b85e6292a6a4c3811a9119267e386489eaf416c7ab815921551926814864900de41f482b83172415415e324807121e2) (q (ReplayFast.packedGroup 6 0x1d7a933c03700461434933479b91ce2394a2e4741896e4d6426e83ff0f361d044ed4dd9a69a12dc6ec544197722ecca208bb093b72fb44ed8bb928d611748d4546d896e2fbaa35cbf7096e2fb2a34c4bf09722f92a33c0d504e9519630b928ca8c716845ea546186760cf40499458a8bf0244049833ca8bb516401c945b833250caa2cc2fd05fe00e28dfc61d237d515e16d8ba6a8a3314c6248c3118c212dc8b8544187fe4d62a0bd1e508794ffe5b98b9b1d3232d29f6cc4b18524fae3f3878922bd4f861c78410a7bf0ffc4bb53d38c42196c17e850f0c254e261ff8522a6e312dc26e5359896e37648a35351897e4ce631785af0cf54c0e2c7859b17254bfe2c79450a59f4b3c2c9859516e94b3e5d385a119cd4aee2f483410b0e124c956c25d27fd2dce2c78b72a4e718942da8565233d495625f8c9ea45b060419d51d1a45a19f28d5c5af07fe459c389858504ba0d042f6833d22fb06048af4c8f991e4e5c6144de5a06214ba6dec52b27be14ca68ece97261d341608b92fe9643035c0f791b294fb168c9c44a698c42168ca05498da72e0d2c91649778fce1e2436386f70972371c8be81810bda17a42c592a304ba4aea389c5af0b0a179c33e428b8c3a1b1436391af04ce0c1c389828a8ea3099c3a883668e27025c4bb4421845e4dc43204099813210843898a7d131a0e4c6eb8a6894fb12cc21080990e2629f40ce84a30c220cec1a081c7022e38ec9814a7d87ee02645d084210e2629f49ac4a85822e071a53ec61d282e1b143f3822f235e1e2499b921518a129a604c8ba107ee18743f38789266e2c824b5c6111bca4bda389cba10c3a2dfc680822f12d612b4967871327b125ae1fb933919f11c4e259896b16fe067496784a319de0974308833b06824bdc8d587f91d0a1c4c1ab91451935108604c8ba1173634c41179440813329a421083990c3a0fdc5428b7301322e6c53e93d319b52a161d5842094e318ac9e24a6988420e3c4c685a327ca0e3c8f2498d881e12b49ec92ce88434d4430e83f71b7a263404cca6916e618741fb86c50d9646bc3bc86fb084204848e58a7101322e22538cdad185d1086365870927ce29c204cc099084129a65b98b7f198629a404c92ac931b36f44c693510cb612ac2d18a851f7a34142cd8ba7026a28ac0908b6903ee49cc5c44d059f7a166c9e88a2a950b4d444c68dbd0956168c9f58d050c3a196c36287791a3a04d4542812127c134766de935127d6341430e86c90f861f9c8aa86c50ef2168c92a924923a2472c6518d1d17124f8e2da936185b6176a8e8c121150647449205255950a04849f14d058b46187468392490fce34148aa93ed248136f69a88cfd14fa18745cd859b0d8a46bc0908dad18ad26369a8841307ee26347de859b145604846de498d8b4626341fb93eb0c3a515c92a9360a8af49546835455822e06040e353398fce1e2499c54538452142ca09c55f0a5d4d469a89411895a4b3c9ec85a327c94d46a098413131a188432d85a3096619c4a088fbd26a21a14a28c59b174d4d46344924907ee166c5c99351174950461fb94510d0a341ca088d2ea8a30fdc3449255a49218743f391550f12513c99b8d2d24aa4902a27ccf9288e3412a09c98d27d63ef42cd94131725263630e83f71a462e6c2cd898ca89b50b40e351d1897e29c268ac4bf23a126364c68d14a8971c943c154498f1a1d048d44b738b32166c5b9544789724902a22c7410f19263622e86cb098a26325d0c59b0b2e2e82a21c6292789292e16d822f149551067038c56a76f12e49db543f86964bdaa1ec22f152d4db608d81f326d950ee5ca93db18a550e6629834b195d50de25c8e0aa86b08bc54f4d17898a12e468b5433867e0cec1658274a623185c98854318c0a0ceaa17c18125770d0419e41bd85e6046c95d81bca85b045c6d65311a78a1b142f59310a6e317ac9b847538dd21d4aa15c0e723f5473e8e781811bc9381e30e8e06a8530d2c8ba51778b7a45dc4318eb0a6534ca413a54278c3a1b22a12c22f160d508e8a38cf0a8430d2c525541f88ba33c2457d17710c65022313c6270c5234723d5d18f115e1eaaa0ec4591a21506e1178a8c814b12cc05254198c361b229acc61b17264d645cd54178c3634a49ac8d30a6f718149bd5415823e11b2994c50f2651504e1fb8d76a823186c6bb9360a81f1674a06c39f1dc5502e32d9172a81316f4316867aa80f116c7714daf85e61f346d75405898a344a234c46922d9500e08f9054a80307dc9b64dbd972636f45cd53ff83020cf29fec22f27794fee33c9174a7f317d42fc8552a7ef0bc419f53f588ea3e8a9f9c25d1ae111c623887aaa7e312fc33d53ef8b2216545a153ed897e33ba6e7c5330a5a0ec46e74ee59dca0c2238cc719250d4fae31293c4a7d312fc95153e7897e13729f2c4ab033a128c30686110ebe14c421581c8a7bf183c3af508588b242146d64ee38c363b8a8a7c61b27be1b2a83ed07d229d4f8e30d86c50ef24f868e58d1ea7bf1bf48fe53dda05647f29edc22f242b0bcc181472d873e164c30d86cb0d8a4bac37d872d08460a0c90a52cf895a4b3a8f0c39323c148ee91d865c96e316445b84b3b8b2a164c59d53d9a5824f5e0ce81c89c0f381c32e53d5a7aa167c2ce8b72a7ab2e842d08cde96e316542c98b70a7a7026436586fb0845) (ReplayFast.packedGroup 6 0x12ee33d86810bce0d0425d48e396de16bc64791ab13251d6665f91ab19e515a61b78b6f074a18745cd8cb50d92197436287f90e161de416d85690eb21a5c25a8e0b18ad1d665cd8cb505b633f466d8b6f1bb21874691845b0eb2097414382890452025c296852f0cde0e6447181ca8eb3187419e834127fd15a62af8e1a86df05d430e83a50eb2163c36487f906de258c25a94090b8216bc2b5867b0c6231521b7c3a50b820ec40ba83a50c3a1d642d1858f0d921f0c3fc8dd90ad6217c2d7853107520dbc1a08eb1196615a45cc4759973632d416d85c10b36157c2b586c91a6a1f0c2da85d88b83168c1d58dbc874b05d40c0819d0b821a145348b6f074a1d6434281810c3a1b243fc867318960bcc31888f90b5e38bc33e48f9862e46fc08f8a028ce7187436587050ce51d6630e86cb0e0a25921d2c61d074917060ce81810c3a1d645b786cb0e0a24fc2e089648ce7116c8af8493098a33222e0c61d0cba1c3436487f90e9a1cc43398b8d1312329c62582f306964e5c90a8e0b22a2466c76691750b82075ca1546738c3a1b2c38286c90ff2116c6b7915f09264fb4647867311f125966798cbf22be1174675493f8c3a2dbc1d2c6cb0e0a33f4691845b07491d6658287590b1e16bc4b2893e9327329c9cb8c4a927f16bc30e819d0b46163c36487f90f860ec40488993183a24fc31892730cfa14b41a090f293274e5c2b48b5292cb187436487c312c915a616d856892cb157c2eb48f98afa49e23acc19d030218746918b9b196a116c16d859b0d921b2c3e1870509264fec2b4c59b0bb505d60ba818d16e61c64986856911f22ff22b4c18d033a05d438c930d095a1a5c25a8b730eb215a45f049618b5e18c433d48d38b5e1ee23acc8d3038d1c660ba818d0e324b3c3ac861d11f31b243cc819d095a137425a81c9258a4b04252475f86be46ca3acc71902ea4b3c30e818d033a12b436291af289a316238cc18d02ea2dcc0ce84ad150a4c4234bc19d095a50442524693896a3a9225dc33d04ba161a0c6c175031a4c3469b84bb28262fe225dc18d09762f8c0ba8bd717fa4c3422d8c0128da45c225dc175031a4c3425d93e51a6e3a74a20468b9d3a2ee2313c2f904d604922b4c5af0fce455487844bb9a6e4ec45f3446197f62f4469b86cb0fce1c148aa86db235508ae08f8820831b05d4115818d16450e6e38c856883bb0bcc8df418d88c2116c30e92cf0d961c1437e940708da045c08c8123166e07740c68b7507fe451c5c5418d8c3a4b3c365870508b60e6431386c5235e06b4191868b20321a5c8af839b22e2060404484bb031a1b7c3498e1720391a4e4d186928d2f3394285856d1bc91a2e22d94508c4f0bc4179875f22fa30c20eec39908b6187496786c5235e1b2c38281ad064633744cf899b173a264c1cd9171030207743af818d05e20c0c9be86de88c3187496786cb0e0a33fc6838cc507fe508a115c17504562dcc53893c50c523102116c6670a6508ae0ba822b04590e8e3458759074508ae22d861d1b8a1b2c3628a71280e1bf438291af0fb20e6423681170232048c1158461030237643af82f1261e4e7c1814509845214ba230c45b22be190c987914d28a6189a22fc50b0a5d08ae1cc8517169a08ac0c08dd9229a4e7c987422b91f223ec6b7838307461d64345822b2299108e12e93f6874b4d6c249422d96da08b45798b0b07fe18743658705228e29c4619422d96da18740d68517064625944b08b7919fa32fc1ff86cb0d8a1bec38291af186e0bcc3158305060608b411585090bda117c2308def0d160a0c3ac83a5084514268b8874522be077428480fb0d2d504e74e8bb2a7cb34dc74e8baca7a70b041bd46938d2608ac90a539f8452504a9bec22b0d2537162c68dc50c564df2370c62b0dc137166e285a10b262d629bec45b0c3a0bcc32187d70e4a1ddc3e6830324ea13ec9be4dc5985e16545a646e19b8a49d234bc18d0dc21a5a9c5d19d0c852db65b685a10b262dfa5b6ccc30b2a2db28b7d16f1d554cde1ff93368ebf37643af85311c2f19bc0e34d379676518c5a24bcd979a2f645f083ff1c2d264e66e89931a4a457c69b53299bb21d7c2964d7b8cba1c3418185eb1af53bde22d8ef696df4ca42c9859516dd4ca666d85a1173549ce287850d28b93ef62c78fbc876312cc2d1802301520ec4a0b50f3a6ce08ec702c2fd0671151631885449bb3183c287943286df0cec19e88e905fa0dba4cec0d506bd265609881c69327349422d8cfe82eb05d40ce8963130f135c0678b2092c7168c9f28ea4921311647714175875605d2474c091004a5182472c5af0bad237e036817c91534e2c1b74829a8b20ce2233c4bf23690dbea33945c84e30244017943282eb168c9338a7d02ea18ec99488a911be239447788e90b3612e4939418ba0d6439c7b59105208a445c15d830d02ae03940c5417594d212cc2d18a7d0d12499ca0b8467015205d431d932927a6009c4848131063e08ec298860f2866060448688231bb220a20bac5a324ce12cca0b808f015209c42338a7d14d218ec99493d300da01bc9cf843502ea0dbc19c823b1c0905d60be817507ca0704295860f2865242630e899d12c6261c4ca89091326116c179856521e54ca625985a3282e119c04780a927a65172138d32901aa09c4a2e44678c1a184423385310332))) (q (ReplayFast.packedGroup 6 0x2d625a5c619183a30dc5a58b6516ce2da43188bb0968302642688619168202640c192a3183718bc3188b4e830712e40c14b4196822ce25e4ce0b178b470490a4b41845e12cc0e3811718512ce6a348b4106820cec19e82f105fa09d416082cd178a4e1460d8b38978b2cfc30c8bc717922eac5e28bb189fe258422e8eec96832cfca34861925452cfe317863117612ce627f861916822ce459f86311c1616bc22e87f90f6a1f342118bda986f08bc1454c298c3248ea613c4b9097e27ea60ec4b924a9306e2d782db22252fb62d78be1a6362f6e27f858697ab050c9934bd189fe2f362d7858697430b6c91c4b77895a06749ec84a4813305d404c896b8b1e2e8204cc96b130e2ddc0ce86110eb206744c38611067e1afc12e82710c06183430e84ad02ea2c840a184a5264e0fdc04c8def175b14145964b8d8b222e825bbc19d130e18443ac819d130e184419f825d04e225ac30e84ad164212941fb92eb013125ae0ba8b7717fe2f749f7861b0d921fe40ba819d17d225ac4c34b79825202a40e54b7782ea12b49298619033a261c301860d0c2209c419f833b0eb2097435f82cb06822c842e581c7039212949938117012e0fdc5bb8aa516f238ec59f4b7985b645925bbcbe122ee2f7a4c3c19d130e375a5bac61b17b92dbe3e285de96db1b1c27f8f1896a7471c7358304969b1c9436c442d9abe10b40e44b3ba88a11e2542cd6f13e727cc2c24a6980e603624fbc22f1df924fe49f8eaa883f0ffc20f49f1823e07723bdc3ff073e49d4999877b03021bdc9f9833e92130e7c48449a38c324ff24cdcb7127a9265625b944926991eae1cf87aa92e3047c8154965838e350c0e4496387fe46e216ec45912e105d616e817491f34564321479b82224dd23a0c2db15c51ad6a22914688c3055426f418d8c2e4b4a0bac17508c22fec0ba86b508c206340ba8bf70ae205d45b9946b17aa1e6c454874117d91e6e0ba8be10c362f2436487f91c162ee2230c17508c22fc423081750b5e2ecca3491188ce70b6c573446182ea19cc23083b1031a168c1d585710a56143c286879a88c319cc0ba8bdb0c36118238cc961260a46a2339c1750ce61ad61d583b10b4606342b88dbd0a56024493994690c9119ce0ba8bcd0c36116c59d84b90fce45c48aa896117591706316919e898716bc260c2db1e0d12ee3c4849286df37748cc41758e3205d4339868514d20dbc0ce84ad097650cc0e38021006622a409844bb895a0674308860505fe129c80883170822008c4ca436f8e3205d43428a690ce60dbc2e08b730c3a1f9c36486c50f021e643bc84bb19f2130426186b48977187436287790d921e643f3878122aa1a144b184c30c9e188c31c88f905e612ea4b1d3e71a1d24fe3c6877924e917062e0836f0c3a164c3f391550f121b6c49f91ab160524fe99b893ba6a22c3a2e0c71902ea19cc1b7868514d217046618c2f19ae18c41798b7311f3116c30e916d0fce13ec3c488f89153120c35ac3170d6917063428a6916e618743f391550b8222a40c0893b184e4cec4b0493b96e618743f391551276331c66a84bf248124ee6ec89648b8318743428a6916e61f9c3c087890a1618e48088af7062e170447ccef703022592454cb7315ee187436587050d921fe4454469789060c622e0ccbd184e0e6c4f8456980ba072a261c4830982116c236811f26e22802260cc3d19de27dc1cdc45d096e46a20bac17505bb06744c3869682eb19cc1b781750ad2170429a850b14fa18745b987e70db61b243fc87c30c7a145c47c85af1b3624fc5b38c1b127618c44b0867d098613042eb85db06a20b741cd493fa72e4d845a848f98c3a2dcc36587050d921fe447c8977097206041ff896512c2309a2e0c56906de170430e8b730fce1b6c36487f912c6266c31685bd0a0a19f42c3834104ba0cf40c0893e933b45a4295499b989e32ac4c9c5af272d258e4bb84b907fe50246498e0b185922a64bb84b91dee0ffca048cc08b8319cc2d183b10b8202440ca83ab24ce14ac454860f24e6267419c493f8c3a1b2c38286c90ff223e449f896305e6264c655927d193d264e1a5939725ee16f46864963989e310425f9408927f2ddc67b8c99277e3b3247cc9771dee12e41ff8c8d1c16309a2b4c67306de05d44b18a7d16e6187436587050cba1c3436487f90a1623e449f818112ca15a462849658c3a1b143bc865d0e1a116c4b2866f150a11b24b2d3290a5a0bc481849638c3a258c5b986c90cba1b2c3e187f90e1a1c14a278965097606046ec856892c7168c1d885c10122258a4b2cb731dee34b465693e31725258e1d5852b24e64ecc324493f91f23bdc6568c51287e343a47cccf9193650dc61e48e58d921f0c47248e3a8b21d6619f8e2d067519ce2b8817489773144a238c5e874b047c9ee436f82ea0e941b7868514d2238c5948b6f0c3a1b2436587e70ff21c1436d85af0ce646ac3ac8697096a12ea3acc61d0fce1b6c36587050d921fe43ac8c4b05e618c447c867d20220d04a18467382ea0e941b7868514d22ca42d7861d16de1b243fc8cbf185218c44b0867d096a0d0434b833d19a20974339848d1b19238e0ba855f06de1a145348b6f0c3a1b243e188e5165115a61799215060a08a408b8e170a590dbe1b78b6f074a18742b486c90d961f9c3fc87050db6238c34b84b50b5e) (q (ReplayFast.packedGroup 6 0x67419d834125ee346a09ec09910c604f45ce8bfd045e381c62c413d8132218c59d8619027a2d1c5d384ff060e18445ad8987172a116c261828a860f02641838b9508b612e423481811dee1e345ad84c385e618c43a2446986762d6c1a082f30c623bb48e44307813206745ad89871716115c25f84c2827b2cec09e82f10c220264431861913ee0264431861918022eec27f8631130e2fe422d874505171e343db87fb169d04f659d809910c61864145813d1a5e12e436487e70ff21e2477b8181067631841a091c8827b13fc04c88630c3204f4117865d0fce1b1c38687890dba1a4c12e85e918a60bcc3188469060d1a4e30c87e70db62f4209ec09910c606b45dd8bf90d26060409e4693897213fc19f825d0b0d0a2e4318619033a0cec1a0869318023184117828a8d27067419f825d06760d0425688630c322d643648c3725d61fe42f583f70d2619fa5acc19d06760d0425681c7022e38ec5f748638b3e16445d3428b895a067431882f305164a8c12e84b52589161e2d7896110c6161a59dc09916762f8a5a1c22f0c324f6c179863117921c8c34d84b508ae375a59dcb81045e2cec7038c3e932b185c9d88d12927f29c45f448f18c32167c476c22f1af522d62cf86190d921f9c9de87c30db6176413f8bda8d7f4ed45ed45198c320bcc34d88b50a321f54181851d0c7d189e3158dae827b18645f78bf911e223b46008bbb08b212dc9a684ff0c6e265449f86bf0f1a0e741d0813d0ef21d1431391ca9677167c2c88b7e967318649af48f58c6e04ec35fcb3b0925026635f809902ea2c923e0c8f50f812c86182944b08f11afe04c86bf17f6315c5cd822f0b3e0bcc30c8efc8983164430c84c114651afe04c8b1101321afc27f8b210c3218bc22e84c5167216bc33d87fb17062b1259cc099155d2c8627f859117e23424625862f05e618648b6845919e52806317845d098a3a4c33f49db8066516a49dc5911dba1ff23f8c6370fe24852469c63705e61fc2396c0a924ed1c2e256819d081a2de4a2c46bf895a067430f81750d7e1a148d189870b5218448d68271067650cc1ab835524350bbe25a82ee8d7f06744c3861104e20cec19f82cb0ebe06744c38611067e1afc12e833b068209c4256872d0c1a180c04c859116422f540e484a5012e0fdc6b887bd0e164acc8bb8b988e5b06742c88099130e184419d833f068209745f3862f17d91c6617993a089871b243fc8631239245b41a0935481330264342861f02ea1cb45ac87190c3a234c6948d191402130a469c17501321cb45ac871916ea187c342893b0c3a4edc469493b8b1a502c5b8471996ea4edc3428b4317fe2fcc38c8595062e0de45ee83410c364a8a396c09902ea276c5c686850c3e24ec3968a018b1a502c9ea472d9276186434286c90d8a1fe48d7877916ca12e459c8341098633bc115872d1401130e36487f909722ce41a087e70f121a149a684c30302024c9e991b296cb31449ed8b92927718642c886c90ff22d9449d4b8d833a261c308833f04ba0cec1a080990c3e1a1425691a30b1a276c30c86c90ff24bdc5c68b89188e08bc179828a971b067430c861f0d0a12b48d1858d0fce1b6c19f825d17a12e0e17986370e89276e04c817516b251a459f86190d0a25ac36492a30f061fe41a0867b0b5e2fdc39689da96b302640ba819d130e184419d833f286600a41ab861f0d0a12b48d1819d0b5246b47424b4b896a4a8a177c5af05dd275e8d682ea8e332fa45ff8bb513ae117438c424380be090a59cd2f72392311a396c31706f10bbe5ed88630d01060e1778586813302640ba8b390306266c3968b4b276e2d645c1861d27122ffa5c1c6c927be1fe47058c5a96b3266c6658bd30c5e1874951834b18552d2e68593b70c5e2fcc30e92a306963132396ccb719224e2465441498fce1e2436487f90c5e4bdc9a68149068206049aa428787fe1cb20c1c1751672266c04c8b83050e060a2f4c4b906720cfc1a08181254617a424942878c3212e41438b65171218bc951834b16b10a1e25c861905b62d9436487e70ff21e247058c2f177208bc143825d188e130e9a6942f25ed060e0ba809916722e0c4cd86190986060c5a54b839336307430c87b2967305d44b58b38968312e430d86c916821fe41774b658c321b243f387f90f121b6c5a7c4b909fe16bc34092bb0cf52d0625c86c90fce1fe43c486db0d023bdc2c383412559130630c865d0e1645142c084c096732d0404c8b3903022d3c0ba93b716ca34645c68be896cb18bc9a687050ffe1b2c33d861d0b5e2ffa5a7c175276e34a46858bf30b5e18bc30e87b896832ce40c08099168218645d8818317062d943548b4e9707060c30c8b4b97062d2c5c94bb18c32130c25c86c90fce1fe43c4934d1dee124c2f4867b0b5e33ba261c6190d921fe42618e0b188218bc33d85af18a1130e30c84bf0986343a5a0c619183a2d043f38789269a3bdc64b4b418d522d025a7ce0b169d2d96317934d0e0a1ffc705867b0b5e2d625a0cc9f267232b259cc17512d605d404c8b39276e2d0430e8b6516ea2e34951834b18b52e3630e93b711a62dd6317863118852d969db8cb719422d2e31788d296832fa45ff862f0b5e19ec3fc8b750d912ce60ba8b8d0132134459c861909662d041a0833b067a0bc412e8b4b06961b1c37b8c3717a2) (ReplayFast.packedGroup 6 0x1ab25d8c45b08dd2e9e25a84f29747143c11b852c974307340e4810726592e762098008973700e40cc9460973312fc3d94835906a3d3c7258f4297170bd45c54b9784fe0d9a5c9c09101260cfa5b2c09516c92e360f7833a97170d1c1974b8989ae129225dc19b09752e161608276970719c49a181c8970309841964b7b80c614aa5bcc21904f12dde0f2810d02952dd60f3873496e300cc6b24b65871e00e25b0c40f0a1a0e3c2984b5b96aa40bc7a2815920292d6607c814096ab2d547a5815b20b12d560aa81571ea52d3e165827a968f00dc0199217168b48740044b439a2e344425f8d248d431a84181448b8e721f34245832e968318749864b3b8c6237ca525c34706d1119625684649417445c8958679225d1196232819b0822129a493c183283a33ea0cbc19709451c06380892693ef0d1c60849db807e01e24cac96f1c222aea088c1110c251f3e02e87ce930f07b40be496f86960d3c56748f98c4a23e249dc62522ad249e638834f18491dee99d877a920b0d1c33f9335066123b661185bd184122d60cb81c6904f02b441343338c3a0cca431c347069630223f8d117220a0d9485f477b99d61314679475f984e280c26289fc8ea30184098470b98ca0d3c60b470186960d1c60946978e661fea085c4b127350426084810b0c2519ee32886970c9d17ce31289868bd312cc6a24583924e12fc48e457d978a4e5a2bcc347260d130605181c8897711942514493868e2a8a244cbab069e2ef2234c1ef06bd10b61aa8b608057006c015806d00e60ecc1f94327896213e2177c3f5278248ba144c0cd01960d7a143c4ff0b090846162835e829318642cf8e9d11da2ee204bc09712d6084209ec34b06cd025e04b82ef10c617f41788619013212c432d813d0b5219c4343842d05120a1c0a4845b280e0e7c6738c3109fe0c9a143cbd718022d1c1438bf8885b02643438611096206746eb84a7099e025420881c90ebe008c06680b28513218c30c8d07187e33ec27f83270b5e18643648a330ff212244b04149995e2e546299439149504f643185fd05e2184404c84b10cb605243438671051210b409e84691a3e453c2288a0a88d302643438619096213fc4c38b2303061a6c2f987750e0a11b408b9277038e10cc0c08f3d230d10b604c8ef1096233c44b78d07085a33ec0c184c508d110b617f8611033a124c25342898d0e18642588be318022fbc5dd84ff08b218dc2f98701089a11448c389dd096a469a0a4c86305e20a240a484bb085a13fc5d38d1f1a5e318465d84c5174110b630c842d0306261c8b644bb85fe184404c84b1033a375c25384cf012a1d7c06a84938e1625920a4cb811a0e30fc64e814909fe2d0a144c61917962f8c6008bef177613fc2d784590c5e0a22216cd1108b217a20a4ccf11702341c61f8cfb08ba0522177c90509250a267769396827b06742164097812e266c249828905de15e40c18619027a1dec2be413d827a333a177c28905de347c22c857c85df067419f825d06760d041778b76851318646788289027a33ea144cd0719e218bc0ce833b067e0d0412e8bec812f241404b80990d0e218c4ed861909620a240c1844d230e13e425a847f12ca060425d87e688d318bc27f861917c616bc33d85830ff50a263f88b2284e318bc183867a812f218c30c82711a3e32ec09e8d2f28ae2e9c43180990962067419d833f068209740e480970ea20a22138c863161a09c445a81830b5e1304317846889832e2c2608ca4916b218c6578b951a220b6c31785af17f208bc49d867d06820ce412e8e1517b513062608ee30a3a22d2138c099033a0cec19f834104ba0b2c13884cf1d4a0fdc6b886f70ffa38d44c3c62f0c6231224bbc63912ed23d622e88f492ef1a0c23e893f8ade193a234c4c5121219ec0c087f908d20cfa484c62f098a1174749867a920b026425888f18d0611f448248d38d06120471447f1833a0cec1aa835704e11a4e1a586a9260d09c6138819d286646b490d414989fe18640a445e98c32314c469943a8b072e0c61f457d9a0e503467345799a22242466c4493813212c432d85a92735114622683488517120418c418388b6507a0bac45101b104f6262849281330a2c0ba813d1a622e5c2ca8099132a34ca09ec17505162cbc0ba896b051605d42bc8611130e04f49db85e905e21a4c3f884590c4a185c3218d770fae1f543da87cd22aa160c2be81828fe324fc621469397ba29c461c45e9971e165447845798d2605d4145813d0c2e17a42ca93ef16f615e45aa45e9851605d4349813d276e185c47887f10c4a2f745f484590bd123c66268a7117e51fc6538849318851a4e0ba828b027a067419d834112d61a4c9508a71097e310a349c6250c2e4fa45f44579970a2e3c22c8d770af2189a345c6172761144e28885128927117436593b90e0a0d0491684928a3318ac28c4307a60a11e2145c28b060e04f40ba88f1171225aca2145e98c861f5c3ea878b22aa473c249446984ba1ed45ed4307827a18641458b450b3e1a2a145c591027a084630c92d2829308bc17987f0827b02640ba813d1a662e8c6818d390b2a186c0a4861105e2317431886c90ff20a2c695845b12ee08445a0428b98ba34e46eb84b512c1052609e809902ea34cc681861b1a722e8c2ca86c90ff20a2c6958977168215f40a48d1a8517)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c40e2881111d60c1439587250dd21d342bd81b9106624a44b3897112f515ee403885710a225c442441b9812a07dc47f81b9205a0da42bd8329125d23ae0478091038a0254473884311d623760fb88ff0af640b246bc08f012200740168131038a20448df88dd11ae32ce8e5861b1c0123a6018801d11d128ce31c8093012234dc19f860f1f864c9a42eccdb10b926460958031114e25dc101489d8c3228ca43fc5a722e521d6302860f0aa520362cd8e988aaf00f43ca412b914e04ac06880cf10fe21d4406883b0aae0d7c1a58eda901b35842abc11710ea21fc01280cf018e0344659855f10de0bcc182872322aa1cbc9cb919b0b5614ec2ab889c8b9f0bb425282a5018e0344176887f10f22644434412ba0da009406780c701a2157c659808f005a0074049809128be49fc3028d6520220c5c2e7901b0256228444e886f101a20ec2de811b2049266629e8f7893230d1c04982db1cd244244cc84b913213596302929690bb023c04881c5012a40d4824851d10ba3e726afcf8d0a3a3e6266dc095011e10dc0499037207e3e7c66d904a9aa70d3c9514d43819e135a69bc0d10b9534c62d18dce860300dc01a83009a5f168c2954b93972609bc4144b9380720684a3049a58b1e26921b9c5fd0cd6024c0478b93054a0dca696c121142134a60728eb29a4b3abc2aa4d1f8c563b7c90a4d1ba87a2c92292c121142d10962ce842522fe1492689c5ef0605344603c92c9040934365488621284934261bd831a8b3f2f5c1bd44218b3e1082681d2090a3d33fe1048cfd855e092a0c2c18500f933ee21583b294d707bc2794a3794d6047c51b4cf38686452c1b3825d25d92f6e16b8bda89370e4c24d91e499e337ec97e4cef84de0cfa5c6c5a50a592dbe5b785248e3707a45c6423381ca0ab4105804104fe0b8438d82328323019407282ad03211e9e1b282b10f4d33ae10b8d5c8e3f1c7c72843078c5e0c1c33f4ce78cde0a925ddc0511775332602d8e12997b2d141c78008865b0d3c17b832c98db31b465e8cc88a67168c29945c18ac216d42e04c6d836a3322610cc6d069e3082672c44925b51b460218383083a1b4466c4cdb850610745474cd981ba01ea66bc2cd04f51aa62c78cd70dee161438985e30d51335e3fe86c70bc219f2665d22922a106c67d09023036240ba664cfc5035e3eda65fc1ed082200d40a84cbd8366421a460c8c11662158459a4cbb966250d455b48c18ace1594596485d90ba230414188fe99673cdc06c4cad9ed605648354ca7807a026a07fc0ff0281329607f818e80ef074c0ac8076834b121c0d2471f8e3e0b82650c1a907f9327629e869c870b0e1422083ba993307b40a74c97811602247da4215841609fc10a4c9382aa3e52648c055048208ec2d2852a991f1a0c27c4c8d8a1615ac2964c71843a0b2490347a9820a1ea2632c0530261317e1c8820298bb1d941dd80118022005c2df4c5985a2487a62bc11f2441189e30e86268d4b1164352846c98ab3bb433f4c5186821f0c8a447a3a60e1e8c7064bdb89fe1b7437b8bdb0a4130a69a98584984f10a47154b6d8c322db2600cc011b6d2ee6246908e95fb163c2cc8afc930318c478191c892fb16746734973867617f419e80932816169c8d9495984da02621dec0650779254601f80fb035e038c0c78bb900f113b608684ec92470784491494d81da10a40588023081d2476873830d222d224e07181a7007e4a4a2c1cc270b06224c429d153097e46722c1cc2711b2160c08b8db70fae1c946d689008b07160c61388d91126214c8ce8db690a7034c26b897312b224744a68db720aa1f5c931873910a6254425681c6929b01cc03884570c1a15644be86171202189c2828980923b18942af863f0fae1ce43bb894d08ae11b49318853095a071c0c0819d12024ba448e494d8c4a157c31f87d70e72185c9468951094612ac4a6495183022404974905524c6254260ec62f1e064bda5acd06308ea44324a6c599129925464298dd712391b3e0ce833a8b07309c44985830c464e2a353c1211b590cbe17a832e8b071a9c0f0886b1126309c311897318aa30742c182f50d9e30a462889508d9f0bd4243862302a6190c4a887d701f22d6493187390d9e48c40c792e9120130764498c5512e612d44358c270c46180c6eb8853183a0bcc931895098ab12fc44946a7912612fc35348df80de237a353cc2710d61a9c4804c51823e2562353c973096a188c30182f30c861a9c3eb834f0e4a160c6eb885324c636b2623c45908ed30de9648078984f228c4498c270c9125ce44984bf097225ca614c4bf1045309e25f888e983b12fc4804c17a31649ea608c07300e2438423a90e898133d642a08f6697b72f6c114825d054530066fb87d689df12bc2774045808a49325f7c15517dd17a605685e891e312bc47842878b220a1a5edc59117b52ffe2d3931897fb16448c7404781c2011a5fdc6831c712fde06f8d52897712b425d4ba38b4a2e8a131c6591e1e098c8c880088ec7187493c41ab83aa06aa21cc0670ec510de21c866f086d2fbe0e98b5897db01e4002824a97d318643644bd785ca0b8c06c4971a3fa0bd44b84bd58902194a5e9c26d06792f462c7859919cd2f2e25c91c8979303342e54bc5811e025421e4bbd8c06181408a48e9819e03441af88e8977703a40594bb9a462) (ReplayFast.packedGroup 6 0x1d9c35583bb000e01f22a8d29f1f1d00a60148f9e8a9b0fac1f08fa50fda3e62014c0291e7e126e1f38fa0805300a412acfa507ca3e82014c029017b038c7c54029817a00a47c781cf12f63e6c29e8c5d05763e5c24d8255241a01fa24dc1eb1f1605647c342bf844609ea05ec0bd057e10e67d1844712f63e6a15fc0291f1e073c0f681ef1f0e3e5c94a8f8a856f039c7c54255839e07ac0f381ef1f0e3a0492e8fa2844303947284029805210e479f40298052035c4e8822100523e2c07181e51f1207ac7cb80cb01ae01e435586b30d1a1c849038c71040e085c7c88f8d1aaa1dcc9c68f928443035c02088ea843b152c12a402988723e2c7c38f3f01c605641108fa72626085c7c6804100f21aac9258029043a0afa014c1cf03ce00a4740814084433cfc15b82208873032c06b92070042230c91742bfa62a3e9215bcfa11f16054c06b81591f0e0adc4e78f8e856f10e415b8fa502b23e1c1e98f9b01c6073c03281eb1f2e0afc0f28f8901124a1c941849b07be24541dd449b8a820f4c7cd42b7856e3e8221cc3bf1f410ade1df815301ae0adc7c78275139e3e1a1dfc4491f360f347cf42b7857a073c7c580e3107509d60ac8f8a844316ac06580d7240e31c490f82171f223e3404582b9044210e41df8f3e844331c47c882b90116035c90382171f1a008490f80cb1f2a088491781731f41088679f821d0efa3e94224854b1f35087610e85511f4e3cfc0718f97039e035c0328d871b0a4d2c7c6804118b2481c63880790a6a15342a78f91258e08847cd82b71aae111c7ce849b1f45087606b8f931e7e3e5c1b282b101c6076c7c6871f04fa09fc7c8821d04e915464dd8f3f01c615447c481e9100e3e8c225934b1f1a1df42dccc7101163e422a8c807039e3cfc04485511f3614e422485b88aa304dc0c081f10112201c79f8d871b0a4c4c01b82171f1a080c2a8877d0442111424d8f9c900f035c15c8f91043a481a21cc1ef1f16201c7d143bf877e24847cd43bf804248bc10e8f911f4e0ae416780330a6a112448d83bf087228947c3443982a63e2c167813703a610e40738f931f3e0f9c641836d02f1246e0198a251f0e246c23a81ef1f45246e017921a805308747c882171f1a00bc0148a330a9e259c48d8f9a946700dc017802904063e6c23a8fa31f420fe40f789a9125203d2513c2ad13523e4a512c1eb02a127ce6388f9093a3054c4e7d20700664dd24ddc5d31f2524e67cf82d11f4e035c33c8fa3028b24e426b400d801a003c0a249b384a248448f149679366259c79f49b3841608a42a78f9b0a923e9429a80db008201ec6ab86ad1f3a26a43668f9304fe08d46af838f1f3e109c2084111821e04424d4c0f31f3d269e45c8fa69323054c0ac814b1f0d25ee1e68fa092cf03c47cf4015802a005c0a09211049519d603686749273139c7d0493583aa0ac438b42b781160adc943492fa46e093a201c2af056a3e4c2018f909253139c26b492187aa3e8248dc3f927e924561c08f9891ff07547c548eb83b63e32473c08b228123767c88e771f11225e0e981d1112e3e1a46bc3e911a3174c7d248cd8a82112494192d10776005c8f548c39f4205cc7ca48bb884e4f8241dc53b1076229e000800f190d22860a78f9502d63e8244bce7b1f11224614c87ce911b31b445d4887868e2b4a43cc879183e0d3c635487986960d1c606486f98420d2c1a38c0e90d3038c95f485d90ba21a4513811f144921a608d811d167921764e889a90242273a0cbc4ad032d00c622e803090af41947b2423f8c4208fa428cf3b1e121504744484980c60eca3adc0dd0eb5210e02e8621071e33ea41dc2bd24d920ce30f83211b7d206e4dc89bf0242269a40bc8170a7614f478648179d1a14e473c480788961df23cfc61f0642359a389c61f06363b5a328c01507710a2e327828b0ca1173e19f81e7067115ee4d98a67023e28d2195c32b0af607e40fa8a128af72ba40f98a1a865727144dd81f7134d06e6552941b15d504ae030936e81a3164c9f54025804a225c095832b0372230c012861711420ffc36487e70ff21b6c06888c328be0d0438940d1804a06e4461832b0c2e1f9c36d88a101a2031c43c82eb0af60984434457b82560ffc04a809322ce174c87b45339de20262195c1b9003a00bc2af888704760c4e1d58532837300942d2812b0c2e06e453e901d0732221c45083ff0b261e7a095c08f005a0074048812b02663f9c448412b9142023c04881c5062620ec09588ff0b0221bc44688790242517c95590248627023c04881c5107621bc17a88a1111a163c12cc121237d06e687e802483633b640d8412b812a023c04882590256422c0da8fba82570254047809104b24082067cccb1c1500c61ff859313e61242012c8a7025600c4101812b004a023c018802d003a024c01780910abe033c34288a9204e1d84189833f28c20f341e381310c1e0db40e28f1d102208ec297885c819f28cc31c899101a2033c0638095011e024c048855f0372120c3278d3706ba135c33386690b9d06e65198991011e024400e802d026207144088095100e0cac0dc88eb05ea15ec49488dd125d0cae403801d005a04c40478091038a204446b881705ea239c42181f711fe0cac80b4817919a248448d914f102d201e4688939103624d44b889148373023c048801d005a)) (q (ReplayFast.packedGroup 6 0x3cfc03c8325000202f2006c00d11423e1c0148967017b004406d849b1e7e019438b86ab00fd00ce4d480108053022c04488dc801b22847c3801101b6126c79f8f9703be3e2c0ac800d041e3e3a006c49b1e7e00340208f8d042e00440669206801b22847c38f9703be126c79f80650022036c019800d005209248f7403391423e1c7cb85b91f1e0c3443940119f3e00440c98f9b00e602f41348f8f055e126c79f82b700ca00a40198255004a03641668f9101160d4c94392c71a9e0f147cc43538066064c7cd80730052095401280d905a61dca019cfa703263e6c05e83cf11a100467d088a11f0e064c7cd8073017a126c79f8029077e3e9c0198fa308863e743b580111f1500ce0198f9e8327064c192c8971f15064e7cf80bd04d23e3c157849b1e7e0adc19285350d3a111c0c943259f3e02f41348f8f09363cfc12a853d11361e140c942699f3e09a405e82c91f22022c1678f9705a23e9c15582b709363cfc2e98fa5079e0f6c7cd8f990892010c47f83bc84d33e7c038802901b2009412a40bd817a3e4a12bc5a72341093e638934b054d02f605e82551f3d02f605e85350aa202f401280290a7614f47d38f9b058e29a205ecf95049e02f406a9372817b126c79f80711f1e01bc05e8f87001a00a47cb81df0492083a127c24f1f4e009424d8f3f0052095c7c782bd250a03647c8883b058a44ec7cb92330d5601fc0a988d71f0e3e840ef830d077e229a12bc02500523aba127c0250ed909264c88f8a8403015c91741ab85664a1a0d0c2c70ce9064e0198fa2828b03cc6418c850b4e0baa08ac03308710316079868c806700a40a2401185a20b4c7c786911f2d003601a89211f3604547c4800d088e11040d58fa2801b03147c7800d1f4624847cd80291f4200cc15b88071f3e3e4c27386bd058e0b042698fa71f2215048dd855b002100ce4508f8712ce08040628f8f03263e5c4908f9b034203147c781151f1222847c380670fda00cc47385bf1f22082419a86bb1cee3e34139827d06c647c47c941a18a6a15044d3419392423e6c4508f871f4203147c780670fda0c340c981a1250e4b1c96882570a7a3e94124824e84af1fb406287911f1d093e1f58f3e840300347d181151f1200d41004193801a3e8c08a8f89006a064c100c08d03573e7424e91e4832703147c788a11f0e019c3f6928725a2064c7d382cd07123e420c9c9211f361fb42a0824e818b0c940068fa305923e441688fa701161fb41618f93056e22847c38067059e3e5c0ef8269018a004401484d8802304547c489211f36121c24e87711f390036019800d1f1e491c7cb800d1f1e00cc49c9206801b22847c3800d061a08047cb400d80223e4c4908f9b03263e9c2a081ab11423e1c0f084750fda03dc403800d257108060088f9312423e6c0c98fa70a8206ac0148f9506da0d7a0d5c9211f3622847c380f705820b147c88f97061a246c491419380223e4c16381a103263e2a0d0c1151f1200d4019808b011a3e440d08f9c832700447c982c7100e22847c381e112423e6c23a87ed01ee39f495c815919260c3479f87071f2d00464508f8703c224847cd80670fda0adc0c98f3f1f1600447d381ab04d21d9c2a68fa0835700cc0458f910356335a008c2b711423e1c0f089211f3611d43f68541002106ae08a8f8912423e6c4508f8701ee0c8c19a8f97061a248c100835283270adc4508f8703c224847cd8475022a3e243f68035006600442a08fa70326022c0468f911f3a0b340d0c27b034247920c9c8a11f0e1fb40f089211f3611d407b82751cf900463b280110781045608a8f97005a1df47c98193004e00a412b8fa7030200d400f8143035504563be81151f251df612b8fa7004e00b43b6c029058e26a406c41ab86c2516493f4115832604547c788a11f0e009c016802901b23e7c0788f3f0d223e2a0c9c2b704ae3e9c08a8f8f11423e1c0ec89211f361fb407b803505a60b347cb8f91061a0ca447581ab0326110424391e51f39095e08a8f8f11423e1c0ec89211f361fb42a0844910ea1db47c982b704ae0c344bd8f968edb21d44908f9b022a3e3c4508f8703b203dc01482c1058a3e447cb820d06520c343be876d1f463e8437f92311f3e49ac0c94875900e24847cd8449022a3e3c2a088a11f0e076404480670fda4c2413491df0ece095c43a8f93118647ac79f8017000a0f0409d91ee90eb22847c381151f1e095c7ca830d1f2e0db46418f9e84af24847cd844911423e1c0ec87ed011204547c785410f21045608a803304ad045601992471f2e04547d2854910e906ae4508f870112019c19481ab1f1521d64908f9b1f4e11244508f8703b2022403387ed01ee00d401489151f260adc63893651f2248c41948193090e47947ce91e709b23e8a08ac8a1124206042af811505a20c9208acbbd10ea154c306811492f70b141658f931f220adc47346bd91423e1c013802d00521af40798f971d5e0c347c7424980f60014124496783a63e2a453c8a70f2124864bd8f9e923748448dd491585860c92475c6df25a20834186824891af00a40a748c391ae3e7a450c029114120ee05e8f3e8937126c7cf4807804e00b401480db01b11fb61558033240e009c7c784039f3e00a4201477d857a11d42a089b28ee723fc7cb470785a603bc9b9468d858e0362003c7072466) (q (ReplayFast.packedGroup 6 0xae1798a3880532224064813310e201c443d806f00da00ac2af818b0c3e15bc2b8864b0052045c92782db10d6226443288951b5a21fc27e872911061b741df417b815a169c154402b819204cc927807300da05ec1fa818b0b061134015913903c71694085417b80e2120c18d40c9911e01c406a80c905da0c6c24181e312ee05ec44c41e380e601bc5ac86488267034c037806d004e006c4518483026605da0d3c59d1185062e18d807082f703542da85cd2221034e4fa80708183167427e8c1680e32224069807111de030403888d8818301c482b806f00da454c22c87d70eee11b408b880e80e3415c069887b1222160c08c81230242045c038806f09b605ec23f8837104618a48a984590fc21c540c584b5034e0dac0608c1120b9030603c86b10da6200c039806f03c6030422381fd20ce483c1b4436b81c603941b541e380f21ac496386d303c60da40eb81fc834f01cc037806d1e8e11d47b3418ba2a61f8438a87d50f0218a440184db00e201b423b847903160da41b381d301ce07f437886ed258e496c03c81a71eb241f431383871d7d062e038920f1822139c872417b89b605ec41b882300de01b4314915320d63dac3f087150316074c4c2c0e3186e07f20c5c07100de01b41b5836905ae0d040c5491181a641544c291cb0efe1c346d68910923b2474835435f8c72194a16cc47d0b05034e438887b17fa15bc06a80d306be173406482ed069601cc038806d2202447488a8f6321ba0b6416f8ce497fb1d1c2c1456980c215a2480c6290c562402536c4c50972061c536417b80da01bc0bd422d8ae208b42b8852f8c9e1804297428797fa387c14349bb93762a025f8cd1b155d2ef6a348bbd17e131760058b4498b3021c0468fba98430ce439a4c198116022484b46a98b5e1aa25f3cd331a72148c69542d1a5320b445f39298981f163ca324be780aa2f9a603c4b1038d0b46168821700aa09042858c9097cf085c90942d187c60b425f1c5d322052db654f82db15e10b465f183e107ba085c9a5920705a22db25f1c3e107ba44f25f0c05504812f0e02d8240800301ec4ae803f00012efe30e812124752ef62628be69753049c0e24b6da27e174c88748e391c60d625a6c03f01c6056c03c4b3d8cde199c27c4a6996be010c0c24a578116021c7ee4471873e11c41df47c98f924c1a525c1e922b600d490e4a498b321f9a340c68106d128ee2c78a4893bb047c4ee4a398c5647322b6c56d217528de18d81789467492c5f7435d85a60d72513c58f156927e62d7858f1e6926765d1899c93eb18f418d49d5975228e40908c068a7f14fc1a3834f147526b65df89ad13a9277680f8820936b26d451b811d02362f8a4dac9f9136a04844ee49f38c3618745e149eb8c36187455449d98b1e330a080c0e1020126b64ec8a4f023e26b24ecc121023627aa4e8cc770d4e294a4e7c1af149526ee9e88d009367043c51249a9869e4bda4d3c34f239115360e8854c925307bc49449918c5e4fc24bdc58f179917062cb85c08323022c0c8496781ca01fa04bc517012d1f463438e3684af12bc12b41a1812a06823d4c0dd0fa105860b087a892bb00f466c44ef8d0613ba4a8c087192d24e60f291f8924716445f047ab8b221eaa2c3c58f0b0d248631c932689871874261491b81ca355a228c4af08a122d625688b48d7f164435f4915893e4eea050c0a1264123fe11e82410432339a07fc1d901fd23ae1408ca691cf0dc433842cd859a362246ec4af0b4611341d5843491af0fa41f18e2491a30b3c90f48c3873e33c220dc45b0d96501c382841b0921229e22c8da0914312fc922489790e6026243ac733062121ce2d3940a90d3185c364483b897e354a413c13b0f4d201e2da87068fdb18e49a4920302d242ea3e2c56f204d1f0606584d68f67432432690bc8f4f0d3c17b8c1c8f2316642eb478585ee42221c4c687096239141c4477d9d2e18fa1dec61b07791dce2d391a28ee318847e3476d8b5e16d469d4765a18641c40ac8f6e887b12ac2d1840d075210f2383c7c10bad1a660458698887304ec21c46bd9dca383235dd0af20ba05647ac469da1b20ca486e469189fa0efa346c61b1b711a068e283108b7318ac32045218c3a1b1c32e86dd0e1a344c290457b8b5e46122add1d70d010d8626c819d06c115460e981fc8a9b056c4a8451f8236047c52b4011888a0042269c57b09a6047409089d889a727d408d8bde886f10fc25591e5086d106e20d87b28937072402c81c6892b017c02d81ca88d701640584439823605745a68dac8857218c60c42578bea17fc12b44079b4a14ba201c59116d90f0630e9174877f0e7c93d43bd823a36e21c4c68706f10e0e1ff8e6f09290d4e2cb856109fa175c3e2851e864b32b485f42b78b4a14c213ac199067e0a4c0e242698e1a166c32e425584c20cb2124c459073e11aa107c71b09ad077e0f784d68357169c04c41938c3645ba08ac5a7104d03d607381aa817b06d43d3403388524b7c70940118706101a006c42b1da900060068f8f0002004451389f280530c6418d864d02ed003600880010192100a000c001093600cc008811501e900064508f8709363cfc13a88a11f0e004406d849b1e7e01946c180331f2600341b180010d561ac435986d30e423e2c17081d310d2166c38b808912b9000600880db0936) (ReplayFast.packedGroup 6 0x104a1d0c0e5055e0b8438e92c725a22fb21cec5af0e0d069e55f813b160105261be8379015e0b146a0413d8ac213f423841258cb212b43b841198b3230ba064cb8b139e4c0204bc09719862b2a04bc9ef156a159431582f3239a09ac4f78ab5024a052404b862b13d215940d38aef0c7e1f5c3f087250e721c54064862b0aca18fc3f087150faa1cbc8aa87d70f160bcc8e681171a3e08a42d184b102a614cc91381c70e5a06040cc88290b7214c49818fbd0732116c6b7834b272e2cec09e8c0122c204640468369056649a20d3c565024a2dcc2dc4149829227bc0928ab50c56159431f87d70e4a1f8438a873901922bba0a4c9ef024a2ad431585650c7e1f5c3928099034e27bc51040978c5605242b2863f0fae1c9409289ef156a025c1ce8a810d4e34021cec5650c5618fc3eb8725084228ac3538b7e812f0e7404b8b2e873b18ac2b2863f0fae1c9439c87e10e2a03220a4c9ef196e27bc092814916d10bee049808f1e2d04964f78ab505e604943158565239a09ae51081211615069e3538b0a824b27bc31585650c7e1f5c392812507ea2ad2092c9ef097a177c09285a50c56159431f87d70e4a2b743f087150eee1ce455a8d1f045233cc31381a718f6489c68741a788b20bec8cc41258bbe18ac2b2863f0fae1ddc0d689ef13d2054c30b81a712ae337c666895508b246641d0839d0d16146c28c812504d61f32345ca711569069e2ef862b0aca27bc0d38d19211a1a2a2efc9ef161512f64f78ca3097a32d44f485650c7a326c3528117187912f64f78947128a06b431589e902a6159431f87dd0fbe1a8c38484bd192a02b44538c9a897b138c26e85990f22075c2ef84bd0566488a313c45b0dc20bee313839909f614c217cc03d14b509ae17d82f904d504963bb862b0c2e11648e587cd05f60492671c4ff1a0533662c786c8987b12c423f8a371cf6071a56ed42d156904461cf811093d3330c56e89e9156a500c61e4add998633644e540c9a42a2a740648adc99b3330c66c8ab499b7165c5974cd98aca18ac31f87d70e4a1c64665cb0b1987159460749ef8b1e3a824d7c2a7275e0aa228fc9af0a3e27ba656ce2510120452038c14f1cf64c5c065807086a712cc1a948eb81ba23aa36ecbdb0db90c9e343832688cb00d42324bdb8a1a2f6a62cc08918b1089e33082a9044e0a9a653c66300a2014c0e64c9780ca47ba145c683051530a62c78c288fdb15ac3f6427585fe09d249ac0e712691c7e072871e857b0af4672482fa8be20ba411d45f1045324e2cb858f18b5018601180ab00c2505a643c5af124531de1a78784918712c46a58107039115964618565190e31dc3458ac0990f230c2b38ac69187321c2b3863d1cae230c5384c878aca3a8463bc58f166629f457e4c6d8fa60de260bc17d182e28923a0c741152131ae23f868709f1146622c8518983b1a1c2284c1782fe04140be499da76e2672608c2bd041a160434c4b2196420a8a5fec2f304b12cf659e87cf1a95144e289855497d305c41bc4bdb875234ba4ecc59913b12f5e02d805f03992f0e25891a0974b16948d04b9b8b1e166c5d24b978b1e166467143ed8756113446e919107d9192601b8648906f169441b4b938cde14aa324c035004647542d2864896cb3b041be48c996ee2322324c0250abe1924414852a96b30f2c168920286bb079c1ae4b21a79e0a9251cc1210d1927d62548670933b5014690405d80ba0732488c4a10cda184a124c77704910eb620783ad0156505a486d06902b23da2480c2a317860a92477cc7d02f9238e0f780d891bf11dc27c48d9895213e427984cf08ed21c636491750ff221c2464c1050361230e2c78b2e914716bc3c8489d974e4a8a44ccc9920d5225625784f8911f02b425981c8911304ec60e4883827613144c0487b8d0e0dea438c5d30cf90e2677883890fa1088e111827890d71864791443983ea10e2069c63701a50d361a682a290cb2ddc0e343bd88b20ef200dc01b11c520de00d899c8713006c1c444078036101a289c01b0a251dae00d876a818b006c062459f8036167a417c01b172520a600d8da49047006c414481380362f5a407c01b1735202600d8b64885b006c2164175803605d2401c01b27491bb600d94588dbb006c6984649803645a22c1c01b25090fe600d83f881b3006c06c44778036457201cc01b007111b61ff889c87eb4e646d643878b323a1a1a9c773012d0d0e1b3825d05ae45aa16cc5a702690a1e2d380ad054d07fe351859717b61762088c3ff050d03562cb833280e70e7c1a9406f895213ca036cbe90f8500a60798eae804f04440a5401b80e600a406a8317101207fc014807301aa0c5c037806d004e006c0c5c13116b503560ff818b00e6160c06a880883ff0b64039c1ff00e6204a0ffc0731012243418f80738b0601cc2af88a310d6240443881ff05e6045c8e64073914601cc23f858280e701cc036887111120fcc31583990c861f5c3bb834286d70c7c18e4343a332223a18ec68706f908162c988c883ff11fc8d240b9840a02e40ff418b80de01b419240d58902237a069c13b05e62c82059c487081d01c605981c48053160c069802908fa228a014c02901aa2264069856f114500a60c5802900e220bc18e418b9132035629a802901aa01bc2e6920b0b6a4202099c2f3074903261a18b972295)))) (q (q (ReplayFast.packedGroup 6 0x39944478107012233ec5ed8645015a10f41808145032a345434443018c022ffc3028e65111e041c0488145015a0a1c8b5823719f64cbc656843d1906337c39a42f99ede1da47f8414585f239944478107265a1b742b880ad05f234ac732888f020e33ec21e86dd0a5217a448a8e2507d2149c259862114fa298418082e3102607940be85b102890c06732888f020e45ac287863b0c260cdc180450f8cb64d3c8ad42f99a561694732888f020e0be40948829075614c217cce65111e041c05684b30b4a0be460a850f033a306236ec6dd1a57025469546dd97b61b747328107111d34ae1d585e89a0b045c68f4a5587fe1aa21e0c61d0782197416b870d1cca34140bd432f8c3a1664524865d0e6e0cba1a1ce65022e4c0439187250e6e1d341a18a549a3f186c9e4432f8e1a0cba401c5a7100602a46564115900604521cec597073906fe08d8e2303ea06fa688c1811ded26465928b131a221e5c8aa89909a232c949f38b1293234d4459747b181c634420c2c6210a6219843094017897e1ec44c840078892150400391eb002e00140c283ba9a37121c2684d19847a32ec7334bd797ae08ea17bc2f505ee2a825eac68317a93456136826f076205d465646978c620c4434b91c896a70bcc1a58b529a1f0d3c4444d038e4a1ddc18285f1282934062c78f0a98170a246054a9995322baa38ac62f1581032638a870d0e1e032267dc239046e00e2679c06b011a11049434cf1839a07240838c6499cf1a141bd4c69829e4dd40658c6896b32d6480e4ce58cce0ba49978583054d2de62b58b8c84ef026413b4b43968602bc4ce45ad81322de20ffc5ad03fd118625f8459132209c43fc87ff0eee1c2423091ca99c31a1c666c6211999332630e923a89cb332414f84e48ca3492c9128475088e194492f4cdf858a0ce25eec61917b9336e562813b162133362d19162998719a41be475d8eba15725f3d0e1088e43a2106c06904192a6616d8a98930f320c8b5469996ee3f3215ac98717cd083610682b50d3130662d289ae874713442e4876d1686306489b9053214e43fc87a804d01f601a410683a28dbb2e8c01c82390db9143e2d2850f046e14c265ec65909560b62651c5ad1e69137625f84dd1c7e490264dc4b30b462e0a54ec59b0b1e2a725eec61b0c3a2f720dfd1b1037d32160908b0c8e4f472c3938d1490d73b8c2f6886a98f718b44dbc62f1629239e25f862f0a2b38bc951414b91ce26da013c0270a2a052a633c66706f9030630c80c098c718bc26287b8985319a41bc48e7845e26e246bc5af156921761378e04869312c41a4444f8e4a1ce419742f9815a12cc73282f9039102a625980a9263d0f260cc833e814b113c05243718aba0f4c2aa40af8ace02ba17cc1070ea102be4ec885d0b4e09ac05684b3039202bc30385f905f235ac473916a815f09ac4ec885d015a12cc0e48e650b4e18f428b82f903ce35ac965916b050e0b8c127837106da02bc47387e90b961cb40ce8ed7282e0f242b942f984d6276442e80ad0966072428b88d7033a12cc05685a71cca072408382f9182b4ea43a8941691af09ac4ec84b310ba02b42d38e650392041c28b8c2905f3054c73280ad04fa0d8c0d682f911ae29842d88a5b182a169c2598c8522d605ec61ec2191ab930a65d08131004226ba60acf6b0ed23fb2530c3df07ca389252dcd790ed2368a17cc15305f244b4860911b1fde05bc0ea8a5b007a3db217cc15302da05c4866913320163e0c0ea82f8949b03c4052485d8a2e201e4b594648e5b17fc995412982521cb23f4c03726610cbe9809455065d09ae2b3826b0b225192135cab5159618ac1359130848b18643f44031898a00c2113c517100d015e9178ca70d860154010822700a6198c02b8db510ba196c13c8e4d1cb619640118661282e103c72f8d8f083a091470481b314c20984526480b8cbe198c32c84d109f21134209880b001120ee317883a875b008c1d64b5987c62d62488c6591221228631788a0935b06b44d64c01839a041c5ba4bed8b2e14825d6c2f305ea2ae25cfc59d284d2e2e6b58fcc96ff159c54c4b6985a60dea02ec12900b92d8e2cd859916c52d86004836d042527be5b080088fc30f7c3f049d993b218ac2b28afd0c8118fe31f89d9831a04662c781188c7f1594315863f13b2190231fc9ef0aca18ac31f87d70e4a1a9c4d28a2093df27bc55a4add83d20362339c67315291a9634386a494e312a42514a2b9906127c08a49f5900610fa4f4c58f19b5273e2cb8b9e93331b0c05a82a4930f338469583ff1a7125f6638905e92ab4a7c1bd49458a0a16b41ff8c2887930f242ae48a789fe2eb2060c39f0181221e27f869a90eb163c95e47e58c321f92431c59d0cb9201e9e3897c877f0e7c9c883be8fc30f6c27c47df930e2d723eec7dd069e0d2c63147dd980a0d1c60a47918b5e4cfa0ffc56103fd1c2e32c92188e0f18c433e88750ff510ae215834f10c6319a370c8870e151afe2cc859719c11a9632c89f48d1718b440346278eda460a2efcf6d2182056483745b98b5e1afa1fac6630cb219840048cbd07e914e624792ab048d0ff60e881d307fa47cc204435f8d0a0d7a299c5330a7614f488f4533a1c214e4876451b8a363d6c29c8f608a3714ec4cc451981ba038c7e244bda19e3f4c14190d88843305c1bc43f5887e) (q (ReplayFast.packedGroup 6 0x7b45f34059808a1dac023903b0dbe0c2c02c90db0b060b1434e4059808e40ec07d81d10dbe063c24380450ed60164876806723224382033c1d1011201ac22480f480b3027416382d321b643740738576808f439c023805908fe04ba02cd0e500b2437c0338fd3215e070484781d1008e06b426d809d00ee3d64021898480b3019c7e990af0382423c0e88059035a011c87283c500fa0f747ac407d89b602747388e7301c607f437886d3258e01f4867822121b6439c3f584ea80fb1f3c2178e711ce6224414984e521b643645f3819080cf04b402390e700fa417404f81ad09b602747ac90af00ce154203ed0e7008e06b426d809d008a04140b2937f21d2020c7ac90af03ae07f4033c6f1258e1ea2023c09d21ca068c86f8067008e06b403e841908523f4c02480db02eb01dc7ac412d81be42ba06dc7a901ba31d203ec17521c9011e03390e5008a011c214846a808f011c06d407787ce439a023cfd321ca011c04e90e5008a115420c875b04fa1d22023cfd3013a1ea435692a7008a433c22a84190eb6011c13e84bd1d5a436a033c1a321be439402290e300ce04140418f5921ce0f940b290eb00fa04b402c805f00ee3f4a03ec1a321be011403380831eb2010c871809d035a01f47e987a901ba107463a407d80ce439c082816526fe43a487190e5013a10c40e0908f094a12344e14067a1ca019c1f290e680cf4174871806721cd01de867851d0da1019e0d190df21ca02741f383cd1eb243842208a6921ca0f34870806708ea01f4874401380860094033809d008a038c0e9807727461aac009871712520aac86e80d9068a07a4747908e80fb43941e690e10882068c86f83e71eb2010c875808d00fa1aac91283850a6a14cc49490dd215e24d427490da80fb3d6404e807c834743940c4c3d921cd05d60228454813b42bc04e80db9eb2439c04fc3e721c9027603a815b20760e2c35d40658a9a423a022d0e501da03c47e98f59013e1ea4873809d21da03c47ac90af01da3f4c07990db018e011481d83cd00c9011635692a7036a01145fb88eb219e09f416690d8818f075c0ea90e912524372032d0e10d621b4c04f80f11eb2019485780ed1fa603cc86d80db0196031c2208be721c6139c4948e4321ba423c1b28c80818f1aac043893521ba24a4874865120ba05943ce409f81e23d6485780cb013d02760788f5901da3f4c01e90af01b6031c874809d00f2054c35d815b270240ea04ec10d21c2112406390e901e6436c15980f11eb201940768fd3010e42bc06d86ab013a1c5c0e8908e821b0f3487340c7a15e075c0768fd301e23d6422580f321b6062486f806523d24b1c6a7409f82a6072a04ec6ad254e1aac0c490df01e6436c15980f11eb201940768fd3007a021c85780db018e24d438b90dd03a64174086809d083a438c24e84ed127206b4475833521b1027604f809d050206b40d190d8818f032c06680c70892111487090e323b212740ba917883130f14870844901e6436c15980f11eb201940768fd3007a021c85780db019607c48f492c7192e2d340a981890d7507c685781d103a6423c0e7ce7b20b9072e35d815b03131e7481d41858c3238ca0a6cdd31ba219c20a2c635069616d48e841038d0a15c43f14101839609746c540b78c72193a014ca151552046c4df40118b5e3402005c6070b4a002c1d5852a8017198c32c865b012210642d2827d00164be40088237051a14a41498b4f19ae351421f85b307ee46441f4869f25021324650848f0802170c22480491b220402008c60b0c0e17fc30483ab0309002e3038bff0122169400582a7016e10bc1f1814c8017198c32c86070bfe02442d28529178a004400582a51a8a10fc9b5919101e60fa42e1856301b200a46508417058a10542ae83fb0a820ca4947400b812209f4005810282270ff42054103829a0fac790400ba53647b41f480091942105c247840b0aea4aac0e880e70b86002c2c08445041a1052008c5a50cc614a45e280910352365c32c841901ae032c0e78103006a505c5a291e5253607bc63e843507d24aac2648417091e102c20485b70aea170c62e892b0022039c033939d25c1040e2d286630a522f1411b809104fa33ec089929b031205141bd8a7d230616bc0814189839e032c06b86070c1247b41f48397001215d420b848f08160ed410e81ef18fa4aac12680e704c606246088414828b0dfc0d48659028a07c40a685290832145c94482d114fa15c404b83a283e306a413d865b06b207c213dc65909a1051644a83eb0299044e2948663012210642d282a51a8a10fc9b583f707d2170c200869f0992328420b806b0892012415c87870815024631080ad028a39944478107012221cc43f812519362dd45a380d707ea09ec4c340919cca223c0838091028a02b40d6841904fa145c1808113050e45ac11c823719f620a4656932f06fe2f6c1d4843d005203141f485e923221574996809702a615c418d8b3505f2302428c90290ed23fa2089c3010cbe39944478107012202b431082bf19f60ea421e85e923c20cdc9a78112857f39944478107012205140bd82bf076220a415b83a9007209bc29342bf82f60b0444783010cbe0514310819d14560afa180c60106020eac15b4527a65e1cd2180c3011cca223c0838091015a33ec1d4843d0bd2149c9a787348a4f) (ReplayFast.packedGroup 6 0x46a44dc402980520d7c55981b10c3a05fc01486850ca6188c1af802d01762c1466084bf0b32145205dc121005a06c40c8861d02fe00a408b835f0896037452f8599173100b60d88191018e0bcc0bf8029022e1a148bd855f0ca6188c1af838902f20b346148cc301760d040f5845f06aa0b5c01684770ae213dc25a8b9708d6048422c8a7f1506297c1cf830088d71e442ad41b1832200a408b868506be112c0d880dd095e0afa06ec0dd14f506c608b8191089605fc014835f0362048422c846b0b5e2a0a0d8c35f00522c220c8c61d02fe00a406386850ca617fc1af861f09a60e240c8889710fe2e6c0d88a09107627b20d8c11f02762c143d38c78832300a41af84d3071205fc0d88191141106c608f8b05032312fc8918ec7225505fe014835f19da045c1af802917d6048408f8a6f089627fa014c19116021a141bc8191022e06c40d6802908be0d5434286530c0a05e40bf837d1cf603bc4469261067d117e3428e5502f106c60d88191142906c60c881170712112c58284bf137e069c25e41918322117c1c48117141e0474037817f02f20b3473d84af1a8e06c222fc45f0322048408f83890d0a45ec2af806f059a12bc2548c29198628641a082d7098a16d457e855a88bf06441c48525155506460c88aab023e04840c88a17022e117a25ec899225511ae25f846a8323116408b85b503222abc23084bf137211ae138813702f1064608b8121023e064422fc44b00dd064626e8a1a818f2a8422f8191157e048451f80c709ba290a063c19115422afc0908a3f08b2047c4d5835f018e045c0bc8137059a12a413884c5148106461af838908d60644582446b8712045c225845f1542047c4f084dd13c9117e550811706be30ec090811f148e279c225c6850ca618141528c1706fa05e405d82c501de39ec0f5801f17520bac4478eb524fd02ee34280bb06f111161fc837a88873d2c82f83cb0a7a41d221ec567166910c65778a2103ee2ca21d5c3ab158910a681e815502b6417c7ae8b771911107e83c81591ef9105e32e87e50e1a344a200cd5901c23d021fdc639127d0fd623e86830ae20c648bd43b78b1e328a1d8c62b1ae50c96014811d023e283a018cabd15862b2474a8acb0b7a00c216fc32500dd09ee36487f90e9a1b14399834b28520da416f827a80df270403789cd0c5226944e5406f80de26f447883b080df0ec434189c10b3226fc30d86c912ee11f43fc89c9248212d4262806f13850ec64e289c10442272a1d5cabb03ee28421d4c82d1b590c0630c830081b718cc06d43a382ae224a1cdc6590a1d0e5e5ac856c871719243f4437f821e4dd21b0c50b16f10d1632d813483b3076465241cb8bee06a433086630cbe2d1c5eb82991706079c32c93410482072c5ce430b978a27d2180c59119c50be62c9841e85bb166c6cc42cd8d060afe7248481191e13cc1f487de85730c5c2408388855715ac22f42a792e22c1455f82f51a1d0a9618b88188017197c005428d8c3a1b1468f91af07321424184428191a60a2a13dc2f3272e382c703919b0896075c8fd42058a0a08120ffcab503fe1b1a131c11f160903760908b04800303747458000849b26d413589b0846f147c51742218b5e005a10ec6b5073502de2b580b6841b12bc3b941fd8fa60dea0f8c9d5061107460908d1e839f2dec29641cb80161dc20e0c5a10d8906be1ab837a82cb2a84544822f158d04ae0b2812a8297052c4e341a3a62e21920c8cc3b09ba30ca0c7c61b0c3a2eba0c4c2dd23f9061e30d8b9882eb07bc1b0412d977633c2086c621174904061368355067903fe25a84ee81f703ec4b58597176a30e462193231bd64e6452240fba4a603ec2c78597137503ee4b5862b015a49dc08b85652262494a07ac4b3015a040414340db876e141c2a140c78b6a291a05dca2502f1027e2c787c6813b061c97440838696474203ccb7719321e6c251407785b62a92035c06b100e0192035c06516fe159c563859b1d4101961748b6d047a32ec18d90d280b316d496e404d819a0b1c6924047866a2d3a009c013215d01162b28b308027439400981d700b2438c023903b013a062486f804d008a439c1f383cd1eb243840718079258e33ca022c1750176011c81d818921be013402c90e30026110c04e80790d5604348708d490ca2439c82e83e5008a019487590db004a0314299406580b2438c0f28bb900c9011602282b1055a0acc86e90d921da024c5454013a1ce43a403b801280cf46345f7401380b2438c03390e1088201ac04680472076027402290df21ca0f9c1f28f5921d6038c9d180250d56031c38b82ab01b207a40f6908f20ba06bc0094067879a439202cd0e721ca0f340418fd3215e011c81d81b521ca019c86f804d21ce027402c841907ce036c7ac4083810610a48724083a1ca42bc87383cd00b101f636b876716bd019e87290e7078e019a03bc3d921c90196023903b03ca01948574067884e42bc02cc05907ce3d6202cc05921c2011c81d809d01c6019c35586b10da601dc0d681b51fa6253424e90e90ca2073a03bc04508aa027426d84e703fa075c874406781c6011c81d803f013a01e202cc047207602741f38f59007e038c61b90e107ce3d640718047207600fc84781d1035e0fdc04e81fd07b201e42a690df0d564b1c9ac92252496016407f8b5f20ba))) (q (ReplayFast.packedGroup 6 0xcec568897115e500c6038802901a6001409e8031062e0d8c82c908d007a09f455382f31102221431b806f15e6116408f8c570db21cc43c187c302be422418a847908f6038c0ea82bb088e47c49438c9d119a176201ecafb154e08f4547822f20b500160698029062e01bc34280050786068c63481fd09623b048638f7d02b6413a002c071006206b4014831700de04f41b1905901ba0d041b6906301ce037c002905b03161b0c5ad8f4b0272070c14b9061042a08cc3c2844f0e6100161b18029062e00c41b6905920c6039c002827d035a476c3f7905f1e9604e4157829f02fd001613e9063035a03340518faf0316416c0ed905f055e1e541708005009200f438e90731e964b441f1824b088641fa0c5cfaf20c608a43d7897d0541037e018823d20b603741a0813d01be22845f840df806237fc069861f0b522f0a06ec0290062034c18b8ce720f203cc76080dd09621b0c3fb81cc81bb037406985a902710376673803120b206b4014831700de09f417280df01ba416c0c58ab1043e3d2c09c80e3053a0a447d790610136082c37c421f80de1fdc80a811f160d062e67382e500e200c4014831700de04f40c586c304021fdc7d7907323ee352c1cf841d16060874582418b806200a418b8ce705ca037c13e9059035a3d2c0718139053a3ebc04d821f0d7104e6014831700de2d6c0188dff01a61a1430f81350e164ea48db81c320e63ebc20e840f20ed03761728029062e4a7406e40df807648bc7a58041007a416c14c8fae80e300c40698029062e01bc09e8aa1158e01c40ba8dff0272339c06f82310316416c14d8134827300c40148317027a2a840ba92ab159616bc84040df806200a418b813d154205d482c8dff01a601c413e8139035a01bc673818b026a0a747d781cd01be026c3fb86b91e96087e963895c831712b42588ac3157e2b1425b91c3045505d603787d31cf60dfc19d8ab912e22afa038c23d02ca416c9ba801f00e104e60188029062e032c0a78139047a059482d413981960334014831720361a140ba403180520c5c80d806f027a1a1409d8031047a04e406680cb02eb167c10f8ac509621f440ba84c0827300a4018929d062e01bc09b80dd8fde4cb45ad4031827a00a418b806f0276406c069868502721f44130825501ba339c17188d912ee00c206ec029062e01bc09b836d03de037426c86c3014e11940c5426189621a1419387d1019a03cc076837b02ea072209cc029027a0c5c037813b026e336c10f8ce7027203bc17281651ead04e60148bdd027a0c5c037813b158e034c55e8cdb02720d8c1c38abd035a01bc0aa92d504c211547be426184021fdc826839f157d095609d813702ca3d5c85587f702aa09c210fc341114204f20bfc5571f5d034e30f86850052040c18b817f10fe034c11e84b3026a04f40d1806f043e09c412a828d04c204ec82d906115224164014831700de09fc14190631f5e31bc219841e84c308f45658ab91512059413090d0851b47fc5c28ce684ab1a1430f8353160d087e08b8b550d8649da069c029062e12cc09e84590c361a140bf861f10fe2a7408181a300de087c069825504e2047c5508ab515622a8c31b818505ee221a138c23d202a40e412bc13b02c9034e342861f00520c5c081813d0966068c0378353112e2ac456387d116aa12d40694255822e32ca10fc4b3062e06c63618cf082ff19842ff85b1194e193c1f18a4d245d04f609e817f0362040c58941b180520c5c0378b01027a05fc58b8aab023e2b04342861f06a62b544ee9301161e1c8c65e873704aa2a4a0bfc029062e04bc50b8aab00de2c040bf81b1162105fe478813d80522aac18b806f16021a1457a813d162605fc58b41b1823e06460fa902e82ff047c2c985710c9e1804146413d80522bd4555831700de2c0408f8685162e13fc09e8b150c72193c2af8470827b047c09e41798d2a087c468833881ff23444aa40dd85522e2c15040bb8d861fbc154402d80520c5c2588327038e0fa45bb8b5a805302ec550868522f615c405d802913722aac558802d0b8202ec25a84bf01ba2aba014c0bb155605e401684fd017600a4342917b0abe04ec2da8aa908b20efc2308aaf04e203fc553417981761a148bd85711561031e94e932c81771a148bd80bb005a00a42af8dad0e521c8c3519155260e0d042da80c70bb902ee342917b0ae202ea063c2d706ed02ee563861d0b2e00b42da868522f6157c32986230fea1b24628402d8d0a45ec2b880bb005a18741af8b27162a2b2459680c70b2e20ea063c68522f6194c311835f01762c9c58a84bf1592157c3028adb1666229c0638e750b0d031e599839d165902ee016802906be1a14329861f017616342cc859b02f2031c61686a507523352063c02d06be1a143298257170e2d5c063813313a505e6660825716f902ee1c4802d00520d7c05d8179188a2ff4537417988b2077451c8a46818f12bc16640bb83ba30ea016c02d06be2f7a016c35f17d600a4342802d155e38bc71d402d8d0a0d7c329860300522edc01680bb018e0afc1af868522f6157c6148cc3095e0d0416b8b9711ae156a06ec68522f613c41f48420818f12d426284f309522fd205dca35176e26e4097813b2106405425a84bf098a39ec5578a7117e900b622c802907122abc25f91cb1c761dd41a08781054a) (q (ReplayFast.packedGroup 6 0x11d40fa41c38e6a00d40838e65081d06ae0238359010e05d40458fe3022a3f8433c8fda8333011c0d3938f033236c40db811502ea02240438fbf1f8219e47dc4199808e069c9a74115834e1342023c047022a06544474115808e223c0238115066a08448b5411590ba05d40d38047022a024425981ab0332256414383ad0481066602380850332200a08ac085011a021c0458fdf18b209b40ca8114838319e4802404783860234043817501163f7c1378c59008e3fd40d381c112820d2c48541c38826069e0ba84ad27ae069c0488bdd034e02440e180d58112022c4d0892d01aa2ad20e1c08d011636320d3c4ad02ea07240e181a70112022c4a98ad9160a16646fa861b124907f699681cc83eb24dc1a3891e837f244c96188ce82eb05d405681c1131206fc2628978838302340e0894f0a46255a0bac175015a12b40fa861f0112022c84a8297051e050c3859099214a174c84d864b214507d66138ec51711070e044808b1262244c2cc8333119d06fe0448953132e0e0c4c44175815a06fc0ba81a7038302340438da9025a1dbc3c492b4834f05d40ce81a6837f02340458941132e379c37b87fd1326242a0d3c089011a021c0458da90ede1cdc096892d1bea251a0bac089011a022c49889571bce148c3de894f0e1e06746fa89168217069c0ba810a837b3f6480685411ffd06de9a793ad0e6905d60468087011619646cb81b71b2605d46ce41b79b2e2d1c32c80ad04be011c5ce41a78d060234043808b0216365c9788d931d3647b45259186832f0234043808b117e250c4d082dd0e22379a0c8c8ad0c6224120c5c73d02ff099c16e40df81be22940bcc47d000905d69d6839a827306a46cb410ba54a042a06fc0df0272229409e817502f2207c0bc808d12b6087447e417982f226e404688db043a231a0bcc08d011235bc3c9870f0f1e1bcc3c687791b861a1430f8087045604849618815100a225c6d4881c82eb25d409e882b11c2257c8fe877f0e1a1c64483413d8906001209cc0df133e26244858979000a022426288f50279037e45280050272037c09ec4831061037e09c80df000a1a1430f813d254a1c2c2418804827b1a149528345095604f430e8175103e252418b895b11ce164c4b64175800a022404381211b2a1b943bc91cb0906209209ec005090626e209cc6850c3e04e4952870b027a05d4420885508ce21120bac089010e07d408e81b70dca1de48e588db037e240a09ec089010e2abc48581bd10b504e658286850c3e021c46a88fd254a06fc385884e81bf1a1430f80df027224644658089010e4b94952870b108d04e62cd8599116232f448b40df8d0a187c09c92a50e1621b4044808701164b0c39e873f0de61ba46ca8d810666166c06f4139811a022c43692c30e7a1bdc6f3896c825b0234043808b1b5237846f340df909a32f441e40dda6f20aa2069c0390dda33ba03cd1bf05ea2b7a038c85d0131012643a8bd101224bfa01ec12f004a204482340319b7e3704338402d873e49c2014c42d067500160028029062e01bc09e802d006228445078a1b08ce2852018c02d027a00a418b806f000a0c940978031007a0644562403d887204cc582403180de0644557402d80520c5c0378005064a04bc09e8685006200f45508a0f0276420c80a84b526ea00b40a7403d8d0a00a418b813d000a00c4097806f064a373401e84af05b2012450888c50efe1c341848ce102c90126099806e807b04f43428029062e0014018806f23fa1dfc38683251b5a04648a7403180de0c940978a15034e40549ba814f193200b646484f3003e032c25780b0800b1a1400280b701a600a418b806f027a00b45508ab3027603fc2b8864f0c0200c483f803d20be405429e93a90ec241d201ed07f20b2045c5aa815b0d86110c5c981cc806300a418b868526ea053c0d181fd006a032c25882031d820bba016c029062e04f4018804915a600b455f806f26021c8c3978c76805b00a418b813d006201c43428005016e03fc069806f022e04e40ad802d024a12b403c812d16a900b6018802900922b4c55f82f30d0a001405b8b09027a0c5c03781a713d600f4581845d01ba037c83f802d054d037e0d18c9918d212c43bd8f8080e301bc0d390590f36053c0d18c99032e12c48658b03096e2c12024c685000a02dc014831700de05e403881170092037c09cc429216101260148071022e489c0188b03157e0bcc09e831700de069c00280490682220a024c029062e012473d837f0675037e0388117005200c455f82f30d0a001405b8b09027a0c5c03781a713d600f406e845d244e2c0a038c0290d0a001405b817900622afc1798b09027a0c5c03781a713d600f42b8864f0c0a01c406f853b01ba117458184ad00f21b3c955908081bf417c1e1903c81bb14f429b87da80e341fc1e19050806300a409e8685000a02dc01e831700de11641d291fd175a0bcc3ba8179159205d43c0803108f6417c29e80498ae241fa018c13d00520c5c037803123fa1a1400289eb074a0bcc3bc8bad023e01240e08a888093196c0f1812519b62b0c4b18aca807b18cc31b8ac88063034c014831700de04f45538abd15e60bcc31b813b08b2047c62b86d90e621e0c0ae815f062a11e423d80e3096a0af43e8846115f100160698029062e01bc09e8005154e00c43e98e7b06fe) (ReplayFast.packedGroup 6 0x69e2b28806833f48543608c048113146c044419b8ad618e41454199a37e17c434641978b5e33e2005c4af00160432006c00d04f50656006942a8323003464b418b801a49a200cc00d003105fe00685be82eb0b3c1618374827304f42b9412d8b5e1fd208ac5a5001627ba085ca7727a233e2078c59915ed01c6038880e81bf349c4bb8d2081ab047c68140bf92ca04ba05dc391072a1572054c24326590236045806f01aa023417280bf245e014c72b80a907ce411408f80bb1cca0c92054d04300de047c05480bb93b22c32054c5a701520c92046c0d518ce02ec0788bc90119035689683e7224d02fe17280b504024812045c6852022409c300808b06fa0de41a080d511521d1c05a8b8d00de26442b080be81ab22a4002847d0d0a31b41bc834106fa022c81380d5017e01ba06ad29f002614ec03785c90ec902fe5648b15164e04ec44484bf0be20c1a046cbe32251022e34288a918da41bc13e836306fa430417281d301161b0c9178fef0076014c823815524c9022e34288a918da177c03740899ebe3ddc2a08f84810f0b2c04988ee810b2b3455b8a2317fa2c32023cc85156d00ce06b8357032a06bc0e381c912e63ae419e4011815a352a006c00d002218ac31489028023003432187d7113e163c434800d801a037c43e400d801a219c043808b002205fc3734011817e0224043888b1b2a21b2006c033001a02140088b051312022404680871ade1e4c3758d95155d00360088089011a022c02387bb0e0a042c00680d50022023404592fb1315003600888a50d06011c3dd86fb001a04e408a8d81199a253a08ac011008e1eec382810b0db6022404684970bca163c3f340478022023404580471bce042e044808d131e12644c14047811a022c3c480471bce06144d040478f122294341800d02724aa46668957008e25b2042c00d011a022c042878f0dee379c43040858022003442c8089011a126442a40338022003406f8085109621640198844810b0044044808d010a06ec37187891b8e23844af81212802241a042c01101be02240468087119e24f46e387930dd6021205fc00d107102ae30c88628143186492840859b2a24ca008c011010a02340458de70f7a1c3c05080df037d0286046808b1bce1bdc3fe87bd0e1e02246fa899311e5021606f8011001a0224043808b10c224b44a38df50e7e1ba495b8ab48023229400681390022021405080ab132e12a4952939a815702340458de70f761bdc37d87fd1326360447d40a18156163c09680a1109902ae4308957037635a46c040a1811a022c0dd86e70dd61bdc05f40858022037c4a3812d1261004606f808d011600444a3858f1bce1bdc70e88ce80232294255800d0272169c9cd80110c1a118c0428997130612fc31780a0810b02340458de70db6163c35492fb0fce0d0430d882f17fe25a2008c011010a12d445284ab001a04e42d3939b001a0286046808b015615ec6f34085914a12ac00681390b4e4e6c25084a3033e02840088085015721844cb81f703761bac3d084e08023022c2f085e70c62004448740a18956003409c88a50b4e4e6c04680a10cee1aa4430899703ee1d4c0dd40a18956128c0cf84a1114a003409c85a7273602144cb84bf1305021620684ab0b4e0214046808b0b1e379c98e85af0f6a0d043e1882f0156028406c826d2796176a06ac58f25ad011e30d8a48801b229406f810b001900ce1a58089011a371c9858bca801f047c5a9400d801a003c04c400d801a003c046808701160d640198047116223cc1a590f91fea0b6c88382c126b900ce0448913128223dc974870f100226a449b400d8112003425a8033122623dc9749335134d00ce007800d096a00cc0ba88768067022404580d4801b022c0068033008e244c1ac88f3069643ea023c00f0066022c08a8089031618bc4828046831724dc0078033022a05d61a38174822b022404588b301ab06444584033801e00cc45e84bf116d00ce0198ad9097e247a019c0330112022c198873d0dee099c38780d5022905d6044808b06621cf4133808705b90456043808b05ba251a06ac08d0116165405fc58b0bc61972019c00f03ea12fc08a400d8066003c30f808725e21abc18793ab04ee06dc06b819b093e088c31c815118be226c00681bd017e19e47ea85411fe502fe7fb90011f6211d4215400d801e09dc13c8225019a16b4046808b25c60034298819725f60352019c00f02ea0c3c00781750d5e02240438279044a248444d8c5f031602fc0cc81a70a8200cc7d940bfa3fe022484f80bf097e07d20d3c6af011206642a09090833347fc04486792139062e85390930a8242820bac089011625446139094822b0224043808b12822b6445e818b1be902fe044808d0116250456c88bd132e37d42ca8f270b11011e467859b0665003e0ba819918b2021c046808b1fbe011c00793ab1fe9003e0468199010e05d40079009022a0702007c175010e02340cc804718b20d747fa81a712723eb408a900504fa07d423a8ffd20060f1c7fc80bf001e26742d29248817f021c046808b04b63f7a007c087011a022c7ef800f017e14d42a785471fae401c186851d04a23f4496882730e3a3f941298fca8333045402381a702ea06640d58951010e022c1ae8fdb041645ac99781c28417022c043895112723eac7f0919314ae))))) (q (q (q (ReplayFast.packedGroup 6 0x85c63889010479032e00e8ebd01ca3c2433686210bf217d430f85591d120af479d825b1d461a3c07b8b7712ca093204dc01d1d7a03943108ceb02e202a40978e89265a09f40d68d4d01ee1ab434792a71d46026c1498da6800f3c24063800725323a22003c157003a3af407289db0d56492c07c8007027e3cec45c8eea818f17e42fa80c5a7f205a42ac408f8062188430f83e50ae6023c18f8031018a04dc0bb40c58c424a7411e8f13003a19b42fc85f50cca187c3358ceb1aba4a442ae80dd043245ac07684551cba0fe4684408f8c3e188401885730a6a08f413e929d1e26007433685f90bea199433580c5018e33ac6ae9291011e054c2ae8de301ba08648b58de91bb60e8407684551cba0d941fc8df0818b187c3108031253a0f9400e8665018a0c846fe923506f5031601883e502ee02fe310929d003a199430f831b144a0dea049cd7f07ca35e2047c62102c6031a036c063003a1884335823d0fd235441d9842f01b900c611480311dae0f947674065855e24bc6a64031803a3aa42ea861f0c4200c472b404d96622c341cf8afe8063187c2b28e07159900be02180411cb10076018801d012600bc0478f2b1dcd00c6310804d006227a4032855f05ae01b43128621015e1df42d78b2e80db188430f866b161a2adc5988b19166e06dc22c89a30f562a7c57f80ad049d00c6036806500620134310813880db0194018804d0cda17e42fa806d017e0f5c1f4855d18d619941bc81df0bf217d42fe85fb04a23b4c0d08911048502fe05f806d1d9502fe032866500da0de402680310c4217e42fa861f01e60f9497a8a8b02f901b602680bf00ca00c433686210bf217d430f806d18d6172c97a406d809a01b41e780cc80db0134036936304fa032c032836d0a6a00c40a980c501ea03ec22a83e5083235e477a8e411e0a1d6c0718d491b4611046138f1481f719941f78be902d638f46ba8e7f1dc237246fc830d074503d61ef83db1e3d031602683e907d63c7a036c04d0abe0b5c31085f90bea03142ae85ab00da276407d8d1c80db031403680f4818b02fc062804d019b0f4c78f406d8bf217d42ae85ab009a157c16b859700da176205fc0650062013431085f90bea187c16182c702720dc497a8f1e80cb0194161861f0c4219ac0358265049d01960328c830c3e0c6c7654065858e17d42fc932f00620134310861f0ae615741b883d706362d72018c66d006206c430f831f00de01940a54031825e19b4332861f0cd602fc18f8030817f188430f824c811b0c7c41a40659ace38c433686650cd6082c0ad81e50062041405f404d809a099c032821c809b0194026932f0c3e2734066866504c20874046837903d6082a10ec61f063d052e718822b1acd01360a5821d0bf217d4171804d0445087603280cd01b1052e0328261019b187c31080cd019603bc075821d05ca08cc0a589cd1976389c6ad823102b61e746d9414b8c3e19b4310866b13b20c2c112814b1b6e1f5c392812b1cae343408f8dad02c904ae33686650cd635fc7238f2f02b605640a6812b1c05089630f831f1ca5087607780cb00de187c1908e310f3e056c105879d10650196032826f043a03ac12f86210bf217d430f866b0e260894127821f8ab2230210ec24b04de0194138821f05c608742e593f884e3019430f862111824fe4125826f04c20b8c2e5424b849609be1378097183a2762137c62116722c943108b3910a62c4a133c5651dad094633686650bf60de40f781e704de3b4a07ac61f0c422cc2032c0650aca3cbc1e68f2480cb019433686210bfa199430f887504be098417180d901ea31ac23f84f307a207b438d8177022e3cbc03c8e5681eb019412f826105c6087407a826683b7187c51140f58c42187c5868e57043a098417180d910ea17e42fa85fd0b9615540ed8c710b9e2b7c17a8eff04b2045c51186150c3e188443a8e570cba1c3c58680f5116a094415a8927281d099e06c866d0bf217d42fd85cb0aaa3cec13381ef03ce3ccc137c4a30485099e30f85fd1dd631c42e78ea304ce0ca471081e90cf23cca133c5af19150876310861f0439098631085f90bea187c9b182eb043e0134460425f8c42187c06580f305ca08cc12accbb1cc101960a986210c3e19ac12580ef01e603ac12a93c30722106421b8399078e019412f827d1afe1d6c6d3425f8c3e188403288751cae2c3413e81d114b5095633686210c3e19ac21d86bf0cda19ac21d861f0c42019413e8f251cae2c341288d751e22367c20e81d10ed1094630f8afe84974cbc31085f90bea187c06c804d043b230410e42438c42187c5a142338c423c4c409823c8463054c310815b02b236ac0638dde8417082c6f6422b8cda1994335815b02b200c43ce8dec844b4cbc30f831b0c4208f472981b902ca08441a58ec2818b17e42fa80c50eb9088e2fe861f058a0b0416383390e021db4777421f8c42187c68c421d8c3e17243b68f3a8417359c0ac8e308403187c460411d823a1c9a0e1c4b1038507d62be85d12841062e66c8ab481fb186432e870d0d921fe4398862d09fa1d8c9cb8dad06962cec70587cb285203f42e385c502aa11cc0c541c38cb64e6a064c579019220020e0c61d0d260032070c0e1050a0b820dfc9d113a906f636a801883772efc51f41b7966e163c04241af980207220d5c2c716d1) (ReplayFast.packedGroup 6 0x1163a691508087001c571803f8242066201dc0010419001e00380319646008655685650c4a19042c7810a800f001423e813d1432001c037401d80464652003cb0f163604745814001804200040328021000e3cc400e8eb70ba63cba010c0070002188430f802100624fe41f3804480630fac000402187aa0002003c0010c4219ac003804300aa08f46a88219133205cc03280210002001c33580430c4208f402a8d51043226640b98f2e8043000433580070086188411e80551aa208644cc817305a200842af803107a200fa018c55f0002001c33580430c4208f402a8d51043226640b682d1004217e42fa861f11822c3472b8559079600c40358e6503b6048401d40318062007433586210086000411e80551aa20374336843500da351a018c001000e19ac0218621047a01546a88219133205b4018406d8086000402a80071aa208643358621047a26640b6866d038e007406e80e9253a3c4c2fe85fb09424cf406c82d3184101ae000804305a217d42fc93c30ab1010e010800700020074310861f0cd6010c0b983e70d860aa412a404380860004797806587d23c7a021c021003a188430f866b0abe010c731803f00da32ea021c00107a23c7a01fce831e5e17e42fa861f1e0a1564049403b800205cc01d403180020204003816702e60074332861f146e0dcc2224021804212d42d5893a8043001c000866d004200c401f8173036100fe000866d0362000401dc16d1b9500c6010866d022e07340038001006205cc3614031804219b408b81c71e3e00041e883dd1cf637f47828e411e5a3bd423a8bef088e01f2010c007000200c401083e71b96001c01885ab0002007431086650c3e09340b38a3725de23e2010c0070042000430f8f1f02e61212018c00102da04ba010c0010cda199427a83e709e5001e0008ecf07ce3b2a000c043000e00740358535000200846b18e911cda34a489d92330d5600743108d3f00f601fc727803b007e054c94e81311b750086000806b0a6a010c003801d0c4219ac047823d253a09f44808021040e00c46948e7f055e33f496892330e3a1aac170836300f601fc01f8153026220ca000c66b01364da4336800704323544031843f00be00ec310823d04fa01ac021801d211a02a42008d750a6a185473f8d9f1b920abc03d806500021acc0da8721279a0b82054c01d1d65026e003801d1d66023e0038d750086001c73f806b011e010429a8cff24661aac6a6408f800e3982035c0070c42187c0354043800e188430f804300d715cc022c8c11e49010e0038d75008602f4022808f000e026c054861f0c4201ac1b1823d0a6a3ca47808e61056601046a686ab0d664894390838501c23c444218d9e813702f40218535000e3c942a4809b1e0102f602180070a963c92022c0071aea001c7808043000e0114054c5491e4901160478535000e011404dc01d1a52187c7948ef3089235240a9831f1d95011600e866b008a0aa44218e611e22010448d408f803a023a021c01d0086023e0038eb28087157c29a80070062174c794854f1e020fc4021804580c608fa021c01d1a52188430f866b1cc201046ab8f111086367c154828516fe32ea018c0071ae900be2b0843c800f001c0188e63005e010c77a851d0c42187c0224043806222ec78a80311af2007475b80071cc601041e28f05123614d4021406d98e20a8a018c3cd0062131c1e6802f0abe18842fc85f50c3e154c4604043811e00ba018c02f0abe18842fc85f50c3e087a017c06d07ca35fc00383d9005e007475e8d4d0d5648940218929079a0f9478483d91df20e04799844707760ee429a84751c0622e40f585350bfa00c41678e7b0d2a49fa036c0070c42187c7978e63079e02a42b940438136010c1f28d7e8087026c0218535003a17e42fa80bd079a0f641f285591e123be475e838101ca34fc35586b3244a1c841dd8385088e3c6c799809500da391a05ec09b000e0f94733409b800e398c021809b015314d400e8f2f1af23adc78283db0082039477a807b07021aac91292330776112479885491d060824061409b879e3cba027c5af1a0d010e00e804f1d7a35fc00380e51dd6010c01786210cca187c723837b00f61acc390825304fa01aa036c01d1d7a3bac1b282b10bfa355412980e11d4609f46d382c90d5e03b456e833a809f188430f8572805f00bc6b6804f1ab5010e1e283db000e399c7758f091afe010400e8ebd056219b431086650cd6391c0ea804308823c6c421838f084e369c8db80bd0299010e6bf801d1d7a03940958190800f01b40034031902e2142003c01d0c4219ac0668031017e02a408b8043000e157c2fc85f5013615641e681768153001c310861f1182001c00e80a9079a3adc00380a9079a35e4021800701520f340628dcb0a6a054c31089670d5648cc0638c3d1d3d031e89d8e82818b0074310854f19d637542e98dba8153157c0634043800e157c2fc85f50086031404dc08f000d024e29e8b34811f1884100404380620074310861f079a35e475b8ef501ca353c35987210086372c67580a91d0609f4157925705c1010e310861f049a010c6fe815700dd010e33681a2800f001c1e783cd1e5d001e018801d0cda19943358093011e0fcc75e8ef91e12010c1c0809b029a001c701816b01e6032c3568d4c81e70074310866b019b)) (q (ReplayFast.packedGroup 6 0x185c54b8ac50c5620fa020c0970066000c2b28c0f165100ce2b28c0f1441008625080068023000c330865f0cb2198c0038011004205ec151803306f60df46b584d50826071c0b6875480670044330802105521b0c008866100420a8c32f848f0426044c1bd8143048d00860088021008202b436180328083004401080ad0066198c02081c702da05bc76840418022008405682e30cb2196c9668b9c8043198c330865b135e2d1c0e440118cc6010432f801102a6198c32c865b000606b41b1837b23b606bc26a80ad0526104c010840b0226123c20a85b70aea4ac496c80691d7607ea010c0110cc6196c32f837b06fa05b40e38181259a4b9c0d582e68023004405a86630cb2197c32d837b0d8606ba008c2130022008400440418532072c0e440218cb2104c3318659015a4eb40fe401186da044c29c40038d0e00440928091096204342d28179000615b44ec86270229000e00884b1021a000c5d086c305320082008c00300221b0c4618c651a950046008817900060daa010c31d10f6000c343840b07fa123c12381ab0b9500460088021006719642098b60804312c4035829d02f2004400186990042352c461875100de010442b4021800605e418f4003896211fc3e8804d057212c46358453183a00cc001856504fa230472b8b3115be14d457f8021159900ce7788687096200cc216809c800711fc3e884b100060136405810c8007000c60e82b900832764026400382a6136c0d68363000602e437892c7248606b40a984db06c6000c05c86ef24621bc4941847f0fa212c46358c1d0d0e017405480ab0082043409c83cf0a6a3dc41c28f73082632fc243849d1e9207647a6405d8d0e12c41ee88bb0fc20f147bb8f7b070a14d407f85c90111000e23f84b118d61a1c001805d07ba1f847aa405d81563d42001c687183a054c258827d035a0d8c001876900d6043402e8fc900c20a7414b90a9216e02bc859405d835a09f40a98769096201743f083b31f9e1fa414e8297215a42e485a80af855a1c7a020c27d218a3dd43b487b11ff6010403090d681570fa489a40a989920fa477d409d902621ea04dd227000d024e2d384af00d5023e192881a804f19bc15440018002009a041c001112d01fe000887e80fb0004084406d8002468a035c00123410186000897e808b00043094031935a293c08f8a2c805712ac0034019a4de006200bc097034e005c0578990802f005c4ec8011800212c434385a70076004443f80ad111e1a940308b47048226ba00bc0010aca1a1c00b80af006227642d3803b0d4a001c022930f00561f5c3928739013a06fa022cc93031900c62b280af148a2a04179930f0fae1f548aa89d900021ce431286870c2e169c01d86a514a6001c1ad89a7069e0cb42bf848a802f02bc55840078062001c03580450206001409e847d00da005c6208ce9198e16644f88be4802f01b403e801700da2c146258cd10b3227c4557407d80fa16bc691407d897e480425f807d0b6a313c8de8cf680fb16ac317803126920ed4623819680db280c4fd8221140d01ae018806b08fa0014022406b800201ac0188007008a1a1409e806d17ca2abc5de89b917b22cfc5d98827027611645e0847906a61e0c1248bce80db00c4022813d00da312c62089e3186a12fc03dd1c323f901b60188045027a01ac587863105e61864036875f099a132c3bd813b23fa047c22c8c570eea1b64398869b02ba057c84483150a0613f4071835102fd01b6318806d160a280c09d818880db2c0c233806e808b0114573406b808a00c46548d0b000a04f423e8a051a4233d45f98467189901165568ac3008a01962cb861d00c901165618b1d069618740188007038220342c681f50b3208a4646804501222bda022c363172219cc0a2404385e60d2c35040318062025c5914031964602bc018859b1646185c36283b1158500c658e8a951646001c04889d8804318c4179859d284e0d3c05587310ff20c443878e350eae0cb2003cac300d62ab40e08031000e165c2cd8b8e800f01140218031004212043418007016e19cc2cd8b5116ce05145c840218042166c5ca4031804201140188683164500c60228031007603c2018c00715ce00c40368597163901b60228043090202dc5568b1f15ae032450c404380de010c4ec806d0086011403d8a7311ba29f41fb8a751afa29da03dcaad00d6010ca01936d186901b6135804280d7001c5734043808a001c036847d00f601f40358bc700fe32a42b883ed16c6010a03fc07d000e01ac5e3811b00f62d9c022806d12ee32ac11786bc80d701ac03e807b00fd01ae03e81f3008a01b44bb936d069601aa03fcc4116a2166c1de8c3480fb01ec0368a29008a25dc53a862d000e29642da82db0106290203dc04500da25dc0a9800707ea01ec5398a5914ea165c30c862d0b6a01f452883470fe901f6036807b000e01140a9897714ea0fd453985610d0600ec52e80c114c501ee003804512ee01ec5e38bf503e61f241a58bb280f7001c022815307ea1a0c26d807b01be01f465480c90b3231fc01d8cd280fb001c022815300f60fd4021936d189901ee2cb811b03ba2b0a036c00714f232bc5fc936d18a501ae3e48bf480cb03f4006404596362b0c50c8007008a2f1c5718121210a327a022ca1915862ab40fb80450e4a1a9c30e8cd919f1) (q (ReplayFast.packedGroup 6 0x2ac2022c003000a0cac85e401f94ca0112005c0d709ad000e0558047010a000c027800b003e011c04b8cb30169013e0278003003e011c04b80c3030e02d2027c04700f100fe535802e8053186c22c862f0d35000e0148003019500a60558097008e00fa001c003008e02ac05e8029013a02fc07a81c10c3a03047648088805303d4055861d008e00a406386310fea16bc044402981ea02f4055804f00520d0c070402980520cba027c0470381012609080e2808f163c04440078276001a01bcfeb213606cc8214029805212cc2cc80b88053025c2588137006e2d04014841b018500de25980b8805312c40788136800702a4014859b013a000c07d80970c3650a2017c14b09e500a600180ae80370e7c0ab400b8132000e04480ab000600bc1a0801b027606045004003805204142c8802f0682006c09d800b00062b9452a83c101bd00be017833904ba00a408280890b5e100a017c01b0276002c0018029020a02ac017845b15c60194062402f8052041401780890c321644362402f805202ac00d833705e204ec0c081050c3246bc04484ff0606034411482870986038200dc00b000600a40828619003600bc19e833b04ba0bc404480ed09fe2f343db86f70ffa17cc3a2845d15ca264c072402f801612c40e381170682006c07985f30052041430c808909fe00bc178869b01561c8c182402f8052041404485f3067e0974643401b801612c40e4800b000623a425880a7014600dc00d813f0125006e00584b1000623a40538037014607bc0178047003500de02e80070272034a017c00b000623a4014810f01fa041430c8411255607bc9e1839501b21d6416786050aba00bc07b8f348017002c0878029020a022427f800b026e04ec30c85f3006e0d040248149028612d422b861118aa0cfc12e892301560bcc0354049806e002c09d81370092130404a842c806f0124014810501fe0224005813702760cec3088143000e00dc1fb84b502350126005813702761a240368049009e0cf2024c029020a03fc005813702760124027c297039101261a08089026e04ec19f86110c0a183c0a1800707ee4f0c05d87bf22ee0b3c2ae81028017002c447800b0052041404485af009211b40664049811200a408284ff0c324e2406f845d0c5e044c3fc87b50f9a108c4bd400b8186060402480830d120d8c0c08089009212e400589610139002e0148105011213fc07684b906461fe43fe87ff0f4a1e2c35187091b8e3aac1fb85e90732386400580c52302176c2c380e70429012604493890b5e242406f4037826e04040a180072786172c20880370a224dec1074029809e00a40448091009216bc05585a5011a0ffc30e86c50d961f9c8d787050db616148b385ed0bde09748af8303030208a419e9345069902ee234833c809f00a447480890092196c09d813702a21dc425a8689027e126c0e480a301b209b4027833f067a034c308860525560b3c0a183f70176046e45781028053046c0a88003026e04ec08084c11a860364014842d272a184430782ff05fa0cf424d82930286202415b411b8236040c0018091011216940b1411b8a6a03dc00180ab0c3a02240488049017201361ff811b009a22ba0b1d01d0732058c066822101bd058e07983ff05f21dbc3c480f1092105760ae912082a304dc09d814900ba001c04a860d072616940698cfb0ad214c20a4c13b026e0522087c13b111d038e22c846e811b038c09280de8047080c3f980350046101a023c139028501160878044803f007c0468151008e032a0a8c4810009023600f808e806300c4037401f82f2007c3e8847f00de025c08f80aa803f045c25881c7003e352c0bc847f16ee1b0c046806e803f352c19384b1038e07a4001844d1776384c00f815116b605dc037415fa0d2055485e415da24a123484d41578c32105a0a6cac90ac22b1a0a5c48709b1001e2518006829312940034143894e001a09fc4cf000d04ee0ce80068273118c0034137895a001a098c4a9000d04ae32c8006822b196408a41258c36318a08ec59716dd046e282862d040a0ffc22d87b7150a4d5c8bb4113a6a20222086cc7b0fe9042e55f8187158904261a58ac0817f0bd417980be809f0bfc1e4400b8016013a082c00b166102160058084808f002c0234079801601e2081c00b166903fe005822681fb002c35f40fb80162db207bc00b0ed903d6005870081e7002c0c140f18016345a076c00b10e903960058c4881c7002c66240e1801630c206fc00b199d03360058cdc8197002c51140c780163092062c00b187d030e0058b2a8183002c5b540bf8016304a05ec00b15bd02e60058afe816b002c58c40af80162a7a055c00b156d02a60058af0813b002c566409780162c32049cbd301b102260058b368093002c024406b801616bc630405d8976001a026c4b9160900ce90a86c103e1005e90a86c11691002e6658db70fb2185c0058afd0d89002e6db87d700164f4451394188017005c00580910065002e005818d0b36214c5494041892a217a005c097009a002c0208aaf152e2b1456c8bad069e0ec439d8b811651010631e868702920c7c22889d88017025c020801700162762020c04100d50136026805d008306b4020405d809a025c02e806b955e2b1450d91431609017632d80930c7d013604b804d002e196c67089d8809b) (ReplayFast.packedGroup 6 0x2062d78aca80f7018c97940058106001203cc0d3000901be06a919680a30b6c544404785b62a1a013c0790009003e33481c6801728441a580bc800b009c00580df001e0014023804f018200c402891b500dd0146053807b0149011e013800f000a002c06f806f03f2137c3cc8777008e2a8456091fd157d011e00580df00de07e426f879722aa382a007c027001e00160058b05155e037c002400f8016037c25f804f00de2b04580800f155501166968aa0804f0364005401d8212013a005c0b501c6024c00e8bdd001611344cd855f1e6a0114070800b0b6a009c7538e1b0b36273a022c00b0139009e54d82db0129002e005802701c2011464c814f01ae17345054045808a002c02340458016009c73d833b0c0a054405a400b804e39ec00580fd13661f4c05d8087067d009e0b4800b804e050c07781590b06002c02383390c0a0bf4046808f02aa024c5f0400b804e050c0ac810301c213a4361829d1416002c0a580d102a204c43964027816a004c05a80d102d60fa40228051004e13e2028c0d10d8603a40288349016101160b580f300aa024c120821907d2011491780b50692020433784af164102061f484f90169011602a809307d203a404088ff174213e4022416b81c602d2079c0d1016b02d4070c0a901c102d60b6912b02d644bc3e0800b016a350c26b88e303da1fc490f891d01e505b60b68b1502df12fc593416d8b9216d4897416b80161732086c05915fa0432011c61b0c3a008a0b4c17d05bd011e08d91168013002453340018002011a001c1c30005059e0008740816f02dc0014163800210c20b0c3fb0005057e00083aa82bb0a04001415b8556000a03bc00100ed0566000821082af0d840014155800233920a8cbd5000505260008a9882870004997413d8a5e000a09cc00113e504d600082fa82670004215412f80021f72095c1e30005047e1168002823700044ca4113800214fa087c7ed0005041e0008878820b0004437410380024a2a080c001037103fe00088e881fb000414440fb8006000433d40f7800225ba07ac0010dc103ce00088ec81e325dc00140ed80024d1a075cbfb0005039e707800281cb000492c40e38cae000a070c6b70005037e241800281b311f400140d58902000a069c64b000503463418002819b18e400140cb80022aea064c001196d031e0008cb8818b000461140c380022baa060c00115c502fe0008ae0817b000450940bb80020d6205cc001196102d600082ec8167000465a40af80022bba055c56b000502a62b78002814f00044ef40a580022eaa051c001183d027600082e8812f0004574409580022bb2049c5710005023e32a8002811b194c001408b80022a32044c001180502160008ace81070004877407980020c6203ac001181501960fa8e0680bb00042cc858f1929015e0048a1480a7002451e404f80022b9201ec13b067900de550834b00630004552402b8002124c2444023801228c200ec01d00de000c2419122803b00740118f68803b448c01581530d860f8400e815f2086014c63293a9025e48bc0838fcd014a1f04027805c803b000401581530d8642f40b08b772086071401b801d03f208da015c00308fa448a011d0bd00ea054c0ad890d262e410a009c8f1000500462cc8597185500260008009160a2b8c0fb84e313d61e6466c8b0a80132aa455f800900060004571834b0c3a1a0c583819b16124c1c0a280c922aa1d045698a4900762bca004c00115c6019455f400180022c040008009160a0884585400982f2000a002c06f158a04cc58840018006000418b8083000a047c03740058022000c00080050c9a00242c681350106163c2cc859700260ea40158afc8027020c617802b10421dfc38683090452316c0018001000a193418940118332020a000c00100ae023c001807900ae00040978031010601bc0bc80110026021401e808b208e022429e9041040600d41c593752066008c12b90128113287c5938439159102160018057000204bc00283e520850046018801080f32c040188b1500ae01bc04180d50ff2000c3428e2f260d015e09e800280631f14001401182ea487a003c4b5097204dc003400180060004042813d02f201e4342837906fa0b149b182eb16ca03ac0e481c5026e4ea469e804e8003000c09e8685011615c4002864700221f141bc805700de00c40f5800080af000c09e868501160de49bb806f0006015c00240858006021409e868506fa0de40f3901b10250216001808502f20262042c0030d0a0de49c1837c80f3000c342837906fa0b14259813d0f8a22ac03c81e716ee19d4274806f00b21d9203cc0030d0a0de41be82c500f2275a02bc55f07d60f9402b408380062ad4555817904422aba03cc0030d0a004403f405780061ecc486864d1efe056483d404f81660572018c003000a0fac41a401d84c62aba004c003000a196c2ff812b20220c5c23e8d1b009e04bc00485b71942101453680308013000c02781a90bfe404418b86630cc204bc002860707ce0f84361852b087e4abc004923d23ba48ac50680568013000c095868500120dec00e80b2809f000c2ff9011062e198c0d880030cc617fc8088317034604ac002847d1a3616dc204804f0816055420293a9243a0024965875480d704ec19d404f898a12e44fe4047943a2bac5928ac72802)))) (q (q (ReplayFast.packedGroup 6 0x460038005003e18740008229153a026432e8cc900ae0036386921500890026009813b030212e49c98ef6800f007c30e80010452001c32e894b0e1a485455c4007803e000411485970b1e001c00880650191001e00480270042163409a85990236007c00082290122001c006819e8023165c004811b0042007c00880a306863032004c11b000a007c0008229004e08f45b88fa90012008c2cd80170e4600348aa80cd0a16073c11d82170a2616ac60d867c8047187432e894b0e1a485400b880d0111002630e858d0cce1b243fc800901be02da010c11b000208a400f8033000a1874386865d0b1e1c943a6872322aa008433e85d106ce02ba010c5eb0c6203140af86a0801b1c8c8aa9307001a26dc33e400d803e1874386865d0b1e1c943a685d106ce03b2004d30718f62c540b7867e800b007c0008229004e05740668623001200142588131001a0094019872322aa19fc9838082801b001425781310962009c0ae8605003e0004114800d06820cec0c0802100a604645df8193098a28fa010c01f000a0034257861d000208a41a5921500ba4622006c02702ba033400284b100ae12bc098801f0c3a0004114807502324ee40dd40058012009c0ae86230c0a17fc30180d1003e18740008229000a003401d806d0ee2163414a929d0fd2008c19f85cf068206942088b4b004100360ae862301aa0094014400582ba17fc0688061019a003403f87e9039a2124002806e80530344019872322aa2e9c33f402582ba180407a8133004a00cc089872b0e1a2efc37e80a1009216349c38106804b057406681050b6a03d42ff80d1001a01fc0838073025d002601380010452002400f802500661c34068815d0bfe08f4666861d16e61972012c027001202ec000815d019a475401293671f52027494c80d501a212c40758029027e172416a88de8053000401380eb0962007c004815d019a475406a80d1045200bc0f48c07022e0014184806f0e5600ac1cc86fd176203d2004c02701aa03440008029001212c4020803f02750026000802702ba0d0400f8229001200ac90a8045061100ae31180cd0e46455402c867c80530004013815d019a4754012936710450026013815d019a059c004402580aa018c037402382ba180430280cd0fd20ce410c807b192201ba00fc9eb167e00dc55a88d70015007600080270b4a04d400340138436003c02f805b0389003e07f8039024e09d2006c15d0bfe04aa003c5a5203a043c1c68cfb01be007a000c001000e003430c85610b2e003c0098aa10c6221c2009c007001a000430c85610b2e003c12281c10ff2020438a867c801f032c04a863101e2025c04392a2801b003c0068007000227ac02c80130c6226342ea87f4802701644f5800715962b242c791d2801b003c29a801317ba2b1c55889e90019004e06690bb0cce03ea007c013001e009c00980cd02ba001c05c88a1009d004e09c8007019602bc02c86310017163c3fa4007800200940138341006e001c060800b002600ac08d80cb015e0164179858f04b2037c08f83af074e02f402786ed024a01aa009c007001600ac007c027019a0574060815b0732025c1b7804e8017001c0008037004e03042b085970236032c06f809505e605840788259012e02f40c281dd0f12045c0078d110135001e00080270696001c28b814d019a05742cb810b1581001e1a58001006e0094013802b159616bc2c7805102360d2c1a080df023e0ebc1d3801d07321bb409281d100d62842000c007004e00040ae8601019a2aa455080311566051491f80470ff22e343d28ab10d22004c5534007804e00040ae8605019a001c01183410236007401485b50056165c0288459024a01ac51c800a80a303041a58abe8057030c1a58ac680532b241a580948047008c013800101aa0344014803b00f900a60138001004612bc003861d02ba188c06a80d112d62272011c61d004e00040ae80cd0219001e30e80270002057406680d501a2039c2d1810d0002034401380d5027a0e64073858d02ba18045c680230696001c02981d11421001e1a58007157d008e06083990b1a074405e80078732163401380d51a0a2cf2000c00100460144003861d05e600ac0ab8b8d012201d41a5805d018213ec3f38029009d01d630e8631010a2e5c0e08074810b18c42da8afd0fe901d65cb812d018d00ae011800713d20704057861d13f1001e0038bdd24a6239455a4007955e014401186310002055c5c68a270b92235c3068f390fea1ee4003802a80a3008c318800100a2026455a8a27017600ac2d78ee90fe9014654e861d004600040e08099011602bc80780848047008c028809d02ca43540a485970a422a82028c0230102063c0008c930f8e0b5c0bd80508047063c000802301220464028c6c70d462b2c4518abc8047026406580bb013a063c028807513ee442a000c023158a286c5828aaf02421a9c0ee87230b1a165c2c79155000215b4059923f1a69008e02b8023011a023c04f8a3f1476061a04fc1c10b1e2882047c023017a0236090808d009e4214065408d82424c94a008ac08047008c4fc8ab480fb02ec89940758b5e027a038c0270fd2169c73280ad02523574038807501b9007e28580b70cbe033403e839702ee051c00f40098182014c0a28008810f12fc027401984120062041c4c51629) (q (ReplayFast.packedGroup 4 0x262cb834b05e648e48e48697130217443fc87fb00d208240e987250e8636b402580f9046a06f437a924b2466050406d8cfc800b00140058065000a002c1a58001001e2ac43d18008801f27ac002800b069600040558ab3260e062c3fc400b8062030400282f30016004c12c400b8182186c0028631001e196c07280f7001602ba007c005002209f405e80c1000201e42af8017001a003c061839f173e00b43e187ad0e1a4e9c09185d7084a04742dd8794801f000403c855f01561dc404a800f015d005e0188599001a0042009c58f015d003e4a28136801b02f403f80be800b0014550400981522aca002c9eb0002157c00280ab000f2b241db8aca800b2fb45634001800208a400f8009000a00342cb859b000e2b1c00e8a88800f0004114801f000a00342cb800900ca004400e80c2800b00240038005003e00041148027001e0194008801d0fd2039400b40118c3a022c1349214801f001c0028099003e2afc00380ff001200140008229003a01c4563908d00362af2004c007000a007c0008229004e01640088013001e1fa400b8ac515922afc3168008802f08a431880650182002404b400f804e0004114801f000a004c00380110b4a2e8c11c8135001e00d42868836802700342c780af1596058c021400d80ae187432e800d1991) (ReplayFast.packedGroup 3 0x1fe439286a7017a024405f85990d15001e0008005004e00244f5855f000e00040028027001227ac2af80ab01022b1c2cb8f348013054c4f582f30c620d2c0048369019e1f24340874d0e9e1d2c03487250e6645546d68b3b272e012c0f080f90b76006400a84730d3614040548093165900261a582f302a6157c40681c10b2e0024005800f0e0e466c2e88c72801f165c1a58209001e17448fa83670dfe1d343668725046a012c6d6400f83ae0d2c318867d131a1fe43fd819519fe1c9439984cb0e0636b40338b3a80170d2c2da8545260e01a410487f90ff61c9439987431b5a2cec02580f9046a06f437a80db1465))) (q (ReplayFast.packedGroup 2 0x4003800301260402001c0cb0c620bcc06080050452000400180c30b2e096400480e50fe9002605e80c100f2157c1a0811b0cb602bc00685af02220e7c01e825d0b71000e06582f3018201e42af80ab0b4a02542da80090682046c08a806d015e163c12c80bd001a000c0268136801316d431880c10cfa) (q (ReplayFast.packedGroup 1 0x2ac55989eb076e2ad2003caa913d6165c003839f01522a9c55985a703fd001e2cb8aa90abe21aa002c003006227ac2cd807728522a82001c9eb000a) (ReplayFast.packedGroup 0 0x855f0006001454380071562)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36165 : (runProg 6 (evenMask 217) (s36165,get4 s36165 0) p36165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h63 h64 h80 h84 h90 h91 h94 h100 h103 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36165 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,Z7021,(R u1 Z4 1)⟩,⟨Z782,(R (R Z4872 u107 107) u117 117),Z782,Z782⟩,⟨Z1885,(R (R Z5413 u90 90) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z6224,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4145 u20 20) u84 84),(R Z7289 u44 44),(R u100 Z185 100)⟩,⟨Z1079,(R Z5043 u117 117),Z1079,Z1079⟩,⟨Z2287,Z5561,Z2287,Z2287⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6432 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4334 u91 91) u107 107),(R Z7688 u28 28),(R u1 Z404 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2515 57),(R (R Z5775 u106 106) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3501,(R Z6634 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z599,(R (R Z4606 u107 107) u117 117),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5275 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z6028,Z2735,Z2735⟩,⟨Z3716,(R Z6878 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4012 u106 106),Z7062,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5438 u91 91),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6286,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z286,(R (R (R Z4176 u20 20) u84 84) u117 117),Z7380,Z286⟩,⟨(R Z1123 u94 94),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2342,(R Z5619 u107 107),Z2342,Z2342⟩,⟨Z3333,Z6484,Z3333,Z3333⟩⟩,⟨⟨Z459,(R Z4388 u107 107),(R (R Z7754 u28 28) u40 40),Z459⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2582,Z5817,Z2582,Z2582⟩,⟨Z3550,(R (R Z6676 u40 40) u44 44),Z3550,Z3550⟩⟩,⟨⟨Z644,(R Z4679 u117 117),Z644,Z644⟩,⟨Z1732,(R Z5299 u117 117),Z1732,Z1732⟩,⟨(R u62 Z2792 62),(R Z6084 u40 40),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3764,(R Z6897 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4059 u90 90),(R Z7130 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4958 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5473 u91 91) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6334 u44 44) u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4232,(R (R Z7451 u28 28) u80 80),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u63 Z2409 63),(R Z5712 u106 106),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3384,Z6532,Z3384,Z3384⟩⟩,⟨⟨Z515,Z4443,(R Z7847 u40 40),Z515⟩,⟨Z1553,(R Z5200 u90 90),Z1553,Z1553⟩,⟨Z2632,(R Z5894 u80 80),Z2632,Z2632⟩,⟨Z3596,(R Z6726 u40 40),Z3596,Z3596⟩⟩,⟨⟨Z683,(R (R (R Z4759 u20 20) u84 84) u107 107),Z683,Z683⟩,⟨Z1791,(R Z5332 u90 90),Z1791,Z1791⟩,⟨(R u63 Z2839 63),(R Z6132 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3826,Z6931,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4107 u117 117),(R Z7234 u44 44),(R u65 Z70 65)⟩,⟨Z1032,(R Z5008 u117 117),Z1032,Z1032⟩,⟨(R u57 Z2102 57),(R (R Z5504 u91 91) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),(R Z6382 u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4283 u90 90),(R Z7590 u28 28),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),(R (R Z5116 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5741,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3446,(R Z6582 u40 40),Z3446,Z3446⟩⟩,⟨⟨Z574,(R Z4561 u106 106),Z574,Z574⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5231 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u56 Z2667 56),Z5984,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3645,Z6817,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4804 u91 91) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1859 100),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2933 57),Z6180,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3864,Z6979,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3978 u20 20) u84 84),Z7026,(R u1 Z10 1)⟩,⟨(R u1 Z814 1),Z4884,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,(R (R Z5422 u91 91) u107 107),Z1895,Z1895⟩,⟨(R u121 Z2959 121),Z6240,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7298 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u30 30),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2306,(R Z5577 u117 117),Z2306,Z2306⟩,⟨(R (R Z3315 u120 120) u127 127),Z6442,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4342 u91 91),Z7702,(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2524 57),(R Z5789 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3517,Z6646,Z3517,Z3517⟩⟩,⟨⟨Z615,Z4623,Z615,Z615⟩,⟨(R u1 Z1677 1),(R (R Z5281 u107 107) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2743 u61 61),Z6036,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3733,Z6885,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4018,(R (R Z7072 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z864,Z4929,Z864,Z864⟩,⟨Z1954,(R Z5457 u91 91),Z1954,Z1954⟩,⟨(R u57 Z3021 57),(R Z6296 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z291,(R Z4190 u90 90),(R Z7403 u80 80),Z291⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u126 Z2377 126),Z5626,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R Z6494 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z477,Z4396,(R (R Z7762 u28 28) u40 40),Z477⟩,⟨Z1461,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1461,Z1461⟩,⟨Z2602,(R Z5824 u117 117),Z2602,Z2602⟩,⟨Z3568,(R Z6686 u40 40),Z3568,Z3568⟩⟩,⟨⟨Z650,Z4734,Z650,Z650⟩,⟨Z1744,(R (R Z5313 u90 90) u91 91),Z1744,Z1744⟩,⟨(R (R Z2821 u117 117) u120 120),Z6100,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3780,Z6901,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4068,Z7146,(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R Z4962 u91 91) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),(R (R Z5479 u91 91) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,(R Z6348 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4256 u90 90) u91 91),(R (R Z7481 u40 40) u80 80),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 Z2417 63),(R Z5718 u107 107),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3390,(R Z6548 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z540 u91 91),(R Z4515 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1558,(R Z5208 u91 91),Z1558,Z1558⟩,⟨Z2646,Z5918,Z2646,Z2646⟩,⟨Z3613,Z6756,Z3613,Z3613⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4763 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1847 100),(R (R Z5348 u90 90) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6150 u40 40),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3830,(R Z6938 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4124 u20 20) u84 84),(R (R Z7252 u28 28) u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R (R Z5017 u106 106) u117 117),Z1047,Z1047⟩,⟨Z2145,Z5513,Z2145,Z2145⟩,⟨(R u126 Z3202 126),Z6400,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4294 u90 90),(R Z7594 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5120 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2488,(R (R Z5753 u106 106) u107 107),Z2488,Z2488⟩,⟨Z3456,Z6593,Z3456,Z3456⟩⟩,⟨⟨Z581,(R Z4567 u106 106),Z581,Z581⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5243 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z5992 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3663,(R (R Z6843 u28 28) u40 40),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4809 u91 91) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1863 100),(R (R Z5384 u90 90) u107 107),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2940 57),Z6190,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3874,(R Z6993 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3988 u90 90),Z7041,(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5427 u91 91) u117 117),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2963 121),(R Z6256 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4160 u20 20) u84 84),(R Z7327 u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1106,Z1106⟩,⟨(R (R Z2316 u46 46) u61 61),Z5602,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3320,Z6450,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),(R Z4362 u91 91),(R Z7729 u44 44),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),(R Z5794 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,(R Z6654 u40 40),Z3527,Z3527⟩⟩,⟨⟨Z623,(R Z4636 u117 117),Z623,Z623⟩,⟨(R u65 Z1698 65),Z5287,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2777 62),Z6052,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3739,Z6889,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4023,(R Z7081 u80 80),(R u65 Z30 65)⟩,⟨Z884,(R (R Z4942 u90 90) u106 106),Z884,Z884⟩,⟨Z1965,(R Z5462 u91 91),Z1965,Z1965⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6310 u28 28) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z295,Z4199,(R (R Z7419 u44 44) u80 80),Z295⟩,⟨(R u7 Z1137 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2390 126),Z5632,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,Z6512,Z3355,Z3355⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4427,(R Z7791 u44 44),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5181 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2611,(R Z5839 u117 117),Z2611,Z2611⟩,⟨Z3574,(R Z6698 u44 44),Z3574,Z3574⟩⟩,⟨⟨Z654,Z4745,Z654,Z654⟩,⟨Z1757,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1757,Z1757⟩,⟨(R u56 Z2828 56),(R Z6112 u80 80),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3795,Z6916,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4084 u106 106),(R Z7168 u44 44),(R u65 Z62 65)⟩,⟨Z943,Z4971,Z943,Z943⟩,⟨Z2071,(R (R Z5484 u91 91) u117 117),Z2071,Z2071⟩,⟨Z3119,Z6360,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z325 71),(R Z4264 u90 90),(R Z7508 u44 44),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5104 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z5725,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3425,(R (R Z6556 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4524,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u63 Z1571 63),(R Z5214 u91 91),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2659,Z5956,Z2659,Z2659⟩,⟨Z3617,(R Z6785 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z707 7),(R Z4774 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1851 100),(R Z5366 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 Z2882 56),Z6162,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3840,Z6953,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7256 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,(R (R Z5025 u107 107) u117 117),Z1060,Z1060⟩,⟨(R (R Z2162 u44 44) u46 46),Z5519,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6410 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4307 u90 90),(R Z7627 u44 44),(R u71 Z367 71)⟩,⟨Z1235,(R (R Z5125 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2502 u80 80),(R (R Z5759 u106 106) u107 107),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3471,Z6600,Z3471,Z3471⟩⟩,⟨⟨Z588,(R Z4584 u106 106),Z588,Z588⟩,⟨Z1641,Z5262,Z1641,Z1641⟩,⟨(R u100 Z2706 100),Z6004,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3675,Z6856,Z3675,Z3675⟩⟩,⟨⟨(R Z754 u80 80),(R Z4849 u106 106),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1867 100),(R Z5390 u90 90),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2947 57),Z6198,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3878,(R Z7000 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3998,Z7055,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z4913 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R (R Z5434 u91 91) u107 107),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6272,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z267,(R (R Z4170 u20 20) u84 84),(R Z7348 u40 40),Z267⟩,⟨Z1114,(R (R Z5067 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z2321 u61 61),(R Z5609 u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3324,Z6468,Z3324,Z3324⟩⟩,⟨⟨Z450,(R Z4383 u106 106),(R Z7738 u28 28),Z450⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2563,(R (R Z5803 u107 107) u117 117),Z2563,Z2563⟩,⟨Z3545,Z6664,Z3545,Z3545⟩⟩,⟨⟨Z631,(R Z4660 u117 117),Z631,Z631⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6068,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3759,Z6893,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4051 u20 20) u84 84),(R Z7091 u44 44),(R u65 Z34 65)⟩,⟨Z909,(R Z4952 u91 91),Z909,Z909⟩,⟨Z1973,(R (R Z5467 u91 91) u106 106),Z1973,Z1973⟩,⟨(R u121 Z3046 121),(R Z6324 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4221,(R Z7442 u80 80),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u63 Z2404 63),(R Z5643 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3375,(R Z6520 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z497,(R Z4436 u107 107),Z7830,Z497⟩,⟨(R Z1495 u94 94),(R (R Z5193 u90 90) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2619,(R Z5858 u117 117),Z2619,Z2619⟩,⟨Z3591,Z6709,Z3591,Z3591⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4752 u20 20) u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1787 u36 36),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6124,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3806,Z6923,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4091,(R (R Z7198 u44 44) u80 80),(R u65 Z66 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4983,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u57 Z2086 57),(R Z5492 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6370,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4278 u90 90) u107 107),(R Z7568 u28 28),(R (R u71 Z333 71) u103 103)⟩,⟨(R u56 Z1191 56),(R (R Z5108 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z5730,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3433,(R Z6568 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z551,(R (R Z4554 u106 106) u107 107),Z551,Z551⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5218 u91 91) u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2663,(R Z5972 u80 80),Z2663,Z2663⟩,⟨Z3632,(R Z6808 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z716 7),(R Z4794 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1855 100),(R (R Z5374 u90 90) u106 106),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6172,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3860,Z6968,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4136 u20 20) u84 84),(R (R Z7283 u40 40) u44 44),(R Z163 u36 36)⟩,⟨(R Z1074 u117 117),Z5034,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2212 u44 44),(R Z5546 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3231 63),Z6422,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4325 u91 91),Z7654,(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),(R (R Z5141 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2506 u80 80),(R (R Z5764 u106 106) u117 117),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3491,Z6622,Z3491,Z3491⟩⟩,⟨⟨(R Z595 u80 80),(R Z4595 u107 107),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5270 u106 106),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2725,(R Z6014 u44 44),Z2725,Z2725⟩,⟨Z3710,Z6868,Z3710,Z3710⟩⟩,⟨⟨Z777,(R Z4866 u106 106),Z777,Z777⟩,⟨Z1873,(R Z5395 u90 90),Z1873,Z1873⟩,⟨(R u121 Z2951 121),(R Z6214 u40 40),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3882,Z7010,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R Z7023 u44 44),(R u1 Z5 1)⟩,⟨Z783,Z4876,Z783,Z783⟩,⟨Z1888,(R Z5418 u91 91),Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z6226,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4146 u20 20) u84 84),(R Z7294 u80 80),(R Z188 u84 84)⟩,⟨Z1082,(R Z5047 u117 117),Z1082,Z1082⟩,⟨(R u100 Z2288 100),(R Z5562 u117 117),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3302 126),(R Z6434 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4335 u91 91) u107 107),(R (R Z7692 u28 28) u40 40),(R u1 Z405 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2516 57),(R Z5777 u106 106),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3503,(R Z6636 u40 40),Z3503,Z3503⟩⟩,⟨⟨Z605,(R (R Z4607 u107 107) u117 117),Z605,Z605⟩,⟨(R u1 Z1666 1),(R Z5277 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2738,Z6029,Z2738,Z2738⟩,⟨Z3718,(R Z6879 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4014 u107 107),(R Z7064 u44 44),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R (R Z4919 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),(R (R Z5439 u91 91) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3018,Z6288,Z3018,Z3018⟩⟩,⟨⟨Z287,(R (R Z4182 u20 20) u84 84),(R Z7390 u40 40),Z287⟩,⟨(R Z1124 u94 94),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2344,(R (R Z5621 u107 107) u117 117),Z2344,Z2344⟩,⟨Z3335,Z6486,Z3335,Z3335⟩⟩,⟨⟨Z460,Z4390,(R (R (R Z7759 u28 28) u40 40) u44 44),Z460⟩,⟨Z1447,(R (R Z5170 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2585,(R Z5819 u117 117),Z2585,Z2585⟩,⟨Z3563,(R Z6680 u40 40),Z3563,Z3563⟩⟩,⟨⟨Z646,Z4701,Z646,Z646⟩,⟨(R Z1735 u36 36),Z5301,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2815 126),(R Z6086 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3775,Z6898,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4060 u90 90),(R (R Z7132 u28 28) u40 40),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R Z4959 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5475 u91 91) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6336 u44 44) u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4240 u117 117),(R (R Z7452 u28 28) u80 80),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u63 Z2411 63),(R (R Z5713 u106 106) u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3385,(R Z6534 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z518,Z4447,Z7852,Z518⟩,⟨Z1554,(R Z5202 u90 90),Z1554,Z1554⟩,⟨Z2634,Z5902,Z2634,Z2634⟩,⟨Z3609,(R Z6738 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z696,(R (R Z4760 u20 20) u84 84),Z696,Z696⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5342 u90 90) u106 106),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u63 Z2840 63),Z6136,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3827,(R Z6934 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4121 u20 20) u84 84),(R Z7244 u44 44),(R u65 Z71 65)⟩,⟨Z1038,(R Z5013 u106 106),Z1038,Z1038⟩,⟨(R u121 Z2126 121),Z5510,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),(R Z6386 u44 44),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4284 u90 90),(R Z7591 u28 28),(R u7 Z339 7)⟩,⟨Z1210,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1210,Z1210⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5743 u117 117),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3451,(R Z6584 u40 40),Z3451,Z3451⟩⟩,⟨⟨Z575,(R Z4562 u106 106),Z575,Z575⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨Z2668,Z5986,Z2668,Z2668⟩,⟨Z3647,(R Z6839 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z725 7),(R Z4805 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1860 100),(R (R Z5380 u90 90) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z2935 57),Z6182,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3866,Z6981,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3979 u20 20) u84 84),(R Z7032 u44 44),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R Z4899 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z5423 u91 91),Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6244,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7301 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5059 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2308,(R Z5582 u117 117),Z2308,Z2308⟩,⟨Z3317,Z6444,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R Z4343 u91 91),Z7703,(R u65 Z422 65)⟩,⟨Z1353,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1353,Z1353⟩,⟨(R u121 Z2535 121),(R Z5790 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z6648,Z3519,Z3519⟩⟩,⟨⟨Z618,Z4627,Z618,Z618⟩,⟨(R u1 Z1678 1),(R Z5283 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2744 u61 61),Z6040,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3735,(R Z6886 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4019,(R Z7073 u80 80),(R u65 Z27 65)⟩,⟨Z869,(R Z4933 u117 117),Z869,Z869⟩,⟨Z1957,(R Z5458 u91 91),Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z6300 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z292,(R Z4192 u90 90),(R (R Z7407 u44 44) u80 80),Z292⟩,⟨Z1129,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1129,Z1129⟩,⟨(R u126 Z2382 126),Z5627,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,Z6500,Z3351,Z3351⟩⟩,⟨⟨(R Z487 u90 90),Z4402,(R (R Z7763 u28 28) u44 44),(R Z487 u90 90)⟩,⟨Z1464,(R (R Z5176 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2607,Z5826,Z2607,Z2607⟩,⟨Z3569,(R Z6688 u40 40),Z3569,Z3569⟩⟩,⟨⟨Z651,(R Z4736 u91 91),Z651,Z651⟩,⟨(R u100 Z1750 100),(R (R Z5314 u90 90) u91 91),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2825,Z6102,Z2825,Z2825⟩,⟨Z3782,Z6905,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,(R Z7147 u40 40),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4966,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5481 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3115,Z6352,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z320 71),(R Z4259 u90 90),(R (R Z7483 u44 44) u80 80),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u63 Z2418 63),(R Z5719 u107 107),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3417,(R (R Z6550 u28 28) u40 40),Z3417,Z3417⟩⟩,⟨⟨(R Z541 u107 107),(R Z4516 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u63 Z1560 63),(R Z5209 u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2649,Z5930,Z2649,Z2649⟩,⟨Z3614,(R Z6760 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1848 100),(R Z5350 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R Z6154 u44 44),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3833,(R Z6940 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z7253 u28 28) u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R Z5019 u106 106),Z1049,Z1049⟩,⟨(R (R Z2157 u44 44) u46 46),Z5515,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3204 126),Z6404,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4300 u90 90) u117 117),(R Z7595 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5121 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2491,(R (R Z5754 u106 106) u107 107),Z2491,Z2491⟩,⟨Z3458,Z6594,Z3458,Z3458⟩⟩,⟨⟨Z582,(R (R Z4574 u106 106) u117 117),Z582,Z582⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5245,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2694,Z5996,Z2694,Z2694⟩,⟨Z3666,(R (R Z6844 u28 28) u44 44),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z748 71),(R Z4816 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1864 100),(R (R Z5385 u90 90) u107 107),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2941 57),Z6192,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3875,(R (R Z6996 u28 28) u40 40),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3990 u91 91),(R Z7043 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),(R (R Z4908 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5429 u91 91),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2964 121),Z6260,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4162 u20 20) u84 84),Z7329,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1108,Z1108⟩,⟨(R (R Z2318 u46 46) u61 61),Z5603,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,Z6452,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),Z4371,Z7731,(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),(R Z5796 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R Z6656 u40 40),Z3528,Z3528⟩⟩,⟨⟨Z625,Z4654,Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z5288 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2780 62),Z6056,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3741,Z6890,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4024,(R Z7085 u28 28),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R Z4946 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1966,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1966,Z1966⟩,⟨(R u57 Z3032 57),(R (R Z6312 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z296,Z4203,(R Z7426 u80 80),Z296⟩,⟨(R u7 Z1139 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2394 126),Z5633,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,(R Z6514 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4431 u106 106),(R Z7792 u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2612,Z5841,Z2612,Z2612⟩,⟨Z3575,Z6702,Z3575,Z3575⟩⟩,⟨⟨Z657,Z4746,Z657,Z657⟩,⟨(R Z1763 u106 106),(R (R Z5319 u90 90) u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2829 56),Z6114,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3801,Z6919,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4086 u107 107),Z7171,(R u65 Z63 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4973,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u100 Z2074 100),(R Z5486 u91 91),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3120,(R Z6362 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z327 71),(R Z4272 u90 90),(R Z7512 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2449 u103 103) u107 107),Z5726,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3427,(R Z6558 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z546,Z4527,Z546,Z546⟩,⟨Z1574,(R Z5215 u91 91),Z1574,Z1574⟩,⟨Z2660,Z5960,Z2660,Z2660⟩,⟨Z3618,(R (R Z6789 u44 44) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),Z4779,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1852 100),(R Z5367 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2885 56),Z6164,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3854,(R Z6961 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7268 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,Z5030,Z1070,Z1070⟩,⟨Z2202,Z5534,Z2202,Z2202⟩,⟨(R u63 Z3228 63),(R Z6412 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4315 u91 91),Z7630,(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2503 u80 80),(R Z5761 u106 106),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3472,(R Z6610 u40 40),Z3472,Z3472⟩⟩,⟨⟨Z592,(R Z4590 u107 107),Z592,Z592⟩,⟨Z1650,(R Z5264 u117 117),Z1650,Z1650⟩,⟨(R (R Z2714 u84 84) u120 120),Z6008,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3677,Z6857,Z3677,Z3677⟩⟩,⟨⟨Z770,(R Z4862 u106 106),Z770,Z770⟩,⟨(R u100 Z1868 100),(R Z5391 u90 90),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6200,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3879,Z7002,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,Z7056,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z4914 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1930,(R Z5435 u91 91),Z1930,Z1930⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6276 u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z268,(R (R Z4171 u20 20) u84 84),(R (R Z7357 u28 28) u40 40),Z268⟩,⟨Z1115,(R (R Z5068 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2332,(R (R Z5613 u106 106) u117 117),Z2332,Z2332⟩,⟨Z3325,Z6472,Z3325,Z3325⟩⟩,⟨⟨Z452,(R Z4384 u106 106),(R Z7739 u28 28),Z452⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5165 u20 20) u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2566,(R Z5805 u107 107),Z2566,Z2566⟩,⟨Z3546,Z6666,Z3546,Z3546⟩⟩,⟨⟨Z632,Z4665,Z632,Z632⟩,⟨Z1717,(R Z5294 u117 117),Z1717,Z1717⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6076,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3760,Z6894,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4052 u20 20) u84 84),(R Z7097 u28 28),Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4953 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1974,(R (R Z5468 u91 91) u106 106),Z1974,Z1974⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6328 u80 80),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4224,(R (R Z7445 u28 28) u80 80),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2405,(R Z5648 u117 117),Z2405,Z2405⟩,⟨Z3376,Z6524,Z3376,Z3376⟩⟩,⟨⟨Z503,Z4437,Z7831,Z503⟩,⟨(R Z1496 u94 94),(R Z5197 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2620,(R Z5864 u117 117),Z2620,Z2620⟩,⟨Z3593,Z6710,Z3593,Z3593⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4755 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1788 u36 36),(R (R Z5325 u90 90) u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6126,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3808,Z6926,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4095,(R Z7211 u44 44),(R u65 Z67 65)⟩,⟨(R Z969 u91 91),(R Z4987 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2089 57),(R (R Z5495 u91 91) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6372,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4279 u90 90) u107 107),(R Z7578 u28 28),Z334⟩,⟨(R u56 Z1197 56),(R (R Z5110 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2454,(R Z5734 u117 117),Z2454,Z2454⟩,⟨Z3441,Z6572,Z3441,Z3441⟩⟩,⟨⟨Z557,(R (R Z4555 u106 106) u107 107),Z557,Z557⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5220 u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2664,Z5974,Z2664,Z2664⟩,⟨Z3633,Z6811,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4795 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1856 100),(R (R Z5375 u90 90) u106 106),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6174 u80 80),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3861,Z6973,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4138 u20 20) u84 84),(R Z7285 u40 40),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1075 u117 117),Z5037,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2213 u44 44),(R (R Z5555 u107 107) u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6424,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4327 u91 91),Z7657,(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R (R Z5142 u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2507,(R Z5766 u106 106),Z2507,Z2507⟩,⟨Z3495,Z6624,Z3495,Z3495⟩⟩,⟨⟨Z596,(R Z4596 u107 107),Z596,Z596⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5271 u106 106),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2729,(R Z6016 u44 44),Z2729,Z2729⟩,⟨Z3712,Z6872,Z3712,Z3712⟩⟩,⟨⟨Z779,(R Z4868 u107 107),Z779,Z779⟩,⟨Z1874,(R (R Z5399 u90 90) u117 117),Z1874,Z1874⟩,⟨(R u121 Z2952 121),(R Z6216 u40 40),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3883,Z7014,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3975,Z7024,(R u1 Z6 1)⟩,⟨Z784,Z4877,Z784,Z784⟩,⟨Z1893,(R Z5420 u91 91),Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z6232,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z194,(R (R Z4147 u20 20) u84 84),(R Z7295 u80 80),Z194⟩,⟨Z1088,(R Z5052 u117 117),Z1088,Z1088⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5568 u117 117),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨(R u126 Z3303 126),(R Z6436 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4336 u91 91) u107 107),(R (R Z7693 u28 28) u44 44),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R (R Z5779 u106 106) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,(R Z6638 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z606,(R Z4614 u107 107),Z606,Z606⟩,⟨(R u1 Z1672 1),(R Z5279 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2740 u61 61),Z6030,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3719,Z6883,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4015 u107 107),Z7067,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z4921 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5441 u91 91),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6292,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z288,(R (R Z4183 u20 20) u84 84),(R Z7391 u40 40),Z288⟩,⟨(R Z1126 u94 94),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2345,(R Z5623 u107 107),Z2345,Z2345⟩,⟨Z3337,Z6492,Z3337,Z3337⟩⟩,⟨⟨Z461,Z4392,(R (R Z7760 u28 28) u40 40),Z461⟩,⟨Z1458,(R (R Z5172 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2586,Z5821,Z2586,Z2586⟩,⟨Z3564,(R Z6682 u40 40),Z3564,Z3564⟩⟩,⟨⟨Z647,(R Z4716 u117 117),Z647,Z647⟩,⟨(R Z1736 u36 36),(R Z5303 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2816 126),Z6092,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3776,Z6899,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4063 u91 91),(R (R Z7133 u28 28) u44 44),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4960 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5476 u91 91) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3102,(R Z6340 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R Z7466 u80 80),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u63 Z2413 63),(R Z5715 u106 106),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3386,(R Z6536 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z519,(R Z4453 u117 117),Z519,Z519⟩,⟨Z1555,(R (R Z5204 u90 90) u117 117),Z1555,Z1555⟩,⟨Z2635,Z5906,Z2635,Z2635⟩,⟨Z3610,(R Z6744 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4761 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1845 100),(R (R Z5343 u90 90) u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2842 63),Z6144,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3828,(R (R Z6936 u28 28) u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4122 u20 20) u84 84),(R Z7249 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z5015 u106 106),Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z5511 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),Z6392,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4286 u90 90),(R (R Z7592 u28 28) u40 40),(R u7 Z340 7)⟩,⟨Z1222,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1222,Z1222⟩,⟨Z2482,Z5745,Z2482,Z2482⟩,⟨Z3454,(R Z6588 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z576,(R Z4563 u106 106),Z576,Z576⟩,⟨Z1614,(R Z5238 u107 107),Z1614,Z1614⟩,⟨(R u56 Z2671 56),Z5988,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3649,(R Z6840 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),(R Z4806 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1861 100),(R (R Z5382 u90 90) u107 107),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2936 57),Z6184,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3868,Z6986,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3980 u20 20) u84 84),Z7035,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z4904 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R Z5425 u91 91),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z6248,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R Z7303 u44 44) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5060 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2310,(R Z5598 u106 106),Z2310,Z2310⟩,⟨Z3318,Z6446,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),(R Z4350 u91 91),(R Z7714 u44 44),(R u65 Z424 65)⟩,⟨Z1358,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R Z5791 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,Z6650,Z3521,Z3521⟩⟩,⟨⟨Z620,(R Z4633 u117 117),Z620,Z620⟩,⟨(R u65 Z1689 65),Z5285,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2772,(R Z6044 u80 80),Z2772,Z2772⟩,⟨Z3737,Z6887,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4020,(R Z7076 u80 80),(R u65 Z28 65)⟩,⟨Z881,(R Z4938 u90 90),Z881,Z881⟩,⟨Z1960,(R Z5459 u91 91),Z1960,Z1960⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6304 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z293,(R Z4195 u91 91),(R Z7409 u80 80),Z293⟩,⟨(R u7 Z1132 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2384 126),(R Z5628 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,Z6504,Z3352,Z3352⟩⟩,⟨⟨(R Z488 u106 106),(R Z4407 u117 117),(R (R Z7764 u28 28) u44 44),(R Z488 u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5178 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2608,(R Z5828 u117 117),Z2608,Z2608⟩,⟨Z3570,(R Z6690 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z652,Z4737,Z652,Z652⟩,⟨(R u100 Z1751 100),(R (R Z5316 u90 90) u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u56 Z2826 56),Z6104,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3783,Z6911,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R Z7148 u44 44),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z4968,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z2067 100),(R Z5482 u91 91),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3117,Z6356,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z321 71),(R Z4260 u90 90),(R (R Z7484 u44 44) u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u63 Z2420 63),(R (R Z5721 u107 107) u117 117),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3422,(R (R Z6552 u28 28) u40 40),Z3422,Z3422⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4518 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1564,(R Z5211 u91 91),Z1564,Z1564⟩,⟨Z2657,Z5942,Z2657,Z2657⟩,⟨Z3615,Z6771,Z3615,Z3615⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4766 u20 20) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1849 100),(R (R Z5363 u90 90) u106 106),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z6156 u44 44),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,⟨Z3835,(R (R Z6942 u44 44) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7254 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R Z5022 u107 107),Z1051,Z1051⟩,⟨(R (R Z2159 u44 44) u46 46),Z5516,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3205 126),Z6406,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4305 u90 90),(R Z7596 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5122 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2497,(R (R Z5756 u106 106) u107 107),Z2497,Z2497⟩,⟨Z3469,Z6596,Z3469,Z3469⟩⟩,⟨⟨Z586,(R (R Z4575 u106 106) u117 117),Z586,Z586⟩,⟨Z1637,(R Z5258 u106 106),Z1637,Z1637⟩,⟨(R u100 Z2695 100),Z5998,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3670,(R Z6846 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z749 71),Z4821,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1865 100),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2945 57),(R Z6194 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3876,(R (R Z6997 u28 28) u44 44),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3995,(R Z7049 u44 44),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1922 u117 117),(R Z5432 u91 91),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2965,Z6264,Z2965,Z2965⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4166 u20 20) u84 84),(R Z7338 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R (R Z5065 u20 20) u84 84),Z1109,Z1109⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5604 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3322,(R Z6456 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z436,Z4372,(R Z7734 u28 28),Z436⟩,⟨(R Z1365 u28 28),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2556 u117 117),(R (R Z5798 u107 107) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3531,(R Z6658 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z628,(R Z4658 u117 117),Z628,Z628⟩,⟨(R u65 Z1704 65),Z5290,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2781 62),Z6060,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,(R Z6891 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4030,Z7089,(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z4947 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1971,(R (R Z5465 u91 91) u106 106),Z1971,Z1971⟩,⟨(R u57 Z3033 57),(R Z6316 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z297,(R Z4216 u106 106),(R Z7432 u80 80),Z297⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2401,(R Z5634 u117 117),Z2401,Z2401⟩,⟨Z3372,(R Z6516 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4432 u106 106),(R Z7813 u44 44),(R (R Z492 u90 90) u106 106)⟩,⟨Z1487,(R (R Z5185 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2613,(R Z5843 u117 117),Z2613,Z2613⟩,⟨Z3579,Z6704,Z3579,Z3579⟩⟩,⟨⟨Z663,Z4749,Z663,Z663⟩,⟨Z1765,(R (R Z5321 u90 90) u91 91),Z1765,Z1765⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6116,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3803,Z6920,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4087 u107 107),(R Z7173 u80 80),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4975 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5489 u91 91),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3121,(R Z6364 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4275 u90 90) u106 106),Z7520,(R u71 Z328 71)⟩,⟨Z1177,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1177,Z1177⟩,⟨(R (R Z2451 u103 103) u127 127),Z5727,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3428,(R Z6560 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z547,(R Z4537 u117 117),Z547,Z547⟩,⟨Z1581,(R Z5216 u91 91),Z1581,Z1581⟩,⟨Z2661,Z5964,Z2661,Z2661⟩,⟨Z3619,(R Z6791 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),(R Z4785 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1853 100),(R (R Z5369 u90 90) u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2891 56),Z6166,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3858,Z6962,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7274 u44 44),Z141⟩,⟨(R Z1072 u117 117),Z5031,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2207,(R Z5538 u117 117),Z2207,Z2207⟩,⟨(R u63 Z3229 63),Z6416,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4316 u91 91),Z7631,(R Z386 u80 80)⟩,⟨(R u57 Z1242 57),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2504 u80 80),(R Z5762 u106 106),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3488,(R Z6614 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R Z593 u80 80),(R Z4591 u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5266,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2722,(R Z6010 u40 40),Z2722,Z2722⟩,⟨Z3707,Z6861,Z3707,Z3707⟩⟩,⟨⟨Z771,(R Z4863 u106 106),Z771,Z771⟩,⟨(R u100 Z1869 100),(R Z5392 u90 90),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2949 121),Z6208,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3880,Z7003,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4007,(R Z7058 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z4915 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z5436 u91 91),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6280 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z269,(R (R Z4172 u20 20) u84 84),Z7363,Z269⟩,⟨Z1118,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨Z2336,(R Z5615 u106 106),Z2336,Z2336⟩,⟨Z3326,(R Z6476 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z453,(R Z4386 u107 107),(R Z7740 u28 28),Z453⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5166 u20 20) u84 84),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2576,(R (R Z5807 u107 107) u117 117),Z2576,Z2576⟩,⟨Z3547,Z6672,Z3547,Z3547⟩⟩,⟨⟨Z635,Z4666,Z635,Z635⟩,⟨Z1720,Z5296,Z1720,Z1720⟩,⟨(R u62 Z2789 62),Z6080,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3762,Z6895,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4055,(R Z7103 u44 44),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4956 u91 91) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1975,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1975,Z1975⟩,⟨Z3071,(R (R Z6330 u40 40) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),Z4227,(R (R (R Z7448 u28 28) u40 40) u80 80),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2406,(R (R Z5708 u106 106) u107 107),Z2406,Z2406⟩,⟨Z3378,Z6526,Z3378,Z3378⟩⟩,⟨⟨Z509,Z4439,(R (R Z7844 u40 40) u44 44),Z509⟩,⟨(R Z1497 u94 94),(R (R Z5198 u90 90) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2623,Z5874,Z2623,Z2623⟩,⟨Z3594,Z6712,Z3594,Z3594⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4757 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1789 u36 36),(R Z5327 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2836 63),Z6128,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3809,(R Z6928 u44 44),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R Z7217 u28 28),(R u65 Z68 65)⟩,⟨Z1023,Z5004,Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z5497 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6376,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4280 u90 90) u107 107),(R Z7588 u28 28),(R u7 Z335 7)⟩,⟨(R u56 Z1198 56),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z5736,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3443,Z6576,Z3443,Z3443⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4556 u106 106) u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1603 u127 127),Z5222,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2665,Z5976,Z2665,Z2665⟩,⟨Z3642,(R Z6814 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R Z4797 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1857 100),(R (R Z5376 u90 90) u106 106),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6176 u80 80),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3862,Z6975,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4139 u20 20) u84 84),(R Z7287 u44 44),(R (R Z165 u20 20) u36 36)⟩,⟨Z1076,(R Z5038 u117 117),Z1076,Z1076⟩,⟨(R u100 Z2285 100),Z5559,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6428,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4331 u91 91) u106 106),Z7659,(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2509 57),(R (R Z5770 u106 106) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z6628,Z3498,Z3498⟩⟩,⟨⟨(R Z597 u80 80),(R Z4602 u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5272 u106 106),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2731,Z6020,Z2731,Z2731⟩,⟨Z3713,(R (R Z6874 u40 40) u44 44),Z3713,Z3713⟩⟩,⟨⟨Z780,(R Z4869 u107 107),Z780,Z780⟩,⟨Z1876,(R Z5401 u90 90),Z1876,Z1876⟩,⟨(R u121 Z2953 121),(R Z6218 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3884,Z7016,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3976,Z7025,(R u1 Z7 1)⟩,⟨Z811,(R Z4879 u117 117),Z811,Z811⟩,⟨Z1894,(R (R Z5421 u91 91) u106 106),Z1894,Z1894⟩,⟨(R u121 Z2958 121),(R Z6236 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4148 u20 20) u84 84),(R (R Z7297 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2295,(R Z5573 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3306 126),Z6440,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4339 u91 91),Z7699,(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2521 57),(R (R Z5784 u106 106) u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,Z6644,Z3506,Z3506⟩⟩,⟨⟨Z609,Z4622,Z609,Z609⟩,⟨(R u1 Z1675 1),(R Z5280 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2741 u61 61),Z6032,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3722,Z6884,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4016 u107 107),(R Z7070 u80 80),(R u65 Z25 65)⟩,⟨Z859,(R Z4927 u106 106),Z859,Z859⟩,⟨Z1951,(R (R Z5454 u91 91) u106 106),Z1951,Z1951⟩,⟨(R u57 Z3020 57),(R Z6294 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z290,(R (R Z4184 u20 20) u84 84),Z7396,Z290⟩,⟨(R Z1127 u94 94),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2346,Z5625,Z2346,Z2346⟩,⟨Z3339,(R Z6493 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z467,Z4394,(R (R Z7761 u28 28) u40 40),Z467⟩,⟨Z1459,(R (R Z5173 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2590,Z5823,Z2590,Z2590⟩,⟨Z3566,(R Z6684 u40 40),Z3566,Z3566⟩⟩,⟨⟨Z649,(R (R Z4733 u20 20) u84 84),Z649,Z649⟩,⟨(R u100 Z1741 100),(R Z5308 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u126 Z2818 126),Z6094,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3778,Z6900,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4067,(R Z7135 u28 28),(R u1 Z41 1)⟩,⟨Z917,(R Z4961 u91 91),Z917,Z917⟩,⟨(R u7 Z1995 7),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3105,(R Z6342 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4255 u90 90) u91 91),(R (R (R Z7479 u40 40) u44 44) u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u63 Z2415 63),(R Z5717 u107 107),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3388,(R Z6544 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z520,(R Z4455 u117 117),Z520,Z520⟩,⟨(R u63 Z1557 63),(R Z5206 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2645,Z5910,Z2645,Z2645⟩,⟨Z3611,(R Z6754 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4762 u20 20) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1846 100),(R Z5344 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2843 63),Z6148,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3829,(R Z6937 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4123 u20 20) u84 84),(R Z7250 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z5016 u106 106),Z1046,Z1046⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5512 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3201 126),Z6394,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4288 u90 90),(R (R Z7593 u28 28) u44 44),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R (R Z5119 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2485,(R Z5748 u117 117),Z2485,Z2485⟩,⟨Z3455,Z6592,Z3455,Z3455⟩⟩,⟨⟨Z580,(R Z4564 u106 106),Z580,Z580⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5239,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2677 56),(R Z5990 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3651,(R Z6841 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z745 71),(R Z4808 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1862 100),(R (R Z5383 u90 90) u107 107),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2939 57),Z6188,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3873,(R Z6987 u40 40),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3986 u90 90),Z7037,(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1919 u103 103),(R Z5426 u91 91),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2962 121),Z6252,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7322 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R Z5062 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2313,Z5601,Z2313,Z2313⟩,⟨Z3319,Z6448,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4355 u91 91) u117 117),(R (R Z7723 u40 40) u44 44),(R u65 Z427 65)⟩,⟨Z1360,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1360,Z1360⟩,⟨(R u121 Z2542 121),(R (R Z5792 u107 107) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,Z6652,Z3524,Z3524⟩⟩,⟨⟨Z621,(R Z4635 u117 117),Z621,Z621⟩,⟨(R u65 Z1692 65),Z5286,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6048,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3738,Z6888,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4022,(R (R Z7078 u44 44) u80 80),(R u65 Z29 65)⟩,⟨Z882,(R Z4939 u90 90),Z882,Z882⟩,⟨Z1963,(R (R Z5460 u91 91) u117 117),Z1963,Z1963⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6308 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z294,(R Z4196 u91 91),(R (R Z7413 u28 28) u80 80),Z294⟩,⟨(R u7 Z1135 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2388 126),Z5630,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3353,Z6508,Z3353,Z3353⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4408 u117 117),(R (R Z7765 u28 28) u44 44),(R (R Z489 u90 90) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2610,(R Z5833 u117 117),Z2610,Z2610⟩,⟨Z3572,(R Z6694 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z653,Z4738,Z653,Z653⟩,⟨(R u100 Z1754 100),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6108,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3787,(R Z6913 u44 44),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4083 u106 106),(R (R Z7163 u40 40) u44 44),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),(R Z4969 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z2069 100),(R Z5483 u91 91),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3118,Z6358,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z324 71),(R Z4263 u90 90),(R Z7491 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5102 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2431,(R Z5723 u107 107),Z2431,Z2431⟩,⟨Z3424,(R (R Z6554 u28 28) u44 44),Z3424,Z3424⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4523,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u63 Z1566 63),(R (R Z5213 u91 91) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2658,Z5950,Z2658,Z2658⟩,⟨Z3616,(R (R Z6783 u28 28) u80 80),Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z4768 u90 90),Z705,Z705⟩,⟨(R u100 Z1850 100),(R Z5365 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6160,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z3837,(R Z6944 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7255 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R Z5024 u107 107),Z1054,Z1054⟩,⟨(R Z2161 u46 46),(R Z5517 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3207 126),Z6408,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4306 u90 90),Z7615,(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2501,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2501,Z2501⟩,⟨Z3470,Z6598,Z3470,Z3470⟩⟩,⟨⟨Z587,(R Z4582 u106 106),Z587,Z587⟩,⟨Z1639,Z5261,Z1639,Z1639⟩,⟨(R u100 Z2700 100),Z6000,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3671,(R Z6847 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z751 71),(R Z4828 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1866 100),(R (R Z5388 u90 90) u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2946 57),(R Z6196 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3877,(R Z6999 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3996,(R Z7053 u80 80),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5433 u91 91) u106 106),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6268,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4168 u20 20) u84 84),Z7342,Z247⟩,⟨Z1112,(R (R Z5066 u20 20) u84 84),Z1112,Z1112⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5608 u106 106) u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,Z6460,Z3323,Z3323⟩⟩,⟨⟨Z440,Z4379,(R (R Z7737 u28 28) u44 44),Z440⟩,⟨Z1439,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1439,Z1439⟩,⟨Z2560,(R Z5800 u107 107),Z2560,Z2560⟩,⟨Z3534,(R Z6660 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z629,(R Z4659 u117 117),Z629,Z629⟩,⟨Z1706,Z5292,Z1706,Z1706⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6064 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3758,Z6892,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R Z7090 u40 40),(R u65 Z33 65)⟩,⟨Z897,(R Z4950 u90 90),Z897,Z897⟩,⟨Z1972,(R (R Z5466 u91 91) u106 106),Z1972,Z1972⟩,⟨(R u57 Z3034 57),(R Z6320 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z298,(R Z4219 u107 107),(R Z7436 u80 80),Z298⟩,⟨(R u7 Z1143 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2402,(R Z5639 u117 117),Z2402,Z2402⟩,⟨Z3373,(R Z6518 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z493,(R Z4435 u107 107),Z7816,Z493⟩,⟨Z1490,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1490,Z1490⟩,⟨Z2617,(R Z5848 u117 117),Z2617,Z2617⟩,⟨Z3589,Z6708,Z3589,Z3589⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4751 u20 20) u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1779,(R (R Z5322 u90 90) u91 91),Z1779,Z1779⟩,⟨(R u56 Z2831 56),Z6120,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3805,(R Z6922 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4088 u107 107),(R (R Z7192 u28 28) u80 80),(R u65 Z65 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4981 u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2083,(R (R Z5490 u91 91) u117 117),Z2083,Z2083⟩,⟨Z3123,Z6368,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4276 u90 90) u106 106),Z7544,(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5107 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z5728 u117 117),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3430,(R Z6562 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z548,(R Z4539 u117 117),Z548,Z548⟩,⟨Z1582,(R Z5217 u91 91),Z1582,Z1582⟩,⟨Z2662,Z5968,Z2662,Z2662⟩,⟨Z3620,(R Z6802 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R Z4793 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1854 100),(R Z5371 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6168,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3859,Z6965,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4135 u20 20) u84 84),(R Z7279 u44 44),(R Z162 u20 20)⟩,⟨(R Z1073 u117 117),(R Z5032 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2210 u44 44),(R Z5545 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3230 63),Z6420,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z387,(R Z4319 u91 91),Z7637,Z387⟩,⟨(R u57 Z1248 57),(R (R Z5140 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2505 u80 80),(R Z5763 u106 106),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3489,Z6620,Z3489,Z3489⟩⟩,⟨⟨(R Z594 u80 80),(R Z4592 u107 107),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1654 u94 94),(R Z5269 u106 106),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2723,(R Z6012 u40 40),Z2723,Z2723⟩,⟨Z3708,Z6867,Z3708,Z3708⟩⟩,⟨⟨Z774,(R (R Z4864 u106 106) u117 117),Z774,Z774⟩,⟨Z1871,(R (R Z5393 u90 90) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z6212,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3881,Z7008,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u106 106),Z7059,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z4916 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5437 u91 91),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6284,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z270,(R (R (R Z4175 u20 20) u84 84) u117 117),Z7369,Z270⟩,⟨Z1121,(R (R Z5071 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2339,(R Z5617 u107 107),Z2339,Z2339⟩,⟨Z3331,(R Z6478 u44 44),Z3331,Z3331⟩⟩,⟨⟨Z456,(R Z4387 u107 107),(R Z7753 u28 28),Z456⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5167 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2581,(R (R Z5812 u107 107) u117 117),Z2581,Z2581⟩,⟨Z3548,(R (R Z6674 u40 40) u44 44),Z3548,Z3548⟩⟩,⟨⟨Z641,Z4667,Z641,Z641⟩,⟨Z1729,Z5298,Z1729,Z1729⟩,⟨(R u62 Z2790 62),(R Z6082 u40 40),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3763,(R Z6896 u40 40),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4056,(R Z7113 u40 40),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R (R Z4957 u91 91) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1976,(R (R Z5471 u91 91) u106 106),Z1976,Z1976⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6332 u40 40) u80 80),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4231,(R (R (R Z7449 u28 28) u44 44) u80 80),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u63 Z2407 63),(R Z5710 u106 106),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3382,Z6528,Z3382,Z3382⟩⟩,⟨⟨Z514,Z4442,(R (R Z7845 u40 40) u44 44),Z514⟩,⟨(R Z1498 u94 94),(R (R Z5199 u90 90) u107 107),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2629,Z5886,Z2629,Z2629⟩,⟨Z3595,Z6713,Z3595,Z3595⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4758 u20 20) u84 84) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1790 u36 36),(R (R Z5330 u90 90) u106 106),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2837,(R Z6130 u28 28),Z2837,Z2837⟩,⟨Z3823,Z6929,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4105 u117 117),(R Z7223 u44 44),(R u65 Z69 65)⟩,⟨Z1027,Z5007,Z1027,Z1027⟩,⟨(R u57 Z2100 57),(R (R Z5499 u91 91) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3195 126),Z6380,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4282 u90 90),(R Z7589 u28 28),(R u7 Z336 7)⟩,⟨(R u56 Z1202 56),(R (R Z5113 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5739 u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3445,Z6580,Z3445,Z3445⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4559 u106 106),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5227,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2666,Z5980,Z2666,Z2666⟩,⟨Z3644,Z6816,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),(R Z4800 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1858 100),(R (R Z5377 u90 90) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6178,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3863,Z6976,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4140 u20 20) u84 84),(R Z7288 u44 44),(R (R Z166 u20 20) u36 36)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨(R u100 Z2286 100),Z5560,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6430 u40 40),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4332 u91 91) u106 106),Z7686,(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5146 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2512 57),(R Z5772 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z6632,Z3500,Z3500⟩⟩,⟨⟨(R Z598 u80 80),(R Z4603 u107 107),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1659,(R (R Z5273 u106 106) u117 117),Z1659,Z1659⟩,⟨Z2732,Z6022,Z2732,Z2732⟩,⟨Z3715,(R Z6876 u40 40),Z3715,Z3715⟩⟩,⟨⟨Z781,(R Z4871 u107 107),Z781,Z781⟩,⟨Z1879,(R (R Z5404 u90 90) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R Z6220 u44 44),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3885,Z7019,Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36165 ok36165)
