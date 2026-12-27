import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s30340 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 102258474123288) (lf 29140078338053) (lf 29140078338053)) (node (lf 981896882577490058) (lf 105558888218688) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835916005) (lf 108864402407486) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 253963) (lf 94567060111404) (lf 253963) (lf 253963)) (node (lf 8707709976289488486540) (lf 1117018059967332376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912791199888) (lf 1117019159478976584) (lf 114912791199888) (lf 114912791199888)) (node (lf 2039929) (lf 6125012668180596998164) (lf 2039929) (lf 2039929))) (node (node (lf 5838725143) (lf 1035930175722176523) (lf 5838725143) (lf 5838725143)) (node (lf 1414164371814629418) (lf 9150422824656682041388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350219) (lf 10067288086) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277089) (lf 828750302701420570) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 125353386082390) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 126450682888244) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 111060741341206) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 936859785516154954) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 94567328481304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 981886979388424216) (lf 126455045701766) (lf 126455045701766)) (node (lf 121509793849541) (lf 105560230494272) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911055) (lf 118760812511306) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 94565113888779) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 837755297430192156) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623812) (lf 9150611993433217990732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1941693) (lf 7969732111551181389844) (lf 1941693) (lf 1941693))) (node (node (lf 32437539397651) (lf 9060384840) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107357) (lf 1035922479140896812) (lf 12685107357) (lf 12685107357)) (node (lf 1008927827197264028) (lf 101166881873968) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3424565) (lf 7674611231267590848538) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 1117012563684425818) (lf 14966579351) (lf 14966579351)) (node (lf 46734412128261) (lf 119852807929908) (lf 46734412128261) (lf 46734412128261)) (node (lf 125909316706469) (lf 108862389141536) (lf 125909316706469) (lf 125909316706469)) (lf 3375457))) (node (node (node (lf 1368199) (lf 119852807421963) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 123151745351704) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 981896874993221704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 9060401204) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 85767679016988) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106603593) (lf 1117015860944044116) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 7453367392674450538516) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 112159246434380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 1026915279752052780) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 108861046964236) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 126453166194790) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 125351439925300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 12349390886) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383))) (node (node (node (lf 81000833945388945089052676) (lf 837755296490422283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 126450682986520) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 126450683002952) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 7453250294686092181516) (lf 991349) (lf 991349))) (node (node (lf 46732801122323) (lf 136347495333895) (lf 46732801122323) (lf 46732801122323)) (node (lf 3422871575) (lf 9150620974244193681436) (lf 3422871575) (lf 3422871575)) (node (lf 53332287234073) (lf 8412724223781565628506) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211543) (lf 7969741119849947774998) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 119856096297044) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 1116994970222805044) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961617) (lf 111060607123476) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260747) (lf 7674638261661448142890) (lf 3260747) (lf 3260747))) (node (node (lf 11476967587) (lf 1026906483658555416) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485877828) (lf 1116994970222919738) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274597) (lf 104465416306736) (lf 7047274597) (lf 7047274597)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 5637570584) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1035933474257174592) (lf 44535388921869) (lf 44535388921869)) (node (lf 16644907236) (lf 108864805060676) (lf 16644907236) (lf 16644907236))) (node (node (lf 1187975) (lf 864785690750451723) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 774704903452196892) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1026932871938080844) (lf 1728595) (lf 1728595)) (node (lf 1693419988130267224) (lf 7674539170375017906196) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10134634630) (lf 1116994971498381370) (lf 10134634630) (lf 10134634630)) (node (lf 105016045559979) (lf 8043645201829859950636) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 16443277380) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522857) (lf 6493992588950267789338) (lf 3522857) (lf 3522857))) (node (node (lf 2080595991) (lf 9329000534) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 112155958018100) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 127553416003606) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 7969885260326791331908) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 102263909990424) (lf 2483200005) (lf 2483200005)) (node (lf 7046750245) (lf 102261695397912) (lf 7046750245) (lf 7046750245)) (node (lf 121510062301381) (lf 1116998268757917760) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449747505) (lf 127557308317776) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 8043645193033766928412) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486509076) (lf 123151745466452) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577716415) (lf 6494019607249497178132) (lf 16577716415) (lf 16577716415))) (node (node (lf 85231410240267290920763402) (lf 123154362794056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044787617948) (lf 8265060173910305767468) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034719) (lf 936859781019861066) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359031) (lf 8560081971703559094304) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777241) (lf 1035951066443415563) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 7114244148) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 91270471270436) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490145))) (node (node (node (lf 221195) (lf 123154631229464) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 136347495497752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 112157300195400) (lf 7449747535) (lf 7449747535)) (node (lf 13651122103079349665842) (lf 6125012663782550487052) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10134659219) (lf 119852807651339) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1035913683047972892) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 136347495776340) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 7969930269934786052116) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 1008918476045942860) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 981879283881033772) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018337) (lf 127552744914956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473729) (lf 7969885242734605287460) (lf 3473729) (lf 3473729))) (node (node (lf 1008911880453079196) (lf 136348502524010) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457663250566) (lf 136347495776308) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805726957799) (lf 114360350015526) (lf 135805726957799) (lf 135805726957799)) (lf 3441003))) (node (node (node (lf 95118293082253) (lf 85770967351324) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 123151745466392) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1026940568519524424) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 7453376395475658784780) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 102259413696523) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396180759832051750) (lf 918828887084269612) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1835225) (lf 1026940568922259546) (lf 1835225) (lf 1835225)) (node (lf 3490073) (lf 882806692101259286) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638229) (lf 126452897726548) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194036617376) (lf 105558888153140) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714764496) (lf 127553281785876) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440973) (lf 909828291610361904) (lf 3440973) (lf 3440973))) (node (node (lf 12013854883) (lf 94561490010136) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1008908577555529786) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 118759067680816) (lf 8121032807) (lf 8121032807)) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 9059893259) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 125351036878872) (lf 125355399856260) (lf 125355399856260)) (node (lf 12248998395249496195084) (lf 8486421113790339317824) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1630363545428901930) (lf 122058944790596) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302667) (lf 94567060389932) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 85767544537116) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 1117004865827684428) (lf 5704933395) (lf 5704933395)) (node (lf 1121531563521933528) (lf 7969714097152671875092) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 48929945346069) (lf 105562176667712) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911211163) (lf 864785693569187884) (lf 105015911211163) (lf 105015911211163)) (node (lf 990912328639266970) (lf 15570215016) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375405) (lf 7674593216869081333786) (lf 3375405) (lf 3375405))) (node (node (lf 10805829787) (lf 1008926172627337306) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128323) (lf 1117004865827602484) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604255219359170596) (lf 107762474844186) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3473755) (lf 8781695132953935151192) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 112159246352408) (lf 13221601413) (lf 13221601413)) (node (lf 162734700544036) (lf 105558888153112) (lf 162734700544036) (lf 162734700544036)) (node (lf 130306155323533) (lf 981890278997311552) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317522141232) (lf 127558247841886) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 5436219409) (lf 4832264199) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605713) (lf 85767678918684) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470487) (lf 136347495612500) (lf 52232641470487) (lf 52232641470487)) (node (lf 16510599358) (lf 7453277320681902964756) (lf 16510599358) (lf 16510599358))) (node (node (lf 120407194837147) (lf 125353654517832) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592303) (lf 94563772039212) (lf 4362592303) (lf 4362592303)) (node (lf 12913153249393488019486) (lf 87970325725196) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506487) (lf 7969741127546529169444) (lf 3506487) (lf 3506487))) (node (node (lf 53330676293649) (lf 1117015860944044043) (lf 53330676293649) (lf 53330676293649)) (node (lf 125357547602052) (lf 1035947767908483124) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074085041038983332) (lf 104464611000356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391845))) (node (node (node (lf 1269899) (lf 136348502523928) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1008918473160097816) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 123151745450056) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7453178237092054122508) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 125353654517812) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 1026906483659030556) (lf 417827) (lf 417827)) (node (lf 66526426882073) (lf 1117012562409111638) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 6272586621870053474326) (lf 3326221) (lf 3326221))) (node (node (lf 10477894764999764770828) (lf 112159515033676) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691421881) (lf 9150593961442522431532) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457315872) (lf 90169885884436) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195205) (lf 891813892429758502) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 85765396856856) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 9150449853951027707962) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 96768432144426) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))) (node (node (node (lf 112710479093893) (lf 85767678558219) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 136347495612440) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 1026943867054456904) (lf 6510223437) (lf 6510223437)) (node (lf 8121147479) (lf 6051207677487115059220) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 102260219002891) (lf 85771907383428) (lf 85771907383428)) (node (lf 1573049) (lf 1008900880973856812) (lf 1573049) (lf 1573049)) (node (lf 16644833497) (lf 9150612004428334268512) (lf 16644833497) (lf 16644833497)) (node (lf 3375389) (lf 1044936278686892054) (lf 3375389) (lf 3375389))) (node (node (lf 103914386137229) (lf 136347495596039) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 105560230330420) (lf 5033746499) (lf 5033746499)) (node (lf 1013430876934635680) (lf 90170020102166) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211601) (lf 1044936280431722544) (lf 3211601) (lf 3211601))) (node (node (lf 8338730055520019054755) (lf 918828887084204056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 8486511182484352008250) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032805) (lf 13154844740) (lf 8121032805) (lf 8121032805)) (lf 3408249)))) (node (node (node (node (lf 1597579) (lf 85770966892568) (lf 1597579) (lf 1597579)) (node (lf 385063) (lf 102259413696536) (lf 385063) (lf 385063)) (node (lf 114912724082885) (lf 981890277923520576) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 118760544075846) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 981879286095626284) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 1026906483658752028) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 8412724216084984234060) (lf 14698569923) (lf 14698569923)) (node (lf 3113076) (lf 828752501322055700) (lf 3113076) (lf 3113076))) (node (node (lf 10330573015638421454868) (lf 1116998269764829248) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 846779546229620890) (lf 94563771940908) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853149) (lf 765696606900404250) (lf 14832853149) (lf 14832853149)) (node (lf 3506477) (lf 6494019610548032061466) (lf 3506477) (lf 3506477))) (node (node (lf 10671579287) (lf 119853881704459) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 125351037141044) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132963) (lf 91270202834976) (lf 130307766132963) (lf 130307766132963)) (lf 3244383))) (node (node (node (lf 1105927) (lf 5637341195) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 112155286896664) (lf 58827831894059) (lf 58827831894059)) (node (lf 8117504253868195217548) (lf 9150620994035402981440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 828743704692031500) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 112159514787892) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 85769021095964) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 1117012562409111636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 936849887495585812) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776339) (lf 136347495497735) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575611) (lf 94565114216492) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195679) (lf 96766418878476) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440955) (lf 7231916400593078714404) (lf 3440955) (lf 3440955))) (node (node (lf 123705863954589) (lf 1117018059967332359) (lf 123705863954589) (lf 123705863954589)) (node (lf 56629748359235) (lf 1035951066443415604) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273252903) (lf 118758262374436) (lf 57731273252903) (lf 57731273252903)) (lf 3539301))) (node (node (node (lf 42333143965709) (lf 774704907143184412) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 5772050456) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 136347495596104) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 828752500785184780) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 7113965575) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703204) (lf 8412697168098940895260) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426865737) (lf 1117015860944044118) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 8560027923010472411158) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305586188) (lf 9060401236) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691323553) (lf 102259413696564) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 12349243412) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342663) (lf 7969885243834116915238) (lf 3342663) (lf 3342663))) (node (node (lf 3422871587) (lf 918820090991050776) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 981886979388538938) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076843046387410583718) (lf 108863060230186) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457393))) (node (node (node (lf 7527046280383705464964) (lf 1035913683047514123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 119853881704472) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 1035953265466703944) (lf 123709085573325) (lf 123709085573325)) (node (lf 974935) (lf 7453160227091591118868) (lf 974935) (lf 974935))) (node (node (lf 85771907383428) (lf 981886982677020730) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 1116987273641361452) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224275482) (lf 1117018059967381604) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 7969885235038023893014) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939724) (lf 119856096297046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13356277955) (lf 5771952180) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 12349259798) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 909834889216999492) (lf 3424597) (lf 3424597))) (node (node (lf 3557138469) (lf 1026915279751708696) (lf 3557138469) (lf 3557138469)) (node (lf 120410416439491) (lf 9150620990736868098106) (lf 120410416439491) (lf 120410416439491)) (node (lf 7047258185) (lf 14497022040) (lf 7047258185) (lf 7047258185)) (lf 3506553))))) (node (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 105557411659800) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 981890277923422272) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093924) (lf 111063425695806) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647179) (lf 94561490010123) (lf 647179) (lf 647179)) (node (lf 8707709974640019669132) (lf 1117019159478976536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 136347495776328) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13872496543863466164312) (lf 6272586620770541846548) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517438318590189256710) (lf 1035930178205564986) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414164371814629402) (lf 864785691287486508) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 16442900502) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326241) (lf 7010483408616565243930) (lf 3326241) (lf 3326241))) (node (node (lf 2214846487) (lf 125351037157387) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 7114129460) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 114359276273686) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 1044946176573243466) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 9060122648) (lf 1409392645) (lf 1409392645)) (node (lf 126455515504774) (lf 1008908577555300376) (lf 126455515504774) (lf 126455515504774)) (node (lf 130305886871749) (lf 1116998268757901376) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 127556905664586) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 1116987273641295879) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 9150422815860589019164) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623764) (lf 9150621000632472748108) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1810621) (lf 8560027921910960783380) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 5637734411) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 94565114118188) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 909823889604427824) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 8191120065332397817882) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 1026943869403299936) (lf 14966841503) (lf 14966841503)) (node (lf 55530505150469) (lf 123151745466420) (lf 55530505150469) (lf 55530505150469)) (node (lf 130307766132933) (lf 114359947362336) (lf 130307766132933) (lf 130307766132933)) (lf 3408225))) (node (node (node (lf 1630343) (lf 119856096296984) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 125351037042712) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1008918473160097864) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 5682272791614206427148) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 5771788299) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 981870486714220572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 1035953265466703956) (lf 66526426882133) (lf 66526426882133)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539944263818) (lf 112155958018059) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 1116987273641639980) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708908190) (lf 111060070252556) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375425) (lf 882806693040783396) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454609) (lf 1117019159478976519) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 1117018059967332404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214755541699262988326) (lf 104464745218086) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539303))) (node (node (node (lf 81000834017446539126980612) (lf 837755301926486044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 7114227736) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 7114244168) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 882806691430170636) (lf 958565) (lf 958565))) (node (node (lf 29139004497941) (lf 136348502523956) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228177943) (lf 1116978477548781596) (lf 4228177943) (lf 4228177943)) (node (lf 66526963769369) (lf 8486511200076538052698) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 6494019608349008805910) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 123154631229524) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118384) (lf 105557948629044) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709890961569) (lf 114359142055956) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342667) (lf 909828291207708714) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 1035913683047514136) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098123534404) (lf 9150503897146556252218) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500755045) (lf 107763951239216) (lf 66527500755045) (lf 66527500755045)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 5771788312) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 105560230395968) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 111063828348996) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 918828887084204043) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8412490002516081475612) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1117004865827668044) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456441) (lf 6272613642368306118676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10604437638) (lf 105562176553024) (lf 10604437638) (lf 10604437638)) (node (lf 105016045559963) (lf 8265006130714777223212) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253867210) (lf 13288513606) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 6272640667264605274138) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 136348502523990) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 981896874993221684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264581) (lf 87971265249306) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359067) (lf 7969930296323065118788) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 105562176487448) (lf 4630683653) (lf 4630683653)) (node (lf 7046832167) (lf 1116994970222805016) (lf 7046832167) (lf 7046832167)) (node (lf 130306155323589) (lf 8265123235300205346880) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522337872) (lf 122060286967896) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 5435957261) (lf 102258474123275) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 9150449837458353291292) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 125351037157460) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040845503) (lf 828755799856988180) (lf 16040845503) (lf 16040845503))) (node (node (lf 85232590831888008332066826) (lf 123151745351691) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 8486421102795223040044) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 81373255860236) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408183) (lf 7969876233336327274528) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293661) (lf 123152416636939) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 136347495612468) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 93469494558756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3514795))) (node (node (node (lf 352267) (lf 126452897726488) (lf 352267) (lf 352267)) (node (lf 837765199746654346) (lf 112155823800344) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5302214727) (lf 1117004865827602504) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 6272586616372495335436) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 119856096297012) (lf 10403094675) (lf 10403094675)) (node (lf 434227) (lf 85769021194268) (lf 434227) (lf 434227)) (node (lf 53332287348761) (lf 1008926169741606998) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 8191291198819703324692) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 1026932871938015243) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 9150566939844758159404) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 82473304375316) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506497) (lf 6494019617145101828134) (lf 3506497) (lf 3506497))) (node (node (lf 8265006124671624773776) (lf 136347495776267) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035941177349128326) (lf 864793388674187322) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 118758396592166) (lf 131407277777095) (lf 131407277777095)) (lf 3457387))) (node (node (node (lf 112710479126669) (lf 85767544340491) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 125351037157400) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 1035947767908483144) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 8781559983183671934988) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122309) (lf 102263910105146) (lf 46732801122309) (lf 46732801122309)) (node (lf 1396180759832051734) (lf 94563637559340) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 16644833497) (lf 9150612001129799385178) (lf 16644833497) (lf 16644833497)) (node (lf 3195163) (lf 891813891356016662) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682645) (lf 126450682986507) (lf 121506840682645) (lf 121506840682645)) (node (lf 869298094524989600) (lf 981890277923356724) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1013431976714764448) (lf 130851816718356) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457357) (lf 936849889374634032) (lf 3457357) (lf 3457357))) (node (node (lf 15235080355) (lf 837764092583575576) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 1116994970223034426) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047274569) (lf 127555160834096) (lf 7047274569) (lf 7047274569)) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 112159246352395) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 126450682724376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104460) (lf 918839884214009920) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630361895557480490) (lf 127556503011396) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433739) (lf 94563771711499) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 85767678754844) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 8265123241897275113548) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521933496) (lf 6125057704176870785044) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48930482233367) (lf 1026926274868150283) (lf 48930482233367) (lf 48930482233367)) (node (lf 855787295844221098) (lf 9150449846254446313516) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999919527894007962) (lf 1103472078591655956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391789) (lf 7969741122048971030554) (lf 3391789) (lf 3391789))) (node (node (lf 10805829783) (lf 1026940568519524363) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 5772050484) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678058756990325784612) (lf 108861986488346) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490139))) (node (node (node (lf 11074183301) (lf 112155286503435) (lf 11074183301) (lf 11074183301)) (node (lf 162734700625956) (lf 981890277923356696) (lf 162734700625956) (lf 162734700625956)) (node (lf 121509793800333) (lf 9150566950839874437184) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385142991847472) (lf 130857453863016) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10805715085) (lf 9060286516) (lf 10805715085) (lf 10805715085)) (node (lf 4362477613) (lf 981870486714122268) (lf 4362477613) (lf 4362477613)) (node (lf 52232641372183) (lf 1008926169741606996) (lf 52232641372183) (lf 52232641372183)) (node (lf 15973728446) (lf 7674638249566820237332) (lf 15973728446) (lf 15973728446))) (node (node (lf 102814874558611) (lf 126452897726536) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592287) (lf 981879282807242796) (lf 4362592287) (lf 4362592287)) (node (lf 12913148743045081579550) (lf 90169349013516) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522871) (lf 828755800930730020) (lf 3522871) (lf 3522871))) (node (node (lf 87046200935750735069642768) (lf 1117015862219309152) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026932878448541828) (lf 119853881704500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 107763145932836) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 1400971) (lf 136347495104523) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1026932871938015256) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 125351037141064) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 6272613637970259607564) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 126452897726516) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1035913683047989276) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 1026943867054456918) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 6272631657866327261206) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 1117004865827602439) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691421857) (lf 9150611975841031946284) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457250336) (lf 91269397528596) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211591) (lf 1044936279760633894) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 837755296490422296) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 918836583665827898) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394310) (lf 12349423658) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375473))) (node (node (node (lf 112711552966797) (lf 85771235803164) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 1008926169741606936) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223433) (lf 1035951066443415624) (lf 6510223433) (lf 6510223433)) (node (lf 991351) (lf 6124994653782087483412) (lf 991351) (lf 991351))) (node (node (lf 85771907383428) (lf 102263910203450) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 1026915279751774252) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 9150621011627589025888) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 1071957876451164182) (lf 3440925) (lf 3440925))) (node (node (lf 6936696433977169445004) (lf 136347495596043) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5570617411) (lf 1116998268757737524) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 91269531746326) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 8560199074089963962416) (lf 3244369) (lf 3244369))) (node (node (lf 1351717) (lf 94563637493784) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1008908578226700346) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258185) (lf 13289062470) (lf 7047258185) (lf 7047258185)) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 85763786211339) (lf 1335443) (lf 1335443)) (node (lf 843815) (lf 918836583665713176) (lf 843815) (lf 843815)) (node (lf 121510062301387) (lf 1008911876090396736) (lf 121510062301387) (lf 121510062301387)) (node (lf 130307430383788) (lf 122059079008326) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1695879) (lf 1008900880973791243) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1035913683047710748) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 8486511192379956658252) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 7010501419716539875348) (lf 2007277) (lf 2007277))) (node (node (lf 1261056275853262868) (lf 1116998268757737483) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 855786745484361882) (lf 981879282807144492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 909811794976522266) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 7010528444612839030810) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 119856096428122) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181701) (lf 126450682986548) (lf 42336097181701) (lf 42336097181701)) (node (lf 128108474425541) (lf 96767761055776) (lf 128108474425541) (lf 128108474425541)) (lf 3277151))) (node (node (node (lf 188423) (lf 9328820248) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 5637734424) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707800064226900869260) (lf 1116998268758081600) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 7010429357724455305228) (lf 958515) (lf 958515))) (node (node (lf 14027071633) (lf 9060384820) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 1116978477548503068) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 1026943867054456916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 972878684514615316) (lf 3260675) (lf 3260675))) (node (node (lf 120409073901723) (lf 136348502523976) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 1116987273641623596) (lf 12953575599) (lf 12953575599)) (node (lf 15101321423) (lf 12349177868) (lf 15101321423) (lf 15101321423)) (node (lf 3473723) (lf 7305703376888051138596) (lf 3473723) (lf 3473723))) (node (node (lf 123708011454623) (lf 1117018059967332363) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834058006599) (lf 123152416636980) (lf 47834058006599) (lf 47834058006599)) (node (lf 56631493189671) (lf 127554355527716) (lf 56631493189671) (lf 56631493189671)) (lf 3359079))) (node (node (node (lf 42333143932933) (lf 85770967089180) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068262641749675245580) (lf 119852807913496) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 119852807929928) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 7231862344203410636812) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 9060565044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 9150566931048665137180) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972287513) (lf 1117018059967332438) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326223) (lf 7231871356900223533078) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 5772050443) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171377) (lf 981886979388424244) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025179345) (lf 104463537258516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408201) (lf 8560181054193896308774) (lf 3408201) (lf 3408201))) (node (node (lf 6644097059) (lf 85767544340504) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874309) (lf 1026922976333332538) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 118758665027626) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3482023))) (node (node (node (lf 7527046286980976582794) (lf 85771235967004) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 1117012562409111576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556881) (lf 125351439925320) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040055) (lf 7674521155976508391444) (lf 2040055) (lf 2040055))) (node (node (lf 10470203524) (lf 1008908580441292858) (lf 10470203524) (lf 10470203524)) (node (lf 16644571321) (lf 837764093523214380) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224209946) (lf 1117019159479009382) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178785) (lf 7969930271034297679894) (lf 3178785) (lf 3178785))) (node (node (lf 8117414155484147122316) (lf 123154362794070) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 119852807815220) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 104463671476246) (lf 7181459523) (lf 7181459523)) (node (lf 3473749) (lf 936856486981271620) (lf 3473749) (lf 3473749))) (node (node (lf 6778363941) (lf 1035922479140667416) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 1116994970223198266) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032777) (lf 14899675230) (lf 8121032777) (lf 8121032777)) (lf 3539321))))) (node (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 4832264216) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 1008911876090298432) (lf 1679437) (lf 1679437)) (node (lf 15638249700) (lf 114361960628286) (lf 15638249700) (lf 15638249700))) (node (node (lf 81605370723245044590002182) (lf 94567328546860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488437388) (lf 136347495776280) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329751184) (lf 981896874993287244) (lf 123159329751184) (lf 123159329751184)) (node (lf 1693419988264583272) (lf 828747003763834900) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 86871553228934) (lf 102263910383674) (lf 86871553228934) (lf 86871553228934)) (node (lf 1414164371814563866) (lf 7527136367765052981292) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066955) (lf 11141029926) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 7453205266386399789082) (lf 3408169) (lf 3408169))) (node (node (lf 4228128799) (lf 126450683002891) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 136347495497780) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 118757322850326) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 999913478834339920) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 9328558104) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1026922976333217816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 981890277923536960) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 118761215164496) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 1116987274648551468) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 864776895194464284) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 1117004865827848268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134156258083004) (lf 7969741118750436147220) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 50031738740763) (lf 9060401224) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559197) (lf 1116987273641525292) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034775) (lf 936845487368699952) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 8781415875692177211418) (lf 3506485) (lf 3506485))) (node (node (lf 1318945) (lf 1026943867054456843) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 125351037157428) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307766132901) (lf 118757993938976) (lf 130307766132901) (lf 130307766132901)) (lf 3440993))) (node (node (node (lf 1138699) (lf 123154362794008) (lf 1138699) (lf 1138699)) (node (lf 102816082649251) (lf 126450682888216) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 1026932871938015304) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 6124994649384040972300) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 9328836660) (lf 3422724115) (lf 3422724115)) (node (lf 105564995960976) (lf 1008892084881096732) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106603545) (lf 1117018059967332436) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 7969876226739257507860) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 112159514869836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 8265123224305089069100) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 114358605185036) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 909828290805055524) (lf 3408193) (lf 3408193))) (node (node (lf 864779649745649808) (lf 1117019159478976523) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263053914246) (lf 126450951569460) (lf 113263053914246) (lf 113263053914246)) (node (lf 108203214782563847118569510) (lf 107763280150566) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3359083))) (node (node (node (lf 81000834017453136398098442) (lf 864776894657298443) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351106279510409228) (lf 136347495596056) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714439) (lf 136347495612488) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 909828289194442764) (lf 958549) (lf 958549))) (node (node (lf 46731190542357) (lf 136347495333899) (lf 46731190542357) (lf 46731190542357)) (node (lf 7986274327) (lf 837764092583641132) (lf 7986274327) (lf 7986274327)) (node (lf 66526426767385) (lf 1008926170412744794) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375385) (lf 828755799991205910) (lf 3375385) (lf 3375385))) (node (node (lf 121506572230797) (lf 125351037141003) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305118368) (lf 918839882200645684) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709890896033) (lf 118757188632596) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375437) (lf 936849888971980842) (lf 3375437) (lf 3375437))) (node (node (lf 15235063971) (lf 85769020735512) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098593321030) (lf 1026922976333430842) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 57731273498697) (lf 108863462883376) (lf 57731273498697) (lf 57731273498697)) (lf 3424627)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 125355869642914) (lf 119852807651352) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 1116998268757803072) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098570) (lf 114362363281476) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 94563637493771) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 9150359765465805717532) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1008918473160179788) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 828750302298767380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86871553228934) (lf 918839882200645643) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276715) (lf 8412580083304722071596) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867162) (lf 16443293766) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244331) (lf 6494001596149522546714) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 136347495612427) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 1008918473160097844) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 12349292570) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391835) (lf 8191327254005001420868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 105557411430411) (lf 10000375941) (lf 10000375941)) (node (lf 7046832165) (lf 105557948629016) (lf 7046832165) (lf 7046832165)) (node (lf 114912724033677) (lf 8412697187890150195264) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522337840) (lf 127557845188696) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 3288604689) (lf 102263909990452) (lf 3288604689) (lf 3288604689)) (node (lf 4362477613) (lf 918820090991411228) (lf 4362477613) (lf 4362477613)) (node (lf 52232775720983) (lf 126450683002964) (lf 52232775720983) (lf 52232775720983)) (node (lf 16510730462) (lf 7453250299084138692628) (lf 16510730462) (lf 16510730462))) (node (node (lf 87421711769747) (lf 125351037042695) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592315) (lf 918828889097732140) (lf 4362592315) (lf 4362592315)) (node (lf 105784551419033653416149022) (lf 82472767504396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424567) (lf 8191237162221244547104) (lf 3424567) (lf 3424567))) (node (node (lf 35736342700049) (lf 123154631311456) (lf 35736342700049) (lf 35736342700049)) (node (lf 125358017388738) (lf 1008926169741606964) (lf 125358017388738) (lf 125358017388738)) (node (lf 9003056068993060733092) (lf 96768029491236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539297))) (node (node (node (lf 614411) (lf 9329000472) (lf 614411) (lf 614411)) (node (lf 837764100167843978) (lf 112155958018072) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989323) (lf 5772050504) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 123154631229492) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1116978477548601372) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 1026940568519524438) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 8560262109091584475156) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1035940071326973963) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 8412724198492798189612) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332287299617) (lf 84672327663636) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522881) (lf 7453277330577507614758) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453079184) (lf 136348770959466) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 8043645209526441345082) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 127554489745446) (lf 131407277777063) (lf 131407277777063)) (lf 3506539))) (node (node (node (lf 112711552868493) (lf 85771235786780) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511141) (lf 126450683002904) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448841) (lf 119853881704520) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 5682272796012252938260) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 918836583665713163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1396180759026647062) (lf 94563771777068) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 2031833) (lf 9150621008329054142554) (lf 2031833) (lf 2031833)) (node (lf 3244315) (lf 972878684648833046) (lf 3244315) (lf 3244315))) (node (node (lf 103914654638221) (lf 7114227723) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 1008911876090232884) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 84672461881366) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490125) (lf 972878686393663536) (lf 3490125) (lf 3490125))) (node (node (lf 12013887651) (lf 864785690750451736) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 9150566947541339553850) (lf 58829979623499) (lf 58829979623499)) (node (lf 860263) (lf 130853695766576) (lf 860263) (lf 860263)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 9060401163) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 7113965592) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495237412451287052) (lf 9150503900445091135552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 111063962566726) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 94567328825388) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 981870486713958428) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 8412697194487219961932) (lf 6107586627) (lf 6107586627)) (node (lf 1121531563521802424) (lf 6272631656766815633428) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48930482233365) (lf 1035933474257109003) (lf 48930482233365) (lf 48930482233365)) (node (lf 855787295844221082) (lf 918828887084433452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305051) (lf 936831193717538838) (lf 15101305051) (lf 15101305051)) (node (lf 3440941) (lf 8560036932408750424090) (lf 3440941) (lf 3440941))) (node (node (lf 12819112095) (lf 1026940571136852058) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 119852807913524) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604253569890156580) (lf 118757591285786) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539291))) (node (node (node (lf 13221666949) (lf 112159514787864) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1026926274868150296) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317119488048) (lf 5534689831825006821388) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 11879456909) (lf 4832264203) (lf 11879456909) (lf 11879456909)) (node (lf 532529) (lf 1008892084880998428) (lf 532529) (lf 532529)) (node (lf 65427317907479) (lf 1026940568519524436) (lf 65427317907479) (lf 65427317907479)) (node (lf 135255903944894) (lf 891813891221798932) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 120407060603027) (lf 126450682888203) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 1008900880974118956) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 91268860657676) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359035) (lf 7010528450110397169700) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919787536) (lf 1035953265466703883) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125358017388676) (lf 1117012562409111604) (lf 125358017388676) (lf 125358017388676)) (node (lf 61029942616135) (lf 108862657576996) (lf 61029942616135) (lf 61029942616135)) (lf 3457381))) (node (node (node (lf 1663115) (lf 136348770959384) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 1035940071326973976) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 126450682986568) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 828750301761896460) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 126450682724363) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1116978477548617756) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 1035951066443415638) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 6493992586751244533782) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 1117004865827602443) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389105) (lf 9150620983040286703660) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401054597152) (lf 93468420816916) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 864776894657298456) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 102260219117626) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 104465013653546) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408241))) (node (node (node (lf 6346382602072256233604) (lf 981870486713761803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 1026940568519524376) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 123152416637000) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798679) (lf 6272568606372032331796) (lf 7986798679) (lf 7986798679))) (node (node (lf 10470203538) (lf 102263910219834) (lf 10470203538) (lf 10470203538)) (node (lf 16644571321) (lf 1035922479140732972) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 1117015860944126048) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473693) (lf 7969876227838769135638) (lf 3473693) (lf 3473693))) (node (node (lf 8117288054694580748428) (lf 119855827861590) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6644359235) (lf 112155286896692) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 93468555034646) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 8560289146082511536176) (lf 3375445) (lf 3375445))) (node (node (lf 3557072931) (lf 94563771711512) (lf 3557072931) (lf 3557072931)) (node (lf 113813212455107) (lf 9150593969139103825978) (lf 113813212455107) (lf 113813212455107)) (node (lf 860261) (lf 13557497930) (lf 860261) (lf 860261)) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 85771235328024) (lf 1597587) (lf 1597587)) (node (lf 95668720124038) (lf 102260219002904) (lf 95668720124038) (lf 95668720124038)) (node (lf 130306155323595) (lf 1026926274868314176) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 1026915279751708683) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 85769020932124) (lf 16040468655) (lf 16040468655)) (node (lf 119860928987282) (lf 1008918473831350348) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007229) (lf 7305649324896429572116) (lf 2007229) (lf 2007229))) (node (node (lf 1261056276323049492) (lf 1116998270033264704) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12953559227) (lf 1008900880974020652) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 1103500666297057306) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 7305676349792728727578) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 1117012562409111559) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 7114227764) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425509) (lf 12349341728) (lf 128108474425509) (lf 128108474425509)) (lf 3318163))) (node (node (node (lf 581639) (lf 9060401176) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 5771952152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 112155823800392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 5637570571) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 918820091528314908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 1035951066443415636) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 999900282278887444) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868947) (lf 136347495497739) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 981879282807259180) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 104463000387596) (lf 15101321375) (lf 15101321375)) (node (lf 3506491) (lf 7674638258362913259556) (lf 3506491) (lf 3506491))) (node (node (lf 106113677893777) (lf 1117018061242564708) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 1117015860944044084) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 130852890460196) (lf 61029808136231) (lf 61029808136231)) (lf 3408231))) (node (node (node (lf 42334217805837) (lf 85765396856843) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 123151745450008) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 123151745466440) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 7453232280287582666764) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1220629) (lf 7113965579) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 9150593952646429409308) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426865689) (lf 1117019159478976598) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227925) (lf 7305658333195195957270) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 9328836692) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171361) (lf 1008908577555300404) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025179297) (lf 107762072190996) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457353) (lf 7969930279830390702118) (lf 3457353) (lf 3457353))) (node (node (lf 6644129827) (lf 85767678558232) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745221) (lf 1035930175722291258) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 127554758180906) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506545))) (node (node (node (lf 7527046286980775231620) (lf 1116978477548142603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 1035951066443415576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329751244) (lf 1117018059967332424) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130791) (lf 7969669061156398088212) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 1026922976333217803) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 837764094462738476) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 9933070356) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211553) (lf 6125039693076896153626) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615890572) (lf 123151745466379) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161584323) (lf 123151745351732) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 107762206408726) (lf 7181459491) (lf 7181459491)) (node (lf 3490133) (lf 936857586492899398) (lf 3490133) (lf 3490133))) (node (node (lf 3557072901) (lf 94565113888792) (lf 3557072901) (lf 3557072901)) (node (lf 927853687049044106) (lf 918839882200711232) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 991337) (lf 15570763880) (lf 991337) (lf 991337)) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 112155286732824) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1026926274868215872) (lf 44535388921925) (lf 44535388921925)) (node (lf 16644907238) (lf 118760007204926) (lf 16644907238) (lf 16644907238))) (node (node (lf 1187979) (lf 837764098019508268) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 774704901304713244) (lf 3288719403) (lf 3288719403)) (node (lf 123159329734800) (lf 1008918473160163404) (lf 123159329734800) (lf 123159329734800)) (node (lf 1693419988264583256) (lf 7010456383720266088468) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 86871553228934) (lf 1116994970222805003) (lf 86871553228934) (lf 86871553228934)) (node (lf 1414162721943142426) (lf 864785692092792876) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 2007224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 6272631660065350516762) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 7114244107) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 112155823800372) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 122055857782806) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473751) (lf 1071984267011932264) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630618117) (lf 102258473893899) (lf 4630618117) (lf 4630618117)) (node (lf 3288653861) (lf 1035930175722176536) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871693) (lf 1008911876090413120) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944145) (lf 122059750096976) (lf 7449944145) (lf 7449944145))) (node (node (lf 2214731789) (lf 1116987273641295883) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 864776895999770652) (lf 16040452263) (lf 16040452263)) (node (lf 12544308434414017740820) (lf 119852807929940) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577847487) (lf 8560036929110215540756) (lf 16577847487) (lf 16577847487))) (node (node (lf 50031738707987) (lf 123151745351687) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 918828887755554860) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034767) (lf 134705745166440) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522869) (lf 936849887898239002) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 1035951068658057312) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 126450683002932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 127554087092256) (lf 128108474179749) (lf 128108474179749)) (lf 3473761))) (node (node (node (lf 106507) (lf 123151744958475) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 7114129432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 1035940071326974024) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 6051225687487578062860) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 119852807651335) (lf 1812127763) (lf 1812127763)) (node (lf 105564995944592) (lf 1026906483659014172) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348809) (lf 1117019159478976596) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 7674755343157132083220) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 1008918475777507404) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 8486484153190006341676) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 118756651761676) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 7674728330355460833316) (lf 3440961) (lf 3440961))) (node (node (lf 1008894837821505680) (lf 1117019160754192486) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 126457193447558) (lf 1117019159478976564) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407277777123) (lf 108862791794726) (lf 131407277777123) (lf 131407277777123)) (lf 3391851))) (node (node (node (lf 86321394720901) (lf 918820090991050763) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292645) (lf 119852807929880) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1008926169741606984) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 936849886958714892) (lf 958517) (lf 958517))) (node (node (lf 46732801155093) (lf 136348770959412) (lf 46732801155093) (lf 46732801155093)) (node (lf 1396149972701069334) (lf 94562832252972) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 16644833497) (lf 9150593986731289870426) (lf 16644833497) (lf 16644833497)) (node (lf 3408153) (lf 828759098526138390) (lf 3408153) (lf 3408153))) (node (node (lf 88521223348365) (lf 125353654517844) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305052832) (lf 105558753935412) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709622460577) (lf 122055723565076) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391821) (lf 1044936280029069354) (lf 3391821) (lf 3391821))) (node (node (lf 11476983971) (lf 1116978477548142616) (lf 11476983971) (lf 11476983971)) (node (lf 12101532535098593321028) (lf 1116994970223018042) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7047274597) (lf 114361021104176) (lf 7047274597) (lf 7047274597)) (lf 3473779)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 123151745187864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104516) (lf 918839882737614912) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630363545429098538) (lf 118760409858116) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 94567328809004) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 85766739230748) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 1035940071327055948) (lf 5704933443) (lf 5704933443)) (node (lf 136904835801273) (lf 7010483405318030360596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143619768341) (lf 105558753935371) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 8486367059599694495788) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253801626) (lf 16443441240) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 7305658335394219212826) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 1008926169741606923) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 112157300195380) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134604255219359170628) (lf 104463939911706) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3440987) (lf 7969930297422576746566) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 9060286488) (lf 11074117765) (lf 11074117765)) (node (lf 1333122667527847972) (lf 105558753935384) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 121510062301325) (lf 8486484164185122619456) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385142991847472) (lf 130856380121176) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5436088337) (lf 105557411659787) (lf 5436088337) (lf 5436088337)) (node (lf 401453) (lf 85767544700956) (lf 401453) (lf 401453)) (node (lf 48934106488855) (lf 7114244180) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510730430) (lf 828759098391920660) (lf 16510730430) (lf 16510730430))) (node (node (lf 102815008792731) (lf 125351037042699) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244527) (lf 9150503889449974857772) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 84671790792716) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473719) (lf 6272640672762163413028) (lf 3473719) (lf 3473719))) (node (node (lf 53330676293657) (lf 1117015861950873696) (lf 53330676293657) (lf 53330676293657)) (node (lf 112163408068740) (lf 1026940568519524404) (lf 112163408068740) (lf 112163408068740)) (node (lf 9003074083391570215076) (lf 12349374500) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375461))) (node (node (node (lf 1155211) (lf 136347495104519) (lf 1155211) (lf 1155211)) (node (lf 837765199679471754) (lf 981896874993221656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731147) (lf 119852807913544) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7010456379322219577356) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 125351036878859) (lf 14161191059) (lf 14161191059)) (node (lf 483379) (lf 1008892084881113116) (lf 483379) (lf 483379)) (node (lf 48934106505241) (lf 1035947767908483158) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 5903651740395191353366) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 112157300195339) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 1008900881645305900) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457315920) (lf 87970862596116) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 8781442903887011250214) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 774704900767711256) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964805) (lf 8265006138411358617658) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608413863) (lf 130853024677926) (lf 128108608413863) (lf 128108608413863)) (lf 3539307))) (node (node (node (lf 95118293049477) (lf 85770967367708) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 7114244120) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388905489) (lf 1117012562409111624) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147495) (lf 5903633724897170210836) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980732527781374738436) (lf 918836587893719098) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1396180759831953430) (lf 981879282806980652) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 16644833497) (lf 1117012562409242714) (lf 16644833497) (lf 16644833497)) (node (lf 3277083) (lf 999900282413105174) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682637) (lf 9329000532) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644342851) (lf 1035933474257109044) (lf 6644342851) (lf 6644342851)) (node (lf 1013431976446263456) (lf 87970996813846) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178833) (lf 999900284157935664) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 94562832187416) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 8412724206189379584058) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274569) (lf 12752191550) (lf 7047274569) (lf 7047274569)) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 136348770959367) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 136347495333912) (lf 1368103) (lf 1368103)) (node (lf 1495239061920055308) (lf 105558888316992) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676909) (lf 114362497499206) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 981879282806915083) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1008892084880834588) (lf 11879702699) (lf 11879702699)) (node (lf 6107586579) (lf 9150566957436944203852) (lf 6107586579) (lf 6107586579)) (node (lf 1121530463204868280) (lf 6493992585651732906004) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1261025489527685140) (lf 105560230330379) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 855787295844155546) (lf 94563637723180) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 972859990736568342) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 8781397861293667696666) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 1035947767908483083) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 123151745450036) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604255219358924836) (lf 90170691190816) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3211615))) (node (node (node (lf 13221798021) (lf 9060384792) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 1116998268757737496) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 9150611986836148224064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 6272559594774731063308) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 112155286732811) (lf 14026940557) (lf 14026940557)) (node (lf 4362477585) (lf 1026906483658915868) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151174) (lf 1035947767908483156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 909828289731313684) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 7114129419) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 1026915279752036396) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321435) (lf 93467883945996) (lf 15101321435) (lf 15101321435)) (node (lf 3391803) (lf 828759099465662500) (lf 3391803) (lf 3391803))) (node (node (lf 106113677910173) (lf 125351439925259) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 1026943867054456884) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 114360215797796) (lf 61029942616103) (lf 61029942616103)) (lf 3506533))) (node (node (node (lf 1155085) (lf 774704900767711243) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1117004865827602456) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 7114227784) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 7010483400919983849484) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 126453166161972) (lf 12013756563) (lf 12013756563)) (node (lf 102266595197074) (lf 8265123215508996046876) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332287332377) (lf 123152416637014) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 7969732112650693017622) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 1117004867103031372) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 1116987273641803820) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212121) (lf 96766955749396) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260743) (lf 7674737338654227218470) (lf 3260743) (lf 3260743))) (node (node (lf 6644080675) (lf 85766739034136) (lf 6644080675) (lf 6644080675)) (node (lf 57730333745223) (lf 102260353335354) (lf 57730333745223) (lf 57730333745223)) (node (lf 8781695141208057757862) (lf 107763548586026) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441009))) (node (node (node (lf 7526974222789667537028) (lf 1008892084880637963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 1035947767908483096) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 1117015860944044104) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974951) (lf 828744804740546580) (lf 974951) (lf 974951))) (node (node (lf 10000416900) (lf 981886979388424203) (lf 10000416900) (lf 10000416900)) (node (lf 2031801) (lf 94565113954348) (lf 2031801) (lf 2031801)) (node (lf 1558297154224275530) (lf 9150621013826612281444) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 8560172038198548529174) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939732) (lf 119852807929867) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6644392003) (lf 5637734452) (lf 6644392003) (lf 6644392003)) (node (lf 7181475939) (lf 96767089967126) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 1044939579503476798) (lf 3391829) (lf 3391829))) (node (node (lf 29140078338083) (lf 981879282806915096) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410416455883) (lf 9150611983537613340730) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032805) (lf 13960151120) (lf 8121032805) (lf 8121032805)) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 94560952975371) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 102260353220632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1035933474257272896) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960551) (lf 114362765934666) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695903) (lf 1035922479140667403) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1116978477548339228) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 9150593979034708475980) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 7453223277486374420500) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 5637734407) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 1026915279751938092) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 936842188833816618) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 7453250302382673575962) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 1117012562409111563) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 136347495596084) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497681093) (lf 107762877497376) (lf 130307497681093) (lf 130307497681093)) (lf 3342687))) (node (node (node (lf 1237127) (lf 9328836632) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 119852807815192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 112155958018120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 936845490254913676) (lf 9328820276) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105564995961004) (lf 9150503880653881835548) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348821) (lf 123152416637012) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326211) (lf 1071957876316946452) (lf 3326211) (lf 3326211))) (node (node (lf 6862900449933387776138) (lf 136348770959432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 1008900880974135340) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 107761535320076) (lf 14967070927) (lf 14967070927)) (node (lf 3522875) (lf 7969786163542802956324) (lf 3522875) (lf 3522875))) (node (node (lf 123705863938193) (lf 126450951569419) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 1035953265466703924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 96768163708966) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424615))) (node (node (node (lf 80999653353768227677749252) (lf 85771235524636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 125351037141016) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 125351037157448) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 828755799320117260) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465171) (lf 9329000500) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461588500) (lf 9150611967044938924060) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769417) (lf 136347495776342) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277077) (lf 7674593214670058078230) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638235) (lf 119852807913483) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557105825) (lf 102261695397940) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025113761) (lf 108861583835156) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490121) (lf 7453277332776530870314) (lf 3490121) (lf 3490121))) (node (node (lf 11208532131) (lf 981870486713761816) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 102261695512634) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 12349472816) (lf 1908841) (lf 1908841)) (lf 3539313))) (node (node (node (lf 139275) (lf 1116978478823964700) (lf 139275) (lf 139275)) (node (lf 8707655931444491223180) (lf 1117015860944044056) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 126450951569480) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 8559964871516177481748) (lf 2023655) (lf 2023655))) (node (node (lf 5838659603) (lf 1026922978950807610) (lf 5838659603) (lf 5838659603)) (node (lf 34638576050203) (lf 8412553061706957799468) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350227) (lf 16442884116) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244321) (lf 6272613645666841002010) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 123154631229526) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 125351037042740) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 108861718052886) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 1071965575314260038) (lf 3539285) (lf 3539285))) (node (node (lf 6778429477) (lf 1116987273641295896) (lf 6778429477) (lf 6778429477)) (node (lf 981897982156300426) (lf 105558754000960) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 860233) (lf 15973417070) (lf 860233) (lf 860233)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p30340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f063ed87c08ed71f6c3b5475d8fb61d723dac7db0f691afe40786be8f77203c3e2479f901e1eea3a0c7410f3d1e6e3e8879a8e031f4438046b78ffe1ada3a8c7ff0ea11a664068698900f202c34c480390061a623f5c8090d311fa640386988c931fac32447e78fd219223f0c7e70c911afe3f0864880031afc00046bb8d76000235cc6b900011ade35b8000a15700cc0784181830242aa848c45721210876020821ca0c7199c831501180a64042243c053090d0ade02982b69f9b010c7e64fd781763f5a1fdc05507f501f6027807c80f3013c03c45ab8cd616aa1fec05507f9100602a840084430104110421f8082087a127c053049d091e02982468493014c124424d80a60932348c6690d2101de027807680eb013c03a407b809e01ea083c03f020d16a633585a88b6319ac2d845ad8cd616b22d7c66b0b5d1a4e33486928d2b19a434a4fa580a23e920a0c051028104fe028813e878f010c1e343c980860f227f6c3811fd908960208224a15f0aa482e50ad8c2a1a92855c0490186052409450a9885a1202853c7230e2f1f6c38b50a58d4a185410741758326042a0b9c1750d4605ca851c61904f9428630c84369fc3157c7f0416782ce00b407d43cb80860f2a84fc6a306c51d8e3a08762a07f010481f509d83be426e15390469f6f014c7db46d988c61772042c6d9010942662498fbea12f122c7dc5085817a116405146cf800242143675051a0a2018a84ac29d05891b7e3e886dea1271f7c3a7874d069d424602085cf0791423e01a80f287ff01541ff508d8172071a825c0852096040a201c0550805422e04780a10581422633c8fb8844701041115087811e0b1236dc6db010942163f686b8a107022c04e82c08da71b4c04247e3900a1f8c324508186f20eba821c25105790436000808520861ada082c03f021903260648104821300fc08447598e821d6283fc3550589414682880848dab1b54042504585fe02148228128847b0bfc11e507d8926149427c507b813a41d283cc04b047941de156834e8e6f201439b507581160b12839c0b905892b2e01980f68f3b1fcc3a3470f8e1e28545ce80e515391c3e38780e301ce2b2a387ca6301d2279235ec70f00021e7435e421d85320872838c68520df1a643f88805100541b639187078fb61c1a835c68f05ed41a601f80c902111b16362877c8f1b20143c65067856a0d223f9c7f50fe51dde40287768e6b199c16682da8d930d243648734a0cb07041b35063859a0b62830c48d1f71417622d80a28e17199c3854105807e067c082470b859a417211fc23f010a410c385505f833e042e01f810aa0bb0b648178302a0b7203c39a46cd8ffe1b327dcc6490d323ee43f04feb8c923fac3d750598ffe1c2a82bc1c106d541560c0814b20a7021403090518da61ff436546d78dae02123aac7ed0ea9413e1b884b30785413622a80a28dc71fb4371504b8dc61fb436b5049854a411e020821c8ddf1f4437746eb8ffe1baa822c6eb20871ffc36a47618dde1f443b0414380a2050a7f5c80f0fc1085602982148f8f01547f5424b900a1f1a10ac2a10495083610680090429410602082a5207f077c10e47d98c5a1b0e36187d8a07b010c1bc83c69003002c00f820a8e67200434c414580a20512363c6c70e6540be817873483d707a40f5865ca01f0c9428f900e8d8b1b143fc503b80d611020a9c12302a51c7e402871ea073199424584a2a06f19d41de84b68e431a642a9872110051b263648742a06b06bc1a550338e861ca64078728a0630ad47e54721900a1e8a360c72106961b043a3502f901e1c72816c2db1fdf1a647f787208d0f1984343502b81fa0baa814c2cb04360ba23f2c7e50c91409e37987798fea1de2812c67b0d5d1ba636286e8a047133c6c250218f261eac39e501f8eea1e2e407878aa03b07042b8501b8eea1e064078780a0330c5418b82d30491405e37990158fea1c82809c51f00d606fc0bc501183de0a8c124500f837a01ac0bc500d8cf2132c07e84b8a0170c9435242b78542091a0d6c2b7035a0d3a243c29f049111f623e808f090d402633284c109161282803c007003a0eba802c3150632014c0f082a10491400e19c8314a003015422e838108053ffe7ff8e2507aa38627ffcff71c520f5c70b4ffd863e0c627fdc08b011e150a7fcc3230d493fde1ef83d31c390f1602183c4821b06840864ff5812a026c0104ff38cc6165c7f8c6990f663fbe3fa880683cb078c0f2865c9fdb010c22e83c49fd7117c2014fe98d1e13c27f3c46701453f96067849c9fc7146c21e4fe188b23f7e0cb85429fbb007407c41cf8a3611020e4c1cf011607227edc6190d491a5e33486969fb319a433d86949faf157c7eac45909093f4e05c836105893f462b286a49f9f065c0e385590d493f3622b83c49f971a641a48803100a1d127e4c67309c61a1a7e3c6190c9a3f1628f8fc3864e1a927e0c51f0d493efe1f68fbd89ee3eee34c878b1f73203c4004fb78546092a7dac3ed0c213ece33086850b223ec63f887b1900a1ec27d7c25d1f5b1a6438b87db10113eae32686191f53146c3524fa787da13f27d2c0d902813e8e33086730d0d3e8615986349f3f0b3c1968300844b079c14f82249f3b14947cdc49309ed3e66159825c9f2f086c11746838cc21a0a7cac46d08e6327a7c9c3bd07c1) (ReplayFast.packedGroup 6 0x446e2c18020a22f1df43fc8686a2270124026910f091a1e3c4dfc77909451dc63a8877093531fc43434997856a18d24c2c63d0b1d25ae2c1858100412536329850a8cbf44ec32f4935863e1a9248ac79d069524060df81b90145235615982608cbf197c4d488d5009a011c0258915132e14dc480894d12d6142c32986ad0c3a26fc30887cd0eda104c236893492d725ac32f89a90a6e26124e2c0e902ad2616026804b137e444c30e84610c2218943e482a90fe61ac4336867b130a27142618686a2271994356866d0cf626144e28d1d8986448a480c96b0cbe26a429b8d1d0a1a444c356864b0cda19ec4c289c50986445c48051138cbe26a429b8d1d0a1626fc1fb850d009a012c30e86250c220aa43e786b10e7e192c33d89011389347632f89a90a6e194c35886ad055234741fb86249a3b197c4d485370ca61ac435682a90c3a12244b5804d009626fc312861108b61f243e285690ef212f4250838d225610da480c6610cbe26a429b89bf120226d63e287ea9203013402586110c2644b430e8645136a1acc30a86a522260c2c48049158092013489b48d58092013428a9137132d21e6195834a8deb416c378465fa24215140249125226a265c89e89152266240437a86a50cbe19a44b589c509aa227c88c8879026e13ac68e489f8df21a6237ac0470096446c18f86f5113e235438b81f904c544ce89980490096450a89ec049009644f448088d52283199c8a0514391aa450639982cd20b60c1a89ed121224a0c74352865f0cd219ac4b589c5136a261426a86710be244e68378682a26b4494890913510f2012402691390d4a197c399896b0f16443a89cc049009a44e489d84fca273012402586390c8e1ccc34c905b0df20c1c88c8901063a245289ad125224201240269135226f443c4b551358092012c3ca878b0e7e1ccc31d865f060e1a941908900a24b449489c8878a24b449448a8049009a446437a86f10df21dac3c59137132e13f431c8698a24b4494024804d226a240419c86b10a4644f44cb85170a0614044a68d1b227f1ffc898513d8092013427d913b8f2644cc40351398092013428c851f12d6265c4a6910f22621dac3c85135a24a0124026804b226a0c14183832b0c761ac43f587330a461dac3c584fb132e44de8988517129944d639f8699226719944b5512f859a0c1a890d121225e44c44a68615137e44b44da5131809a011c88f512f809a012c3b589bf0c2618dc3f5512d809a012c8885121809a011c3e687c50eda4484895c615136a198c3f5512986721ac435783130546119c31251278fe61f22892c9850cf6271426486610cda448e8378686a243253488fc471082544763548314a23301240239118a2370124023832110f244660d58154a22b41f488a878ea22f1ce488ac7f30d0d444e024804b060d44462bb8612a21f123427e510d809e02cc051510b800e082a807c51f201e0c94051804f02f1442635086a3086d1f862e087c10fc1441e0188076839f0ffc201837b039d00ce01982109cd714740be4e699cd616f473451058a2a146c0a0800700ed440e14e910188b6189287fc0510a7614dc051800f028143f630c843e9f4b141c7d250fb85360b02866c05f219a06ca87cc13f0286036428550f7858243d60508480a1e700b407b50f1817a0b02877c4f30a8543b614d82c2870b0e141c1865ca08b012c1469044a1d70a6c1aa90e2a1d30df41d7435f86be1a92873c4570795439614d80b906b20af2871c0bd05890d6e1ad86a4a1c340cc1a450df853a0af286ec29d0581436e04e81c4a1b302f4240507386b20a6c83950d783460d0a86ac29b034642127f3c1a31fcd434e01b83aea15f067c01f90aea1a3041c00e83c4a19f06cc03090cd8d9a1bf2865c37d07613f9e1548fe6a193118c1e450c786f2431623183c4a187006c07b50c1859a0c0285fc08d01160d0a85ec3b10c2a3f8a85dc2d90e3e1d141a450b98d1e182285bc27904ee1a9285ac2cf060642ce82d8732a1630de41e25051a0a20d0a36fc6df0d754156008820a8eb31afc38e43c18eb20f02828c2a90d59413e1b683c084ff1d3434c427b84fe1a8413d476f8ede11da7ffc02f016609dc0b680749fbb1e2c27b480f8b4e0832216c0b7085a01e2406c0bb038d202e34c874d06950dfe28d81ca86fb0dfc1be865c901300bc13c843500f1201640388038f52153a3ffc76d100d1ff60058fdc8feb011c82847ed814e415211ec04b04791f96226904e8fb7177c7ff47d18066082a2c9c6630b2516563318594825301240944063808e018a095c04902550f0601e83c080bf011c02f43bf807a0efa1e1c03d0785040e01d810287e701341f94061808e0182032c04700c91f2e238840e85bb199c16e42db8cce0b6a16fc66705bd129633284a48953199425444a78cca129a251c66509450b6633382d88d0b198434246898cc21a22250c6650941165e33185968b1f198c2c745918cc616423dfc7f50fc91ece3fa87be8f0b1fd43c2472d8fea1cb23d5c7f50f651d9e40288028e9f20143b34713900a1c4a35cc7ed0d711b763f686dc8da71ff4369474d8e9e1d3239fc74f0e7d1c9e3a787268e371d3c38d47098e9e1c2237cc74f0df11ea63d587a88f271eac3c947898f561e223bec7ab0ef91db63d5876c8ebf1eac3af46f78f561bda3e2c7db0f95)) (q (ReplayFast.packedGroup 6 0xb5c32e4849a2ee154241dc8491076045c4a4885f135a08dc167804f002a001402991c51cbe05340798eaa935b25bc33986610ece1fc434384dd1099264630e86b2929322e402a80531e5e147c28c8949132226b411b83ed1ec53cd63be84a09e5f0c940278015000a0144781c0f702f520ee2a2883b1da7135433091869d1b147c21e4e858a861aca424d1c9109138e67468e85029638e2442c51512c521264428821059e0054002805300a2223c07b80e705b61c7439488491129390e16d87270ff61a1a71dd1b711a238ec17f8e429d37013c029828104f6185c7814e938be219cc7d94e8b8f6a1c8a741c2cb01c60b6a740c2cb05b522e6192804f00a222e2729d1590d31390e02780511c8638ea724cfef20c5217e42f867303f2418c39387fb119538de11b91c4822f045c17b4e358ce623326d8c5770b21258e02a80510a6e143a468c0531d0623440a5814d1d152346741804f00a638dc0a48e52919b198483788cb8bfa1a1245cc51d038205e241dc6611076258c8378fc8822f47240498055009e001402980170cd2411c08b83251d9e0d841ab81c11c6a22b4724820b110a36c40fd88d111be08dc46686a50a3e146445c88cb07da398412c8f5e919b233404a808700a6185445c848308e20abc7b04db180a636c2724c361064a014c724916a9c6b0c94767835703820d8471a4e49800a005c72486170421391e1f6860c9b63391c74082ff1b613a0679a8ed305c63cba73ac5f50b2138d60278015000a014c00b805101ee05ec34f85190502082c71a89611086226407381f91ce23a4c1718e9a9c6b0b2c71a882911e623ec737c0e705b63c1c4624e35859638d439a82d91cde039c0fc88209cdf07e44474e358cce3fba4aec3ed09ed231626b88bf891a128a424c2cf1091045e08b886d90da22fc41280e9107522fe07280e3117d21b640e885f01ce21b208bc117002a001407891c900a6014441d88f3117e0b3c16d871d0e522574424c67901fa39d41754117802a001407891c9022e20746a580fd10e5045e00a800501e2024c00b90472392212441488ad05960b6c39286e9118a06941ab81171ab60b8c6a948c5809e01444bf80fd11e9212600a800501e2024c00b904723922124462497f9cda38d40a58e6e918b25fc167805300a2231416d871d23a239d407e82e312f2048c7404e759cea0bfc73648c580a2232c462812301fa39b28e8c2cf0e52416c181812312f240ae33c902a92ff0b3c028882510860b6c091871d1cda3a0482d82e30605212602a805123a6143c2888523091214dc1678015000a03c40488087038e21248e882db0e4a1df48af84a309ae20fa424c849239e25fa8e9c2cf002a00140788091010e14540e391d31092233416d87250efa25fc8eac48b098a128a8e9c2cf23a20b6c39286e90efa457c41f84d7035204728e8c8250352353a8e7c67901fa131407284b92036128a8e6c3ed0c25472e2518f0985b63c1e393877e9d9f013c00a800500a203dc0b94e47809e014c0288e471e0e09547844e49864a013c029805104f60a0c1b0869f02f1390e72482e31cda3b3c0a78e42a393024400a81069dfb171c32e4e49809e014477e8e81029e39228e3c7eb0d8618aa8e2c05300a20c1c68c90b2a38708dc183860f0f8a1cea3ecc7d90fd547063f587b50b1d3a0e027805300a2392c77f814f1d0546fe3e2860ea377024c04382c49e07001400b82109d1f26d43074e4f8fd61b0c3184e3b809e014471d8e4e9caf19cc8dd4e3b9c763a3c0a68e569c9f393c7814e878e4e3a1a8dec04f00a23c04726814f1d0946ee17586870d8e1fea8dcc2cd205946de00a800501f11b1636284a2a36b0aac31851b38126021c16051b18d861faa4dfc9bf0fd146be8a584a0a35b1a8c1b551398cc244e2743c7fb0d09393e743814f1c9d38ee0a4814b1c7546ae0188078a35318f432184b6a34f08dc399905b060146960f681ef0cb9468e8a8832700ed468604584829e5b02f42414e27809a113436945498a9215347134f2b9e56151c2a68f2c9e573e342a58f2aa33f066c188813ea33b02e48cdc1950145466628d84230d49465e05c9195832e028a8c9c465079146460ca829b06b20d0a8c7c48d09f146362bb8594a31700dc8655189a2ea028c02883189c7b10242038e3ca30f41bc7d1518585663f2a8c1c62d23031b0c3fb42ef85e21a52173c2e70c820bba8bfc5d1043d45f60c480c7025145ee14d8342a2f312347df51778f52201a8bac0530542028a8b9c55902de072a8b8c0d70289412e01d904aa2df06640688106858f066c18882a106850ade18882b6857f0b1c04682bea2db40543a3516b84fa0a040b790b6a2d3147c039817ca2cf17f42fa8bc2a2c7458c1b551658bda18b28b1d0d50ae145862ba8590a2bf122c25f84a2a2bb1e7c3d740fb819604fa07ac0fb000e03d28adc6650fd5456637c815688230e6420851578f561f22895c2dd0c8a1652208c46d225a44ac20843b58cce1faa1d6c3ad00160ed28aac7eb22a71b0c31a5151816e01e28a7c6910ca216aa8a6c2cb0e4e0b628a5c77d100d45263b58414a28f1ddc3d8858f0c8612828a2c51700e604dc0bd51438e661eec308513d8fd61f14309513b8e72405439a51378ef21ce289ac1c106c944ce28c9120a2571eec3b251258f46153a890c1370a19) (ReplayFast.packedGroup 6 0xc9417d40338b4e00ca2ebc5db0ca2175a905c09701120732736c5a71cd948262d3826f041d09ce13982bca40f137c263898aa40b242c2734d8b8e3e0b62698c1ff20c534be6978d4f1a56052c6a64d2f9a5e34c40a68d8a9a5f053c0a48d2ea407080c2cb5201812e02240e690bc9027011c02688131a7610946fa51ff902a412a360c6c10e6947f60218df307aa37f28fdc0431ad20f546af51f9808600fc6c483d51afd47de0218da707aa36827b0c3211ec147d62459036a3e7010c6af83cd1ab947c630b8ff8a3df010c2ff8e1ca3db0f54718490b89d2242a8f5c6170d4945a607384a892670bc47ec490ba2d2476404b80891fb219ec3488933039a242c6d251e9844e36e2499c0411b9600fc6c28003002224cc1088db9044e37a41aa91cb85c6381a8b4d1d92396010c0208013000619ec3488e191b960f3470791690761479e24584a0a3cb0b2c85d51e38e8a478615a834ea2d31804499847322d124a68f08929098225ea8f0c4bf09a624923acc75905b124ce3008932a3bf089c6f451dda2c2200e74582d88fbb200c3ee51db9aee04446ab51cba39647668ec91db12f6138449251db8996133c49451d9908a20bc263883ca39713a404d8089090a38928dec67b0d2145a610d89a6a257010c01f8e2b1b0e12bc70d4911856a244285ecd9d1ab200fc832c10f1af140ce6c1810f1ac5406e007800301ed3f0604b80891f07073419281c69efb256407388c09ecf089c6f54f65864e45a27b0c519026e05da7a7c71f05b51e863d0900c921724a441781af12153d3680a87a49e9739e41d84f458d4a147c1d74f3d813202241624f3386723cbe18e83669033216c40c4ee58a321a92768cf070e693a76425882f077a20f2499c21b126539e602180411ce315fc2ec4e6d800600441084e5f912a44923d0c7810f41396604d8089090939262458e4920364032724c0e722bd38ee812867b06aa1a4a71bd0330695270618f8314877f0db41e783be936711941e549a1884a0dec1fd499b8a0e05124c4c1eb208d25fe03a807912f30c847e0496f871219720b0c035076503ee0b080fa92c7070c23d856c92c30c9c0bc8e6b019605124a8c46107120ff24a2c90111a124163f587c50c19240e3e2879090d3047c1814823904621a44f080e7158d21a607180e914bd208e5088a9901ca2e6240cc819106e03a4411485b9206216c07388689207039407188ba91ff3a7475084af1ce123ee18e86a491f319fc35648f58cde1a0a252c39d11ea129432186470b2a3a2c16d48f58ef61dfc3da8727225523ce32282dc91df0e74475c5770b1d235e31f86412395234628e856c915b1a848324899832a45d244ac4d30be60e748a3488f8fd61dac20b48878ffe1f2a43dc61f0af2183242cc3270c3201cc140481d806201f2317c6950c5e0c8c027805310b2207430b828311ae21ce0f988638cce392242cc1170126005c82388358436370240ec117103a20d433d881c906b1814349481d903a024c31786950646045c04a804f00a620d430186170c4a0a0414182ab03e6024c00b904710b2271c4e6821b0c3e3d5242cc6730d0a1fc43fb871f0e0e418c7cb88d6906b207408b80950126015402988351ece3e0c31289c10c163e1a41ac81d022e024c00b9047106921363d587d6906b086c7a9481d822e177c40e88350d2617f42f689c6906b17f440e85ed0cf6271a40ec67f0bfa045c2ef86930c5e1a54191804f00a60b3c2fa89bd0c2e0a0c47381f30cce2082317c6950646045c02a804f00a622b440e827b05060aac30c861711de241447f85f50aee07fc2c88f451cb23ccc3d884090c161f54317481d9052045c41a88ff012a021c00c881d11f623d441d860111d612141e2890308e60ef47be483b8cf61a4a41ac005002e162410848218fd2405416c46958d2a2084414ce351211208634a81171e5e207433d86931042240c44380950126021c02a805305820abc10d8f4d1e962414312860b1e9d208647d8887012a024c0438005002e180447582c1090a23fc10782af03f611cc79e481da39201540278015000a014445c886311ea207447980f31052122c07280fd239e39b473c897f0a4613d42b1850f11f1207608b8fd88d2b045c8e489b3117220ec34a88951fb2216402a804f002a001402880f3111e208424580e501fa473c7368e7912fe148c27a85630a1e226234ac1171172472434a887310f608dc029881d01fa3b9234ac1171172472434a81231fb201440278e4d00ba0054002805301e646f42b18567108625444a28835046e03f4768484380aa013c00c8005217a10e234ac117117247244b08695046e0154028899b13121454287851112de148c24491cf10991a5600a8005108619ec34a856301e623424b0c32b1e5e22e433d8e3b0d2a15743584843859e0c0439c877912c625e44b0884310ff03948ea483b936622e441d8117115221fc72f851b1c6e258c4d04e37915222e443f82cf024638dc4e64e5f92ae017472f82371399397e02780531cbd26ce41d8f611152045c4e689b3012a021c24280531eca11cc49f51d78cee15e47dc51d38cda0cac3574f65846e3d928e8c1fb0b2d471606e84a2a36f086c3f0516b8aea198c7dc515980aa014428c850e9f930a2c3694f61822e19ec27486949e5f024c4d6c017208d2526238880490bf))) (q (q (ReplayFast.packedGroup 6 0x37cc6f883cd1bed00ce0b580330297010c079c0f11c12385c1ed8e1c81e3260470983cd1c5100ce0198fe9004b05ac01981db0132010c01f8039002235840a583c3004a38246d08d7f1abe159c0c78e1702ce111c6a08027015610347e98de505121fd4128825504923762012c0f1128200fc2a48d5d1afa367c0c784b30ace262c0b489811c1a059c0798e131a7e02ac4d180251b66169430445498a92159c80d8d4e8a930f342288545013200e44ac8cff1b46063c25981671a8a3f4c6f38549008e0a2405486da8787052c0b58033008637cc6f88d9d079a159c6fb414b9ac215140b5803303b6010c0c383c31a0e35646f98df108a20f346fb85611a12052c69d897502e2375a0a5c6d10136022401c800f008e029c01386db05220a2c2408def1ba610140308147029635ae8cf8d8c9a13010c6f9803f1af212cc22885488787010c1e1901b1abd25d62ed86a4889b026c04c8089008600e40088481080a186420e82491c2a3764226828b0fea09541608de48bb7026c044843109010f0e0ed8523034a00cc0b580f112ea176c01f901b1aba352c1e884b31ad203cc1e140f1801e000c2b0851d01e2256267fc03f1afa0f346c1498187aa48524bac16b006625040ed85db0d4925668f98d629283003c00180f719fd0f0e34f83c30ad903ce00780030cd21a3c6b48e1312b203cc1ce83970a3a260485689408fa300fc6818d7d079a0f446c18d890ac21a3c68445db807e25d43e88d4b1b12375c34785da92eb0f4480d8d5c8fa312cc04c801112ea47a49068d691a92375c3e88d6b064237ac1239206a41b1a8c34e86a100060044347820b1ff20bca8f4c003002209dc105497589661a844ba86a11ad236ec2d88d6b1122230410189809ac3010480d8d529a130f0c352498b82d21a924bac68f24190f0e04d808907851f962b38e588eaf15fc2d44531896620f20b5c01300060ebc007800301ee05aa1f3c03f030e063c6b743738e9a0d220b5c1db06e625d468490b902d612cc0c7854508a2010401c8d631aa635a420c85b91ac21f943ab879b0a6105ae0ed8373006605ac4ba90b909660e3425e85df0d1e0f9c3ae87f70d12262a85cc03f1a9534264ba8d089acf0d6c79e4d0981360224909497586e605ac1ea8d691a12169c6a880411aa600fc6a5822705c6355c4ba8d5a9a130dcc0b583d51ad242e4019497586aa3cf21b9d01b06e524a639382de9223143c27a89748a931d04298416ba036356207ccdf3079e37c2019c0330026003c001816b0a3614741d7854901f235922a4c00f000603e40218d5f079e35720b5c16b23b235920b5c03302d6026c044920f08fd05ae01981db242e24440b58549122205ac9168929095625620b5c097011205ac0e34911801e000c28e80f08067076c0208011245e244490b8d092456359c6f48e251b960f34707803323d1359e291856923b134260218523007e385c70c8d7f0a8e12b42b4897a92233964488922f03b6148c04d80990112010c01f8003002248cc6848d0f1bd238646c284b3090248d430c8431112209246b38d46a46b343c3524d0983b624449178d089bc70f5c1ee8e089a13148c919809b01320224021803f000600442408d091a1a37946bf84ad0d4a186421888910492359c6a04d098112026c2408523246612ac1e792351a12378c04c800300221a9430c84311122092469f8d67a14a359a91acd4d19fa1a92919c1690ad5244691781db0a46010c01f8d571abe356467f8d4b1aca12cc1e78d5d19fa244404d8089090a48c6352835d0ad548be04c80890086406c90b8d5f19fe35941e78d5d21c633f47fc82c0a42f010c90b8d5ea457010c3ed922b07a638a2916c03f1b4a38946c2854b096625ea2a4c523008600fc6d08e190a9235fc256897aa457010c3ed8e2c9ad7003c0018d6aa4530b7c913ce8b0b2d1f4613687d099fb026c0448cfca44b0acc48c4169801e000c0b480f0a447004c001851b075d48860218df31bf20f4c6fb521f9b26486618f813ea40f377412a8890a3f738741e78e129a13010c6878d0d079e342283fc2271bc9375e007800301e135ae19380f89acf095412c8daa9a9b004c001866b076133f621584809347111401c89a31bae012c14586d30d96182404d80890026000c30a86170b4a01e41fe8db31a7e382c12b840900c5268e04c80110492185c30449a19c3e102c6a241dba036076a40ac01300060ec430a83ae8787120430a860886eb190416d41db83b60dce0218d5e85f3004c00183ae8527130441b41db9ace481c0ed890b23b213bc6b241db807e352c6ac809b007248646a78183243a35942ad8d6323e647ec22283d5015e1a3c14982f903b6011c02680491a5635846a6850913410be60208d530132022414882891ab641fc6ab41db83060214380818301fa0be41a281b483b3076c0ec86be852701046a9803f1a9633f401c881513160a4c17189a31ad50a4e2de82930dae1d541e1837506e60b9417086830d7e1fba90ec113243712bc41e52198aba157c90bcd6507a6358a4d1c6ab1ab5166e1c685730b36163c4d15213890a358a903c5451216481c90942318e461c1c118521587a23832909c90b08e6026c044848509de3892908c57f0b55483e00780030a3e03e27b3cf671b991d7e3af87f8a41b1824303857f0b5d1fb602487ec8bb7) (ReplayFast.packedGroup 6 0x2240878da500c6383c1e68e2502da07342af8e2b09663df20b6c37f1cb1018e012810f1b4a343c04b80890026000c03181c71f8220547a24063804a010c0878da51a1e488c031835d06a1018e9118033004a010c0878da500c6389404b8089038a05b440a923482db051c22280c10132025c01c801102da057c19383211a8e365412380ab0312376c82283431c0d018e687809701120f9467e8e211cb2488c2af8fd11c5648c425981c502be24446ca4043804a010c03181d3022237e20e9c03f1af1018e01f8d79004a037402190bd0066074c03184b31bf6157490241d3804a037402190bd006637c41e687e51bed018e0318043004a341c06e90bd0066025c04487e51bee11140e99201038a488c2ae8dfb031e0be4202881306a2051c0208dc1013200e4008816d064e0c8469d8247015601840ed8dd283a7010402180251b82037485e87e51bee0a2c6d781d300c6004c00182e504320eba172c043004a037485e81c110de038c46042198086009420288130182037485e8033012e022401c81c7028e147c10c8435084634ec6fa80ab00c20dc4367428b9cda47f210cc043004a341c06e90bd03033f0435240638086009468380dd217a0224011802b005234ec6f88daf09623ffc0c040438066009401f8003002235e406084ab1bee0f3422291fd1be2010c0c784b305ca377c0318023005234ec9048dae80c713bc2028447004a00fc6bc80c1095637dc0198445079a37c4021818f09660b946ef828b0dc21b3410c91fd008237046838099011200e440a8e6d1b5e074c35b83711bea1084212835f1a7602ac821806289df12ac6fb8033079a0be46f84447806612ac6fb83cd1be2204c20282f885cb00fc6bc80411b820a2405891fe8087086401984ab1bee0f346f891fd07aa488425e8dfb0aba11cc48589af1bf600fc6bc80411b82010c17182e51bde1a0c3f886ab0d521ec46ff85bd134e166c2ee428b843200cc2558df7079a37c48fe83d5244212f4012803f1af203040208dc100860b8c6f784471bf61574239890b135e1aac3548dff0b7a269c2ee859b0f6a1fdc1728682843312ac6fb8033088a009401f8d790182026404b8089007236744088183015e11cc422828b0dc6040c2598dfb0432021438081b3028e052487f8d8c8433010410c8dc0851700fc6bc81830082370401c800f0dfe1b5c0d982910516051c0a48def1ad6374a255c09b0112121427780330ace157c6fc8dfb095620f2277c03f1af200cc6ce921d107a37e4259855b1bf512d604d8089215112c6009800308660eba226ccfd1a9a026c04c808921c6120416084291ff1106620c8480888f063c259810287cb004c0018419075d0f8e04b8089000607140e3807500ee158c21a8ff886ff070440c436f86c23cf2170c0970112147c1bf42bd812e022490581c50ac609ce0b686a483032024352416b812e0224007800302c6486403a4169800641520a5c35b057900ce02180250132022401f8d0d1be635fc060816902d638640a58da1021e060c08186e30dfe00cc1708e170ac2060405380ad1a8237944ba85db06b609ca0c0c5610a8a010c01f8d7f0306043c68681b30302053c4ba8d4085c31514021803f1afe060c060810f02061b8c37f8d0d012e022400180af036606040a3814f029235046c9807700ea44147ed414b8296482c021803f1afe0d5c1b78e008297010c0b58e190ace00fc6bf855d1c36063c0a582e10617070417d42e18082010c6e3803f1afe025c04481c506ae0f8a0b5c043007e35fc088883c82d30094021803f1afe01046e38df3006605ac70b81691c32044426083d91c12488c2b882e106160f8e1718e0086df01041718dc681df008c0a680ee86170d740218099012e0c2c6c983430d42010c01f8d7f01823434044800305fa0c7c4bf8d41004605348be80ef0dba1bb2185c097001e057c185813e85c3488c0218d0d06a105a6021803f1afe03f40b4414b8086385c2ae8e1b088e158c0208dc71a1a026404b80890072004c00180110d1e052c40a83af0d4a10141ae81c5028e05b419083271a82091c0238023015601846ec81db9f921b2a0b4c4bd008605ac70b8033007e35fc6f980130006076c2ae8e1b031e12d4258844702d21a3c3468e1d02960ec473c85eb109505a60b4885083b30d7417d4169902205a40218e17004a00fc6bf80c10082371c6858df3013200e401583db0d063f4c3f78de503b20a2405886d70d720b841b786be83b7010c0b58e17006615146f980251b4202bc0c081da878711b441841db8086343427681db0d1e146c0a58351902a1a920c0c043007e35fc0c180411b8e026404b83c303661bf437582e31c020d441a182fd061606046c943c38086053c6a080970112010c0078003028e052490f80748527053c867416b82d647ba0edc8370086004c0018831075e0e5c704416b804a010c01f8d7f006605ac6d0810f03b60a4c70c41db8bbe009402184691be612f41f2875d0fee1a24021855b1c361a3c044809b0902146c01f8d7f030601046e38d0d05c638048758de5015a076c4ba86a51a82008c22641db8132025c1a88343244a0c7c452416b808600fc6bf855f0ace386c2568e188067010c0198df282d317ec341875f07c500ce02191d91c3213bc34791ee804b026c0448025090a05ac021803302cf)) (q (ReplayFast.packedGroup 6 0x190c47c83bf0a461fac7df876b132644c429b89a4877f23e429186170fd63efc3b58897226214dc44d43a78c0217542e982a508c642c481f85ac86ff199c4da436d8cce01340259143009a011c0258fad04c218a43f5876b08250b86333804d008e012c1b686170c2a253c44589b50c2221ec309861d0cbe191433f86af05c20dbe7d6826085c30cac159890d234e0b821b6c36d0cce011c025894b0c3222744db8fad04c20acc48989b500920134025861110f6184c30e865f0c8a1ccc33f905b0d5e0c1c19c88fc86db0dfc1b7861906da253a1bfc04b008e080c131871b0cce1a621b7c8a106db44b41afc5770f921eac17c435181ce475217cc1ff1ce90b8619c88ec84bf097c17088b5009a011c30b8619119e237420888b685c30abc441425f91ba0d7c3e7871b05c2097c32f42e186be092c3ea861f22c9097e1af87c90f56097c44186170c32233c45b85770bea0d442c7425f85f22394023804b05c2097c41d81fb0c02233a1afc2f911ca013443d912d0cbe233c300861710760b844414351873e22f217cc8dd05f21f243f988cb0ce2230a17cc04d008e012c8968613119e18f430b88cb05f2220a170c04d008e012c17088e504c21c5438887f30f76232c31e861285f31fc4389826085cb0ce435742e184a2011c02582f105c21f3c38d826085c31a6c024804d0096184443d912d0c26187432f88cf0ae6180433e88f91c761abc2ea81a306720cec058904703d63c6400d899a857b179c0fd916085270a64111428b8036001c1084289862a0c6c18f90108433077c11041dba24e1a1a0ecc6590bb1074e23082a30c49072e1cf918c836b130c24584ba830738a47fb8e2c83032dfc62980e9156d05ae2ff85fd18f905a6426862c829703644cd410389aa44e2058c1e7090d026604c8a8703fe2a2a04cc1f903f62a6204bc0971836130c61a4097897e1324611403f806201d2013c3d9081a009c055844506da00fc1df87530eaa1d443b983a709ae11da01fc3d9081a009c05584c509960e9c3b884768073131426584d1198100ce1658fb88047008c01c8033007e01046c28d7307a60f3c1eb8d831afa36242268d771cda02261138d708087147c0be4023807200fc6808023097a010c0198e591b060f548fc84730d1e26bc012d06f0d11008e04b855b0ace00fc01c8043006600946818d6f1b0e0f9c05881010112008c696408988a200fc0448003096a468c0b58d7d080a107c6b6836d1b02030c0a484f507e61d840954023807e00e404b8d030066010c05881010ace156c6c383e71ade15842a280250046029c0a7809904a20c9c42d90cc813300e401f80411ae6340c0218099011205a46b88227029635da058c6a119fa1f4204bc03f0072360c021803319fe47e49118d4d007e20547368d71012e359c6bb4097807e0104031c2271ae500e601c8063004a010c0198097021e02c427640f182ba01da058c68f01e211a43f280b107a2367a04bc063240a00e403180430066025c428868f01e220f42ad84b31c220f44718409780c61a04276403980c6010c835803880c3123425040398072018c0218033004a025c030801300060ec40818e790d1a13b2081c0410162040c2dc8dc90fca3662081c96901ce234a058ce290fca369a04bc025021e018603180430066004c00180610d1a3d2c74e406189da018a01cc0250072043c1e180250072043c239884524462044057818300660f546a68041080a025c0308d491b9a10d4081810f051202c2081c03307aa34440208dcd004a043c0218deb06b620ac1718fca812f008c149406180c641ac021403980c6010c01c8061012e3fa48fb4097812e022400980032416071c7e083af06c2353402080030022147c35284350c3234d469c90a50205018601c803307aa353403180432446018417c81811a920f8c21a81c1057906066a6868f0302168c30441818d1e07643524061a0d647da01cc03300c60094021802320d6353440a801300ae06d400183af0842060420280ab008e0f542228099012e02240208039002247dc6e6855d233247b41ae818f038a051c193832100c2091c3658fc91bb90606278868f030247da0dac8150026000c1d78469012e02240da8fe30a3e13c40e3868f23ed06d60098003075e205421e40b1815e060c060803901620ad40da416da2ee1552081c2271a6504062b086a481631bfc37d86e30da60eec08140ad893a197204dc7a90aa9018e01280630066044490d40638066018c04d83bb1079026e0318025016220446d280411b96010c01982e31c0e026c0198e25079a11cc7078845244615c204dc1830082372c060809b011200e48758de9051202b4042904b0e0212cc89584850132025c04485450366051c0a490ff1b2902c6019816d1c4a0f3470780b1244601046e582e31c0e15a435581cb020237a20e5c36f008504063148e2e8163010c019816d0516009406080631c4a11140e983cd1c1e026c04c8097011200e40e5814703b6086470380b106860bf4080808520961bbc259912b22fa3f7c09b8d94820305b4712810108e625ea145c0411b9602641448fd31bd102c6687847508de02ac05889471a8e37a417084351acd086602082e31b95076e02380491a8e05746ca41d38082372c1ab91ca82db018c019809b011212142af85311c55018e0198025012e) (ReplayFast.packedGroup 6 0x2d5a681c3ed1a053446688843ea3ff0a5c12451fd833a46ba8fcc3392033406418b91f785461aba8f9c313202219728f7c3390d6147b6399878b1f4d47a61bd83fca3b3199c64f91d918ed340e2928d031f3922662708898a3bb06f41b351d98fd60fb43b591cf88da103a8e5c1f905b147062ec85d5237311941e251b587be103a8d7c09d034640628d1c1f31bdd467e08f84fc916b22d438a519d865606941a64e6d9cda028a8ccc34f22ff03740d28176a2fb080c80a8deea2ef07e46f751738cd618544bc516589be45363398d48a28b43fc0ac513d8c3a18b2898d015225703a474044ab8bbe16b2212c519089a12ac30a842484ff09fc1a7512784b20b7a892c1a91091448638f8782a2371e143c74fd38be217ec63d4751863a1d447e94ce998622d2467482b3040647926c5cfb30fe219146c546418c82200a882c2031bcd43fe333889ea1d707e47cb50e39c562d2a479d01511e5178e3e487f30bc5433e18c831505420922866c46b0a9d0f9616580e307ca055a85ec6671bcd42a632a85d8a14b124c598506f892632c2835cf9d172541560ff91e49e6b3cd4475504b873a23bc79acf350f6d411624690438916334281dc51f2075408e3328766a0373fc44755005873e0e74624500381ce128a2c5c58b1f713ffe1cf8e789fef411c2ec4fe9806e0ec2243c48d1cf111be1018d40849b1a7c237824d08c2121a7edc23522213f4e19c83c29f933c242544d6b81d235ac8c64fc182760d042868fad8ca61ac22e2c21b0b893e963cf87ee9efb069443c4f4b859619dc35f4f458b6216ac1d5911a9e7b3a2c16f4899835e05b2212c3210a2e04f41fb8137089a143432b865b200a0c542d782a1084a0eac12481791cda004444c4f038e9a41da41ec83d22bd3a7626184d918b939e633291ae9cb3199472c88069ceb039c4eb4deb864204dc6f54e6d80d63c0a72cc77d06a1394e78483509c7706941a74e318356069c5074e2f8cf61ab22f1c66f0bc538ae1018def85960b62375c39f0cca201c3f486eb0eda1eac20a82570395113628c8321089925be1c3896e925324a434c44b1863a21ba255c4ab0962104419081371e0537ae286864d0d49379e8a686989baf11840514dd38ca61432255c01b003a12aa6d9c02f00ed367e2648ac09b0f3a2c16e4d6b8f6e1ee4393877d1ad60b726c0c2ab04f925a622a856891af235c4b44d7d897e32426b5c647094d04f624d813d0a19359e32a84ee9ac311541fe4d4d80ae0a122f1c5e30d09352633391229a8b452c25443c387861ac2567c4c3159d35062bb8d3b9fe21642482c577120934d607491129a5b409c8af4d11880611542204d0f8be217cc6414d0d864621ba684c6610cc62f0a49dc02312751b8633886e09a0f0a5c1274d038f1a4492680c11f225d33fe00e800b01ed33f600d81449533047c0bc4a8b89161efa4eac473135f17fc31549a781ce0b6a4d2c7bb0fa5268e1c48402933702ec0bc498b88d218aa4c3d02f2181260633391b892ff1df43db497b88c20a8c4bd447788ee18dc31c8613120613f223bc733227a1e2c23b41ef83de07842d5497b849e007c20141db8cde076c43d49758986136463148f589aa130c66b41998bd223d2068c19901a205024b4c6870fe21c7c3bb86fa92c33e7480f915e8ea30ce43a8495989862ea24a5c5f100490dd63b387e90fe240541ba8684928f190c89e49418c0215fc45b493783560562489c89f02b124462ba85e123811d5e3008756921b452c253490b88e605b2476c24b11bb1f5431548d38d1e3672418c677106123062bb82f8916f19f42e948b5a02a0b7a459c0fd20451bf626b86fc8fb71d842608ba283071f6c0c148a5891a443c80f84a0914303a407389d48f3b1e74342489d8016084244dc64b0d49225e2f88fb291170aec142486f8cd21a9242dc27f06992146897902f20c5212e1de85be908b0e748044843878a177241ec77f0e4e3a0241bc0e90d3244f4393864505b520c63df87c8905719843328b9e9033064405148158fd24054740481383fe17d47f94811804622ca404c2b522a91f962548f0705bd1f4601189208ee7198c37547718be623ba3b4c4d3097e30023b0c4d3097e2de23afc1af13a11d560f3829f049d1d4635986b10cfe074a389c08d0116093c00d813e8e0319ec35846ff89a6135425f8c648dfb134c25f8a3c8df7128c32382da8dd715dc89e46e38cca03a472946e18992448a36ec4d509ae285a369c1ab02d91b461ce88b28d9f17848ee46cb8a3a2582144c659051106d633881b481df030c07746898a36210a2f3c19722e5176e14d919c8b37122c8e7428d8642451211ec28d047911d628c847483d307a411045498bc24582298c2a722fd13be18e9002829706740a544b5833a3e92208c411096201e2126c3ff07fa007c1c39121049912c6004800b0957092405083fc890f1a7c35686b30ca60c4428644778c8613f223ac1370a1d11be350869f089b04dc223c50d0cb60c62211c049009644ba208c08d011e092400f83fc87cf119c15180a287cb405c16d43e388e2153a1ebc4610d590f0e32a8312877f1acc1b3861d23690b86170825e86db080c13142e186da0b844b68937009a011c236839708261da43bc9009130d0dfe0e088d086db0b841b68667009a012c1bf912d0c2221ec309861d0cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x446c7ce4c9d835e2cb6781869896230abc3164b0f8f16047c9244b0585661f62534c2b31c9d24ae3c584f88e0b130426d8a688d2f131c2708a58888f13a434b442586421c148b98447026e1464212892b219e487c00490c29257146409b83210cb60b54288845f07fa002c07b924a888f111c382832123f91da63c7877900c11c160778b4f125603bc8b98b0f0c02177c3338b110ece1c14582847108221da45ff84c7182d2c4649580ef22e618042ef8667165a2c42587c0ef22e624ac5878c109937148c609c32b0e013046178883a968f492c018817a9657124c292900c961f177c300866716221d9c3ea8b0f165630bc4ea8c0296572cac238862b1f42187c5a34b0f8cce1ccc3dd87670e0a2cb458283ed08e221ec8aa82af161d2c165828c1103f20abc7cb4b2d8ece1f5464d8b2b965a2c544ea8b2a965b0acc7d0862d08e6187c6234b118cce2cb46098b1108e248da596c7670faa2cb464dc47110112cb659692071891319e1cb8e7893ab187c4ea4c278036007c24e492b81de0c844958c1b89be04dc8fe492b81de24ac5a7c4e9237926760738e52927b199c247492ba2e6199c2ef8601127a1d9c382899d12561d9c3ea91550c5a11b430f8c72933b2ca44ce90eb19352c2e3cf87d2933b0abc594493d969e3274157893c928f0ab4316493d8bbe45542368c7492570abc15a8b0a8ff7039c81640efa2e603bc223882b0ff62e445cf8bbd08e21b7420847fb888e20ac3fd92390dc22e4a3fdc447172e20ac3cc444781de04dc190844709bf0ce48fc44478cce45cc0778321026e146426f892b127a111c60a8c2908e212fc2084447a2e60c84077813709be24ac28c8667127a1fec23887670e8a104425f8b4305660b2c1a7917f205910463b387a3026e1464190816d0a9e06942918179088e104428747fb8cce1fec597493d8cce2cec3fd8c229257137c33380ef026e14641908b510ff630d2343c45f07f9137e077868709be24aa49cc0dd02ed24ae33381370a320c848a684c9182e1fec5984687864203bc28c81370cce19cc3438d490986309c59f87fb85960acc3b3902d0e8a4662343c32101de04dc28c8673166a306c65482b3059648f43438e430ff603743a68e3b02ed249e1cb9008884b04dc28c84250a1d23d6291854e918b2e1c1f688070f2641aa36fc61d0d5903b616886df01d91e6635d8ba28e1b039c46241d583aa1ae438690788edb07848ff46ed8afe16b235dc6711a39151e29186b08a53102431844ab8a461ab2247c7e9202a45da1cdc1af069d063606186ba81df45cc07791af0736123c5c88b85173e2ed45e4848d07da0632248c4f7243613f2247c0ef235e20ac8c3439ba35e2e345be8bbd172e0e6c5d640efa2e603ba1c8c48d07da134c0c6c39708d6128420781298ed61dea077c2fd028e03bc0c6866709be1d9c40386990f461db43be8727025231bc677899d133e2d2c64b84d3072e11ac73c84a9201205b42a7840f091e1244075818707d614cc2a387988253199c34c8727100e1e4c3be8147095600e4246866705fa128c24380e101d60e5c1c8893d12722c946418fbf1f4e14a409486ed0a8f1ae40fb8dee8957123433386990e4e1d9c3ea87a3165e329462584d30596121c8eb838d194619fc2bf8f950a9e148c8f78c151bde3e840f984aa89bf199c91c439b872e19cc88b418da3b2199c34c8727100e1e4c8a684d911ea310c6338b1d124e24ac1f682cb0ce61234887902d05b23efc7dc80c301d607dc0c6857b0d750e3e29191ee81df448c33388070eda137c65c8c59199225c459d897319160b2c23583ed081e104c1cd838f0a8e138433386990e4e40b416c81f704ae11dc06186df01dd151e65c8667100e322c66483ed0eda104c02b82cb0d321c9c0b681a51bde40b412b80dd08ee047c0b944dfa36a137c8b28c4e89bf199c3b387f10e661eec34c8727100e1e4c3b6914d09be2c5c62b82cb0ce60fb416c868503e6177c2a3838d0b5a15fc43d92408a8f0fb420784150a8e095c4a384f6a36b459461e51238cce321c6608c51196632fc33983ed2246201c3b3876d0fe246d43425117a22e018235dc1290dde1aea8dac3dd236949367dd918ea49705dc0bd80b300f1476664f8c7719ea0e5c8ec5249891a3e9a923c009003e0eba922c6070b51490e1d485aea483315426f8cbca47f147c30a800b00e20eac6885237855e4552919c2af04b9488632c8583219d4856673848d198146be8d78b8524662ef28d7d2210dba137c5bb4e9d812246ba37fc48b1cf10916906831283e300440f88245014500e674e86ff242a299401c8cb09d3b48fc74e9236a47f32a491eccc1099a314291dc051002e433a91cc4d5230d48de63b84c119b148d6238847316e948ce2638baaa3fb19ec19c91ef204a119c2a1809123f948be1ff922d88be1184717489988e2226290dc11f243548ae2bc861f0c1d48962658b78a447131c5055221941e13445d1521f8642433c0bb817b001206f403c40258cc2009290ec315062e014c906521b8a46359a90cc2cb2059485e0288053062d485627184c909be28f2909c321241a0084907c133219d47668ec8ce6a41b0b4c16a8020a4170144027817aa3f30c5c18a80530caa47e26b3cd6723dd482619c8364a05b199c816520788e63e82902c17702f602cc0e652018566) (ReplayFast.packedGroup 6 0x124c3ac8b96818b025c08180ed09aa453426a832109be04dc08f83390cc619cc0628ba9174215dc24689a90f1a092c3f184f90592148c18986b3046a187430740c589aa44545d985770916135419c86630642231c4648fa30fe21ddc12587e322be128416482d1018a0e7c1ca83a50626000411a87630c1e184c22783f281db040c04b832109be04dc08f86631836051c07680ff220a2d0a07fc48b0cc6499c2bb920519dd03b63318bab176a23944708bc90dba122c292907d0aee19e493e876922361e3c1ca83a501fe1de43df80ed22bd040e04b832109be04dc08f86630206132433186e10cc6441459844c9972a2e4c264907d0f1e1fcc7d141038642137c60d92851961025e04b8c1b02061bac3cc86630fd21aec80a8e2b167d1e6604b8c1b02061bac33187988dd7198c60d8cf516a22ef42fa846e8b1b122c2bb866324cd040e65f8cc1166a2e5c7d98ca8812f025c331810309aa252a081c0970cc6306c19081030dd61fa480a87ab0b1a12fc66f8b430406463424f82de8b1b198c60d83210dd61fa480a90e31272121c2c68dee9273198c3f4901521c612346f7925f04062d0a375c66315f22eac5da86dd1792201c29286eb0efa1e4c424918f1722457c0d2811f0a3e24e2081c103012e306c190813718522a2c5ab92010596080c8f2928105b12a2e60d80971852198c2bb87e9202a37bc1018a8b168530a63318bab0dba2f2433c848b0aee39e47dc839f059239b45c84103812e30a42f88673020530a604b8663183630a461d8b7309164a1e2bb9266812f306c04b928b250d3ece10185770be219c47d9528b8cc64a242648b93195e2cc42f8846ea513198c4a54e6d826e39b2943c663064232c459d8b9f04064a141599282a50b047c09b920519714a0e8f28def25030cac39183170e2e08d412e40979846305c5b38b071842025c33882031f6317c43418fb11b6149fe3318fbaa4fb19e407e927ca4f319e493c527d8a4a446a93dc92b0e3949e607e911aa4ef47740514c43873e310a93ac20324e9446e88d84f898870e746215275859615dc245926c9f2f1ee43848f969fbb3f743d7512185b6448425c479b825e49a2296c0850f3614b246ec66311ba24120b4c5f5056a05a46d852738f721ec43a687d524e30d24727862c8eb3080c1658758a41f0c8400d920ea4df0f3425d526d8cf21d62935c6bf0f5e36c2934c70123fa150a933d25f0fd149962ef8c109df303f426783bd1df1498e3c184b8934f0b2c4d35261897e1bfa92fc2cb0cf21efa545c2cb0cf22a2a7ccc11f02ed397e2698e5e8dd70fb43754f0388e205b23efcf030fbd23761f482b30cc61a6438d826500ae3e643f587b5231a182c1c688dd14d13ca63478f28a4bb15dc30748b5840622d4131525b83fe494a92cc2b306dd306e1908c1b2471495e51f8f09189d495639587d505d6393c31552539bde3a2c6d8525187de0fc4086524f8406492e4018db0a127424c31a4fa185663e841c88348909b213431a5241856646143b3832b0faa44f689e90249cbf11cc72f409b835e026a46ec4690871225644a88dc8f4f0b4c18687a6a47b0a8c81251bf8fd615dc8df52398cf613a4177522181ce28c290fc523098e0694424521b8e3e1b9a902cfbb20f947fe2bc86770c3e170610d85c0a3fb409423387009cdb147c8fc83212476433c18c83150012004400d82a1068239b28fcc53f07ee143a88dd11b0971476622f8542a36b11844b78402a333443c8c3c9030c1945fe253897f11d5208610188208ed31da48c751658bca45828a4c3ed081d43ae591910517053f6e1ce84869e13039c90c48a587da0e7c03088a50ef6047c3e28fdb06311b3e0ff82cb0d9d39be1cf86fe9a53198c2374d238a4a15425c5d0cf0632006c00f849d23492d963318d4095d30e7c03088f592fe165a0e5c6651fe2072a3f2c39f1e691e9e81282a3049118ce15786328f4b039c7844749a2921e42263c17721e605e225bc0e70fc91096153898888230b2c73742c38b5200dc10540ef884a23d45cb88f50586109407783210a3204dc910866b09be2d9c5c991730d4a19e43a485230822131c5bb4411970e11c457582b30822153c31c87a50f4e1e1436184b71f4218c41db85df0b6a187445b8b9a8d2f1a5c62684cb147523d621288f515d21f6c5be4ae991ea0c841618519084a199409b866b09be2e8c8b986a509161d242a088070efa128c06e92048e0b1c1462e84c5148123d68b982c3084a1d8419085190cd61a943a485230cca146409b8321100e1044424877d034a05dc06e915f08e22e223a4c519026e093428742c3a2e60b0a1c8c6c30e910b0e212832101de0b0c5dd8bad171a2e5c246866523fa0e42462c4db16f90e465788b6d056643aa161d1fd05862e3c57b8b9d16e211c415986650ece455453487a30bbe18748de8e2f097a23d2161d22f07222e545b38aeb170e0acc1f68471118a34a46918f2d017a028416143918cf619941c88b8b15de2dac2388a690c3a187c8128e2f17620e9e2bf83a6872319941c88b6515d232745034391891a1994238839116c62b9c5348fbf224718742918e2e9d0b02841518e84a22f119c2a150eb8ece3efc3a2852318260d22861c0d50211394e1598e528f431e842a7506b88e63892806c67f0d5d394e5348fcb1c9f187419590249c77)) (q (ReplayFast.packedGroup 6 0x80c71591e50e460cac361913c8207025c19082d505a6196432a810303821b5c18782d186ca0d9c10e851d204a47f414e8625058201ac23d8e6b0ae203dc347800b2381040e08180970592196c3e9858d091a0b442ca848d0aee198c24387e9073a497c58c45958b2a2b9a168c2d1091a15dc3318fdb21122de22c6c5770cc6163459e87e71635163642582030b1a494c2f98c5a909715dc3318ba116f61f9e24586791fd61dc23e9c5372265040e16488a50aee198c0818b330c822cc457586790d7e1ebc17c47698c3e212a081c10311751d0e5c98b670566124c33c86bf0e861f4c93841038fce1da40818203056617cc9398db0820715dc0818c4c8fcf15dc3318b9316ce2ddc50482b3092619e42f980fd0fce1f8c93992550f1249bc47548bb972a080c92985f3189d040e24981028ed3305c5ff84930be61da2452c0970642147443786550cb604dc8998511084e05e4177c55d05dd22463318e79073a43aa440c1fb02d1200e5a58bb518de080c165839d03ed1e660fd8aea8ed319e43684759864204bc74e46eb92561cca36fc48b0cf203f493c84b9023e1e0c0bb877723891b5e04b81c10642147426346d18aee198c10182cb24d51aee5bc8f0914791ae624992788d37069413f4595873a17cc79a4071864219a433d86bb067e01c432e45878aee040a2bec321068204bc18a41038cc6040a264c39d189511be1ce85f923a107c61cf81f081ff3ba43478ef680e304bc334824d064248ec04b86df00e2161c00483b10af903b607f832108de098c0768b3b16ae229459740ed88de03fc13186e10cc60c842ca857709921a643f487270d362294076469b8dc2497c658459599923ffc65244c988de03fc1318321173e22945c8446f81fe09341318cb919a239bc64b42638642025c28e861b10dd07c61ce8c4081ff09340f880ff0cf61ae43708262852f070419c82f706c9098e33d866d0cc6098c5ab85770065098e331910483c30cfc18982a30d6503fe1268097241e0c8491d81e103e203fc14b826316762d0c72c89fe84c7198c399878b0fd61c5c3da86e1049a025c90783212476080c131811f025e13e427e852307d21ac4356833f0c3a11bc34d84c91276123a264c51d11a2057421e446f825e1474009865d0ae616541c684c91392237448c4263849a025c190923b062a433c18c901317160cfc1a08011046a45d434d848f04c614ec02b86ad08c23f8a14bc24d012e483c190923b0cc619a45c580130cba15cc14b864108de499c448446f8642025c334923b241e09345c580130cba15cc09786bb067e0a5c32086df00e2161c004846e8c831234852446f823e198c399878b09fa0fa41d884c8852f198c10187eb0f6a49942c840ff83e2093433180ff049a025c90783212476198c3348b8b00261aec32e832b0ae633a414b8b33167a0b2c33c9096852f198c23785f324ad07c61268097241e0c8491d86410da207860e084df067247bc1b3812f06261abc29d80b1052e40441248011003e07840f8848f093a100c03586bb0d363f8a320c67b0cfe2f2457c8641178d1b4636b8097064248ec331851d0da22e7c57c88e30dc22dcc403877d0f261d9c24384a30e8a0e3406e82b30dd6047c097910f09f20fa429184c9067e1ac2375c321062a46740bb46d1849a025c9078321247619a45c5811f025e004c35d865d067e15cc3688af715d6220424686df00e22bd42f0861f1e6a1d648cc46d18642025c334923b241e09345c580130d760cfc195865d0da21baa3acc38d07d21322368c8bb0da2121a375c12f0642025c334824d2476198c36f8071230a2dc43208b6e80e3025c097848f0642161490980710dd614ec48089a3008600d426446eb8d5a234431089008dc3123483746df86fa0e2426446d7849a2e845ca848b1cf20e745bd46bba3e61aba35cc67b0cfe33bc5a58ced0c83178430f80c48afb13249168402802704bc1908653093a004c1be8387099214ae19f91f70625132628e848f0872057403588d10a76028a247c47b08f2028a126c097064248ec28e81370a6e0c548678fc108ea37ac19f8011049a404c8fc80a2874b240c7d343958cc21b82198c0dd24310b463318820856319042c841f7900646320d8c5230dbd040e10182cb24d903be02b841481c30abc1194097812e03bc08180e11976198435d8cd28207038407780971da62e64330848f166d038604b8c1b01de0c846788cc50cca038426f811f026e33ac7dd907d19b503860778c1b178633c45a98cf90cca0ac4675848d02061d9c3a287e9202a201c3c98c37137626e44de82cb1bde475c816820103ee33dc070867f056646141a78331066606c4168811f24a2443a168c3212031040e0818c36856319943b38745100e1ea43be87e9186e26ec4dc8321026e146466d84bf0916457c92f80dd01d603842bd857d02ee1ae40d2834b0aa20d3c19883330a560ac436b41038656461207fcfef21c503b67158b90818b198c3b387331a821f543dd862d04a6497204bc0ed0642025c26f8137018a198c07f86730206335c5d18ccb0aee0b2c8304103812e031419084df026e03b407f84c3229a03b404b832109be04dc06280ff098619cc5dd8af103f63ec207fc663183633d466c8bbd242a4a1a076c321012e137c09b80c50cc6306c65f8cc1166a32a465985770ce6) (ReplayFast.packedGroup 6 0x3d3a4b4c53512d2142a6c5d01702a50ac66c5863d0561362e6c58684842700dc10950598cae143428883890d0d413618e831706ce06447dd42018402418a476c8ed0c19408681084f8982746f425e876710921d142918c1306951d8e33191be8db712fc3e5812923cd1b56120809687e7064402880bb209909ce0c8813e82df05bc139406586e2112c01e804d03121b6c36a876320b21b341f990790246019288ec619057d446e0f58220a22b0d4c352510b88e21c8244ac47311291d6e3bb875a9e0f1cd4783915e8a8f0cac2a35105826e196c18a51038caa194c09b913306424472875c13706420c52492c02312491d463a8850a87830b34181400187820002174c2cf05d1438e8c08684a19f043c6d346bf859a1afa362c6c50d054296167832d05d1200e039880291bb146446e50978a2e47e22f3c0b30bcd04d628c81349997185c6654d098cce3422019c667006510ee3318848874f19f41d3443988761a7c21c50898ece1fa43a29015224e0d3a6a2c6651a8941be15d82b9014539be28a8e6e8f4b0d4416687a4a0cb0ce41b382bb09bd418633d86ad05521c02821d007109526be493877b0d8626ba80cc62b2302404e33884d10d05404633f86230d5d3ffe33290309feb440c3594feb81d21cd27f0c035075d3f6e29e856c9f7702ec82e4fb382a6405c39a4fb18d5e0a8c295831701ae050279ac1c31d25245648a8684869b0acc1a64e4381c6390a77bc48d01ca128c81381529da70d8c74ec29d232d3a4e19e833b01453a3619d86af053a22b2737c5370ad939b618e92089bd706ac2a84d9d850a0a0c15c824e911701a44454d4180a201542884a319c1e28c47164d258b6216ac2c083ae9a3b043c6bb4cfd864a07047354ce9891a129a665c583040e16aa0f7c1ef049d32ce0c88144995f05f40bc80cb1595329e0ca8172994b0084099921c89c7138c643425d846e0972620cd9d20ca3562614c1fd20c52d2611a90c08fff11ac3ff840e848f33f4123474380aa2d2209ac1350e85306e11b8300858700dc2d441e38cb2078c1614b8b833605125b7c01b22152d261bd8020967335946c28af5821e3692545c2a1049d246648c8af88717196c32c838a9057199c4154193854a087a096c12d02ee064c06d4a3187a238624e4c519093604d44e486870a21272628c87fb0a1a0ff409a8ff493731b848218cb8935304c428649a3896631724bac653238124ee0fc8850918f231c6d74939859a469a117c1f9045d24ae0fc906281ab035432e491996c208dc5e4442d806210b2463c8c71bbd11fe22c847e91c30a9c10f48c7844e370245dc0731d191a5e37e8696912f0b5c1be484b806a03da067c51d10dd033606680cf0cb9208617886929007147c87e47fb8a32142a3ecc46d22a91f4669291548f4f01a40bc47599202028c03486ca8e87126c28646d78cc234722cac2b50fb1163615a8b7285a70b4c26182d309ba28c21fad13308ea03b624c83fc802703b400984bd012e14740e0857108f60c8419c83670b2a43748124319927224ac26d84c518c9073e7f181cf07ea1f1a009c013063203b226cc4d909ca296218cc3190b1a130c26e89f48b1b2cc426889f286331b5c2c68577063116362c68b9304063a4a36bc4c309ba29bc50585f11a51163633884d11412080c44b458792ea0c6662b84cd195d0b4e5ff84cd182d0b4616884d90986316a168cca7099a313a126c41d0d4907861ce901a80e3130426d8a0a802703b40098919002603b425e91bd0bbe26a459c925b15d5004e0768663002601c48828bc880e3025c03881e10cb60b243e982d30ff624aa0f0c097063224ec23c847b00e20c8491d824d0afa0b442478803023e078437085230dad0c6604b84bd0cc6147419085690ae2148c3ac853b0a6e06fc48186e124fe13e408f82d10592208416942d1862a433c463831880e30c845cf8c2304060acc94181370b0d004e07680130b1a268c53784c1148d004e07684bd012e46f42ef83210a3a21bc331857700e21d0c009865b05920b543d387d3249e212c24682d10ad615c4291843102f205f408f80dd09f245fc3c7839d0f7e19e45bc42d1891a15dc8de85df0a3a0c840dc82d111760cfc81283170786187408f815d0a463f848cc84f907d21e3c21c87ab11c11d0e3318811004649d449240718aee03b425e8097237a177c33187d10026196c16487d3249e1d0c5ca40138cf619a4190824d002601c45c549a9935227d426089ee9353136c2628b189347136c2628c62927332c453284cf18b124ae52484c114e1246659d8b43098a27fa009c24d241e0c8491d80970ca6004c5c54903997233442628a7a91c7489c16c48e1871a23aa46ec1370a21231e00891749177147424788a58ad215c429d890087170e2c90648918be62e123f3c5770c191b5e93f84f88b2b025c14bc321052d03b694480ec899312342458c2482070e7c26440ed81da040c164865b012e1f4c16985870b2a0b6416d820301ce27fa2cac6631fdd161e6588b3b199232e4249858685a7198c5da8bc917561b84131c5772111040e081826285a3001407b920a8207040c04b832105aa0b4c32c86550cb61f4c2ca81c106720b422cac58d0b2a1b5c24688908daf30c45a48c6d04060acc1ce85f324e6165a2cacba9091622422c6cc2118ae2ce45ce82b30be6))) (q (q (ReplayFast.packedGroup 6 0x48aa3e1c39f22fd0ba617487c30b81054e44f8152a4cb032c0a0521b81c6046490d8e80a49b14e44d451c98c96370a2c9c1ff0b260b7a6cdcd971b36089c6cc51bb88e218aa6e7c6671f95242671989091b9d46ce19c91fca3370e7c2c75195834e202a31fc63f137d3a2e19381768b273a2c2c951878c3209ec14286a3063e25ec21e4391888210f41bdc37b08050d36159834d072218b289ac0e5137d375e07280e7152d015602a8ac301c62e5202ac0e501ce2a52020c05500820a9c6eb505d80aa117c8ca504f833a4762800cdf91af204446ac4ff79496294426a8a569dfb0c9489a4ec39a66386274bc325063a04fa726c6190901390e2f48bc49c830b341018f53046e0db40a682dc9c7f0b2c7214e3d8c2e16ba71cc1ff16b90dce15a83728943122c1cf84a09c4f186404b4e038cca493245dc619117537f6154919a9bc303d46204dd9864a0d9a653c19b194d107e20f9151001635826eac4390c32400428b84408833115420c4dbf890236fc6e1c6191ff111160f5821e879b11141e6904e9b7f120428d84849b5b061c7134d8f817a363a6d4c40307fa145c2864d8f853a41726bac29d0c4935568d2824e81ab034c06a4d3d8aba13a21c3c45f070d34e689d83c08b93172477e4d37864e01a40be4d339c1e0f347124d0b9c9a38e2682cd55022235d2564cc23155603a45b949cf939e2b2454480e7150d2b2607180e515d5273e4f989cf01d227a24d4c51913512a6e2498256939b147c21b45d19c7a3b0a298c5311d8e102c7204531881a101c71f43cb88ca14c42e8801f079526f62618c5e845337f46e082291b5d26b64f18ac901ce2a6a484c2291b7924166ab89051ad1035e06b813e920b08ac6a9403d807a24244828dad121300f411682291b7d24161158da8902f0b347a746ef864a03d2109c3b1003e084a36bc6710dad1b2623885548ba703a481644a3891a0394251444b8a3a1a92006c5fd00190dc61f68f5e86371494402425787da461c27b425584ae095474b42898cc624120c4c6191f890036006809500320f12095d0470ba9031e32a86590ba5024611b86c880cb0c8c18e8694801b26f42ef800d00ca46cc048862f06724a3a048d1bb00cb26f4032812b0122062419c80c68313013c029861724c9031e00280170bbe082c0638c111151024604980910c5e0d0a095c9bd0126005c2ef90472521031e0278053010b34dc0428d3304a634e2042c25504ae36b2032c9bd00aa013c022805300a2177c4d68d0b102e273448e831b051247244848dd9065a363c6ea8d3d1c0637846bd8239046e08ec054844b06e206240638065010a04341f686ef00b604aa144c09300a6014418b82890d424a4a18dc9bd123a024c029801700a2177c4e3821f1a0a370c484831b062e239c32c86a10b5607cc6f34dc39bb20cb42dc8dc29a1726f404980170bbe19ec685857f1fed342e812809501261892682cd0b0b7234126ecc05300a237649468d92a52740fc90849ad809e014c6d586950c2e0c8c140400d810e00340488095012626b4948c57f0cfe1762932c31f050142a604980910d2a0d0a0ecc65503b10a262eb805300a20c6c14490a89b57014c0288dd0937b36ac93289bca51f014c028831f062d499602980510bbe20ec93281171ba30c7418b4dab9b56177c41d89bc9b570bc419c8116937b17d44de4d379a6e36ac12c8dd0a51b0bfc7004f458c2a3d12118c23105b94a2e00f801d05ad494e30a85a88bef15fc92942b18bee0ac293bc32724ed4a1e1fb85350a154a161cf88eaa50729fc2388a56a5034a045cf4bbf8be217a45df5281873e2e42743c6731d0e37ba93ecbc303f62be25a6c1ff03f22d3293cc64505b11f0e36387c2a4ef41bc93b5197883e02dc8cb5275838215aa938c66918b22e140748aba922b19cc48a526f95ba03a4660526d942e080c540526b959a039c54f5267941627740748a589ea70b3411b83068b8319dc2e04ef19ea63bc41718f76845f41b4117525d832e06446b34ed3867247f43809025063a3b4a92bc79f0e393b4e7698e6c9b030cb47cf8349046a360292ac5770065494e0f385dc8a0b07ec6d84387870e1414201525186720d8a927c2a513110ac60ff82b0a477185c2d543a7a04a0e9c717522788da18d274ec4671d392136426859685d3086c17447698bd61da27b3c66b02de10d430b91aa807b3d9c6dd403b807600f46bf52158d3e1a840bc4011803e005c00880090642091286ace2f21aa4092909c5150a3a0502907c69f0d460a0257fc02f22a12b9657f81ff15c93f762468577073e163c1f68fdca417124c4ae52098ce6232a780c6650cce2822726d2091e0239322d8c6150b613eee02982a31f7548260a78e4ca40b189423386b0a4030a8c12750a58cee086c85251f988ae0f22364cf9f065a1b228fbce930d6147962b480bb0ad539562f8901a9c9b39540a48e4c9e03053478051c58bfa47128e8c1f903f62f0a8e2c5f50bda33da4d6c9ad014546fe6bb81131bd146766dc81131ae146661928178a32f1154240518d8116027c240518180ba27fa8a6c2cf060544f60ce813e834306840854d1d9a3a355a893c04b0092392a44bc01f003a225a22ec6170b510e2e1c58312853f15fc30085aa83cf079c14f9046870311741c083caa0f3145429b850ca02f0a9c1114f4f81ce) (ReplayFast.packedGroup 6 0x28542cd8b9c85df19e41de85c485cf0b9c2ff8b8285cf1b145e4867b05de1ba417386a10fdd0b9e37486df16e20b9c5af80d10a6e2ecc177851d0e9e2bdc3ce81788dd3034429b8bb30a461ba2173c0d10a6e2ecc29182e70dd3047c7018b9c85cf1b145e486690a3a0c84352874f05ce1b7c3748b71056a0bbc0bc802d0eba2e0a173c61505cd1d765c7915108da1f423a7c6c5179219a428e86a50dbe2dc415a80d1175214dc5d9849305de148c30b861917822e3c5c1846d073218d43ea874f0f1a105c27c805715311ba63628bc90cd2147435286df16e20ad40688ba90a6e2ecc24982ef0a460afc88e8275171e05e408f8b8309f211b48a987908dbf034429b8bb317521b145e4867b0a7614f4177851d0cd2148c46d88df064a1a9450a8e8d01461ba419c8dd9017a1b7a374c0d10a7614f446d88df0d8a2f2433d86690a3a0c943528e8d01462854374875d0a6e0bbc3ac814515ee032c1578cfd016e02d46208d1d1e5215c2177c6c5179219ec0e086c517920bbc06847f9859e40aa3f7c51d0d8a2f2433487ef0d491fde22f8cff08051fbe3f78af70a3a0c941908b7116be1fe45d988cd01ba2ecc5d484930fee12f49578b9c8fef1b145e4832d0fed23361928b7106422d7c57b81730f3b015c3ce47f98a6e03423fbc6910ae2177c2348fa08f3b0344291879d17391fbe28e86c5179219a47e146e9864a14740e0802d23321b145e4866901a2148c46d88df0a6e14f429d867b0d4a2ea45d986e91d1a285480791510dbf15c425e86df1739109e21386868f3b1994701925905fe46123aec1a101a11d1e28e832522c63bf2375c1230dd51ba683781c11bb205e40348e928d8b2ea4342c671119916fe8c186848acb147480e43bb891a22fc27c83b781ba3e62173c013178108fe3329134836b147493a41ad8c3224d208cc66b23d503462b284bd0232147428d85150ac22e7454e8b8f1766285407288bf0eee1fc436280d108da2e0a068cbb3153a2e7450a80f501ca3b2c76384f51d12034473d80fd175104662b284bd11b2236c46f811917921c048308e2f170628545ce832b0c3a2ea4332848b05ce06d44d78b8f091e05fc19e834116e22d7c33c80fd059e0bac39587310e5a1cdc3f187890e8e3e7c0ee84bb035a0d2414383bb056608fa0dac2e70aca04645e48ba91c5e18745ce8b830e0212f42b683b7252e06d45e28b8f0bd6249c1cb877b0eba3e4a1dbc56d05ce04645e48b9d142a418438088db11be3cd42ed894516e22a7407a80e5056a3aca173c11917922e743328ba91c5e18743808a151706418446d88df08d211b42b68b8f036a251454e80e5229647520dac669011e4a5c9168bc50cea0ef42f581b5178215d41ce85bf22ba163a0dac1950c2a445421b843d1ece071208ccba9036a11a42b68565097a28542fe901302321fbc30e87290f021acc47c879d178904662b28b9d097a404c3fb87f90d861ba43168e57034a070454e80fd01ca04620dacba90aca12f450a8fa30fde1e0407e82e7036a2e72173c5651226187450a80fd097a3e8c3f787290fee1b0c1db890d0c560cac35385df0be2390c1738bc1042e39c272bc2b516e1244e2b284bd0d6623e45e281990fde1ca43c08a150f3b2ea419586730d0203f482f82e72056191c16784bb16be16f419c82f51de5159646d88df0aca47942b5856908d21e745b88a15175203f4486832b067225645af8e2f17060b3c5e484e51cad243638086b323422f2430e8e4320311e762b2856908d224342b285690ad6479446d88df12b21e747178bc88f3b237c46d856523ca15ac2b489590d5a19b447c89131c861e724acc45b1bf9244e2b28f7d0ad5243638086b10d6646845e4866d0c3a390c87145658a3a146c5ce86650aca15bc4868bc90fd21fcc904490d971e2e7454e90611c5e46f422d86250c022e0c1d68397142a03d407284db1d8915962b28a148d8b2e7428a851b245e0ffc5e49297178a25640cc4565973a14545d9848d0a3a2a7428d80e50aca48bc1ff8bc9252e13747218bc50cde1b122b2c51d153a2e7407281a50cca159402b89128acb147407a8a9d173a03942b285151766123428d8b8f0cca14c448645e589162ea22dfc5750bca16fa959c5ef04363d6a958c5371c5d32a68f284810ad1297607484a8842700dc109458588b6121226cc6630cca314a268c585049d133626884cd09b1134652e84d109ba313252eca3b098628f234bc6970e0a314452e84cf195108fe025823ea437086c07e82eca3ff03f490d4f3d8bda47fa2a4cf3d0a910be60ff8f3d05f10e961f683a50c194abe33289bea55b05244245295a52a1ac2955c66510b6326c42452a983d62382953c67320e3198483852a586724a548f750938356424a951c1ff0b21494618e9250a5430b3c3f152798fae1ecc2e050e3a1c618aa2c8c6670fd61a643da872724f2164294fc0e7166d4a7625f84a0a537038c0738aa68c9315d433a864891c70b3447152998b9a405a94bc67f0a761884356529586ca0d8c74e86ae86f7117c1bd52939c1a10247054035806a33fc1d85291870a0f1286bc2a521ad436e04690daa197006c00f92471e8a0ec25cdc035219526b64d68b9b01ca03a45094b9b94c2038c5cd528d816601ea8d0c67f0d61414682886b0a2ff027c8d0402d82f200b40bb489f846e)) (q (ReplayFast.packedGroup 6 0x315c6298c5907da103c62a867f0e660a243c5861d0d5a178e2918f9b1899103e2f1887a83b713640ed909512620e7c2078c6f1caa31b2207c4d903b64254498839f0e661fac3f487bb0f6a1dac3f9863d1a1e0fb43f38627081d18f61cf88eb2336320c31e88ca926331ec63e8c6907da123439991ed0fd61fa44038fbf20b61eec08f81230ed61de43d48523156e1b2c63884d5194a1b2488f80dd034a015c0b946cb800624c433f88f9252e1ac432282a9128a08dc480918d090202dc3658b1e9317000c33f88f9252e1ac430e82a91316251284acbdf17b62f645f0848d0be224843f241db83b60e7c4888c7f1caa32020edcc6918f631f463c83ed137a076a847ca391e122dd2836ce0916e9415682a9138a0cb0c8c1b550578c0a20ea82ac4c3187d413e05b8480a06b0c8488288dca0430c84772410398b2040c63e452d800614dc4428e89203912ce259852ca03b14dc3565019a33625fc2504eb38aba38ba69fd1ef0ca614543a84cb3a4f246ea492c5370ad524865eb84c317a911364d490508487000c226913304863aca322c67f23421ab4195861d06021914307482f996605f2408c60523790356188814280470354083400fa52634fa001c023001e000c41789211022249407b80e701fa42e23b4c5790ed1404e24592ae9fa70c9482b4d5787c606c48dd4d519aa2354c1138d569f8b03947394f57877a3d5a7e1c0fd059644826cdc4c523cd02260448d7280c7366c8df811300c646720e6c1cd1f420712337c61f128d16fe2f4866f0b7d3f0630f85e48b7f187c2df4fb1864e01cc30c82849f430c9c30b80ce8b17162c73c4ee781fa3b9a7ccc61f0c55163e2ba85e10b1d1e9e0de87a69223198c4884e418f5e1ee482d871b0e4e39027c9c31d0672485c95245d98cf23192212ce932529031e32c86550cb6176421280c69efb31ec8d38b1e95330a8454c4217842e0bb27b3c1a11e53417c3804efd9e7a2c2c31641df8b06077c2d54ef791d60c268ab87e681631d54058830905091106021851f0d421102687cfd31a1e33e240cc05110313bce28a849c9a4f05ac6934ed18e3609720b5c5f502d53b2e02e8d2a9ca3011c0268e50815f152c0574ec7863e0c4a761c49318313ace24d849900413a7623886350c62177c30e91bd1c5e12f429183e284af15e430f82569d131ac42b589590ad136b6855908f0b5d1dbe33380e91251110e23083fc87cf014c1f340af888602bc6d6876e81af066c18780d69d0b02f486e845b1b7e4252242c08b013e121273dc3391caf0c741894e438406218a12ac2551a55385e3578e9d0d611d6e05e84848dff0ce46ec4233a0da08ca2eac6550cb217522b9c32715aa19e42b943e1898240243ad83e08ae70c9c1918aab063e2a8c1968327159a2b5455d84c1091615cc73c832715760c8c5558acd153e0c7c55182cd071a0e7456f857f1c7a0ad40f990ba8ae70c9c5668abb15aa122c54f831f15460b3433386a115c245ac56f86ff071a49142b98fb88dff130437f48e383fe17d44714e098bea4a8a5b8c691097a2dc26a5c1a909ae3bda462cd9d1a9623145cb4d9d940a488c5074d8b865a43848524d4b89c24892699c66320353476740902f112122562f988949a2f0ad482a466188e218d21bac66106e9329626a88be8feb1e8c3a281af0fea40d25e4c57f1c791fd62a38550815702ac3fa46d388e61b4a5e2c19520a1245619689149783044c6a54bbb809e09ea14cc21f044a0a6413d4bb3824649ec39a4ba9a042453202ac05514b603a450647f58812110c3fa4b9da3ca07142b54b8f8e6a069c6c54b83816607125b8ced1117d2d7e5af926b01ca038c5cf4b5f94ca279c0748a1695ef408c5cb4891865a4532447c5f1112111ae81187a30cca0e5c23584d31a8a15540a7888e95eb0b340ff924a89c703a44c044dd89ba138a54ec6a30d4241642d7495192a2142a54cc6550c9e196c6aa49598176256250ac32523b925a628a896891b7006c46d488b864a222a46cc65711b1004e2c480128fdf02743f74585817a16124e4c51b239126be05e90de92f3145494349638a36258a4bac047224d244e19f8fb08fff19943ff490d8642329246fc3231b39210e33e884291b7001c4e448d9893225d2466c66724bd1fbe19d8e84899b044457a4319899a0c62382c6fd0e09137e18e84de8fa315047e0475d8cc2199c5da40f1816603c2284c509209d091e188808b011a2e2c12380cb1a6d1d3e3a78d3307a60f3c706474f9d8638241ec8e168d8b0a9411145e581a21b145e440d197061d3c0688b8f173a0e5c2f28e7881a32e740688bc117060e74331874f0fd639e43da86430bf2163a374c79d012d0bbe2f782ee81a32e0c3ae86150cd203445dd86e916e211cc7e28af7173a1994729475d8e9e1d7406886e9039228545b88bbb153a06ac5ce80f501ca3a422e1c5f90cf20ef42ba821b0b851e7630c897884ff0ad413f475d81a213a23a7cba901a22eec2658a148dd32ea40688bbb142a132c37485230e9e1e8c2a7847317051d3e3b3866517391ba65d480d117761b145e48a1509961c0482f80fd0dd21d9c2748d168dd31b145e4867b23de2d7c380872b0dd1141e32d865323de141c27746e997520cac3fc46df863a41922e2c1bd06d50b9e33e89411ce2427490840d197520b9c54e80d10a46) (q (ReplayFast.packedGroup 6 0xf8c62e4127889a098c49080af09b2162c3b387a30faa049c254cc3d17fe0b746284127889a1364057892104c6162c717861d0ece1d14380832b024e12f48de85df238e0c0c238854d06962ff2181cc43203631d2093c4d9015e2484131844d0b1638bc30e87670faa049c5fe8c050bea46ea093c0af1242098c22684d90b16049c61f87eb0ed61ccc82d87e90ef21c04195839f1cf212a424486470606047c289850d07d2146440587cb02922ad22c5c911097a162c399905b0b8a1c0419585150606047c83c850f093248b41fe458b8e020cac399905b0b0e39e41cf8127187d161e244864710d241e2093c7e90ef2122c2508126889b0b4c62942dd856a3a72169cc5f148639645bf4263924202bc26c86eb0c7a145c1698c5904c60b74291853718ee00e4632884909161d9c0d289bf0f46153c641844d164a08dc3b18627059e1b2a226c0dd1b863d9493842dd85ba0b3c62c8517089a370c592803918ca122c33c858b0d96320a226c5170c9a192c28586ad0b0e320a16ec003059e24fc28b896305ba1a5464089690aea11e474991f71b7e1acc3298b250c3a41e408f91c31905098e62c8c0d089a31dc3b387e90d321e8c3bc871b04c6148c01c8c651092153c6f5915f23ce06942348abb01ba0e342208f6500ae320c592823711a9098e399905b0a2e0b3c448811f0a1a319424482631905113662c8517089a2aec315866d0a5a176425e863e8bb303a45c2444d98b23034196844d164a320c2ec848b18c917662bb82370bb1113629b81891f8e192c226462b981a1fa4399905b059e224408f90790912320c2bb87be85a71bac16980392511161e30e894a85a7000c37585f1015e18f428b8537110a0b4c4b1896908f218ac8fb8e930faa1f5c329866d0d66092c3f9850b0c3a1a0c1f487e70b0d25a629b891589da15a2315c00312c611a423c862b1d262642169c0af124218f429b86eb0be2145c4b484bd0ad6069448a82d292d34a2437543f78a2e18941fb90970872057487c494b87d20a22488c5150a6e252a31ec6eb122218f24a5c52d1952194c4b449118dd6244426c87e90ef2252c6258c77253a31924a5c4d90072252a488c6eb100602bc28a84d91896040c48887e919021de433f852d097a128463248038be24a9a375c3a118a51a56001867f252e47da271c6191a19127e1cf91470f461f541f1912323750b76001864b0c9a14dc4bc896323ed0a86127920105421aba0a9c32700e6200c0bd83e9233d04962918fbc815f049426c849f015e0b745ea8c5314762ddc62781531c862c5a0a9c669064618640c48fa9155e314407181a902a50b7627186eb125e1a545bd8b1b147e0b34073820305ba1c8c3da88c118d91a5626c8125093e02bc27186eb125e1a544bf89ef140a275c50c8a4692ff25fc3d28b191562318c50cce41118125fe5478ae70bca2de407285f503f636c44bf91d48d2b123434a82cf130a201c34c877d0e4e26f43868e2b13dd26f657385e50bea1b2a4c2cb7d18ea1ce62fa925a8d2b000c192851f10de1a54246867b03823a3439c91fd0e0222b429e82c1201e01ac0a280cb19f924be5bf8a430f4a317a251c123094644dc8a646eb97b62d645ef8a190aee039c17c44e3815e127c3348125064618640c48fa9125e261427186690312136424686eb151e2ac43f488cd0aee2ae24c2cc69156e31c46a58a42925f19a40c48aa116b224b616585d2815f02bc458cc531c122dda057c49f024a02bc45885f50cd21364634892f0312301c58f832d230922c62fa8bda815f127c09284d9124202bc458892d16062d8c1018590925b1a6439392411a622b9a458cc07163e2dfc58282cd0c3a40941958f7c815f19a40c480af09c72dec2718ab28dd7048c39986eb20b624b2057c669031224bc20284d9130a048c24687eb0e661bac361878b20b6148c8878e2f0e02187419591c70c5a0f04182828716c622c4057880a930b19a40c489319c122a3a497cc0703022dfc55b81231a39178e2f18db0925b326c8a6492197b638245ac473980060cec19e848f00060cec19e832b03822344291853b1752047c80745d9859e0c0439c85d90f7d1b2e2bb80c5234e3ee430e91d2893f127c322cc530c7b31641588b76893f127c3228c68893f05ac26c863d07421b2c641901b059e2e14490849f20592486403877d170a12348018a4891d7186403982828d9713641d083751296130c5bc43758fd61ed41ba898520e10dd61ba849f12950e860b58c7d0742009231ec4d90c7a2f6a322cc6f0be20b4633982d1227118f65f089211295178e76887b88b8b0b345bb457b8c3a0a22293c3ed1ded0e864de8c7c824b04946248c450bea2d940ff8b7483e3000c94a833d084a41bc2e24127937e28e40738b74824b13640928127189e07c463681db8bea406a093c12503b61364093840f07da1ccc144878b0c3a178c7174127824a076c62b9005091a034673c84bd237a177c7f981ff01a104960ed863d09b2314c63d8c6907da1234497892d0e661fac40391ed1f7e416c3dd876b0d861ea40918125024e148c43d8ab71c5e31e430e86450d96183411d823918e215ec4438527223e3a741d080a90219232e2388f808c7b2f7c5ed8bd517b2103e2fa839f07da3f748918ef683b7076c6258c3d188a17c482a8671187d076e26c81db189e) (ReplayFast.packedGroup 6 0x5148cc47058a7614f419d85d88c8b45b483b44d9846e187c91589a5128d114633c8fc287ef0cb40d78e370ff10b767db82150d69077619388ea824f414465386b0818f4a2c94840438e62127c05180b71cd500064588001024e0ce40ee87010a461364063804305ba114446283f688a310ec22884bd237a177c9514451a05a191c4df443b860639d21fbcb7d151e28140d4843a8087031c000812703ba0ce46d58043075a1c0429191b30e0a13a40d088112022025c36385410c8a1d8c22888051c920fda3b1cc7118be3924521464583ba204c5bf40c78002049c19c81dd0e0240948d9867b0cd236ac18e88190a7a031c48980a303860d9c32482d30dbd031e000812706720774380853d103236ac3b19025236619ec334831d019e070474688ad0d8e028c13180b50d1e33f490a8cff019646e424e91f3018e18920eec1dd0c891d4619c91ef222e1aba25ac5070ea1010e19c831d0dd2389c327864b1cae15f48f786af000606f450a80bd00d640ec01a804285a712d40a082d523e5098e0da82630a7a0b4a40cc5371a7d098e28e8262902f19c4838445188a228e2409cb7516f6103c2f2480598ba310c52083e781fa3bd2001c00307cd1f2e0018818884b000c21247ab80063e4a3d2c0031d111e260018e168ec7000c7694761800625623a3c0030e8d1d6600192948e87000c82e47378006432a398c00312891bae0018d8e8d97000c6fe46c7800649da360c00312d51aee00191f68d37000c86a468380063eea122c00304890e2e001838a8c93000c837463f80063a4a31ec0031e690fce00183f28c57000c82645f1800624322edc0030e85123e001848e8bb3000c3ac45c5800648322c7c0032439162e0018f448b0f000c8ba454d80064622261c0030bb512a6001910c893f000c48043f580063f9a169c0032109028e00180a28043000c010418184961ef20acc49f0bbe304a093c8b109b205640c08c05024e05640c08c0703ba19a400086e917fa0e7c4098b628303056460381dd00022d8c1698a2d09b2452c0c042d3945a19a428e823f17fa0e7c60083510ef61ed42c78c09252e19a428e823f17fa302c2078c030a6e0fd20c0caa501ca4754600415985a6056426c8181126226140d5827e893f1c8489191c683030b4c0ac84d918e206043f4877922be317a0edc1ab23c1056616981dd0cd2000426c82dd03b6146c0d688070efa1bdc24f81591c1228120acc1a701ca05648ea8b7921122c6224fc9d71562396454741db83b60b72181c0e901ca28120edc4d9100e1df4847839f03b6318c6cd8a4685bb2dfc0c084d910290b4e0ee866900020b4c37482dd09b241b42fa83031c121d845be4303893e0c0a228ca47081e28fa16ec66900021ba426c8c71188a201c3b387a90faa0b72169c1dd000219a428e82d3047e136484788070efa114425e89328943177c404445189421aea226c39f14710fde61f8c63081e316a1d1c5df132d0e863f490151bde3a040f980dd1f623d94155869a86eb06ac78141dd89b20e840ee83751c122e121bac67109863524447913884c7000c452423f835a004a0eecc650be20dd45bc40ed8a6e41e4076850e81a3253480e4001800222c2057c1a701c61b02000c263015e000428b80d109c6248426c81dd0fd2405411f83a31c562de21d1c48b059e38ac4de423f8a2e138c59185f524b62b9a0eec92109b22c7c63d82370d321c6c91981f916fd049e403877d154a2d8c074915f18010346068892109b2077455286990e4e3fac5b140d184c60004068892109b2049c0ee866903122c0c7218b6283bb136449081b9865a40c2093c6690312301c6388b1f0566394c34c880708d21c6c3be8c5f0cd2062458f84bf23ce457c955838d01ba06942208c7b00ae08dc13040d184c602bc000892101a213642fa867b0a6e1ac419585170a5a12f409381b9180228f48ca8ab0837319ec29b86b106564ac430e848b238e11a473781a5101628b411f8aa4824f19ec29b86b1065619a40c481271802461458c41278cf6145c29684bd0a6e4184958848b0c3a221429b8767238e39e43ea8469071a262c73781b907ed034633d85370d620cac28b852d097a19a46038c5f1486122c11f8ab703122c7c15983490e8a205c5bf400191620004131892101a2148c0ee8697024e12a20eec4d9188a31c462f8471097e2012093c39f0bea238c24f8b7c81a3049c0688263000224843808e2f08fa0eb434b84e920be3f648de881106ae172c0ee839f0951077677a8f8b1f1a3e2479589a2824f24bc490400181a20eb4131867b124202bc26c8537110a145495889110d62417c25e832b067a1134491891f18a630f46268a3b01fa049c557854d0001048687c850e800319e416780fd0a6e3bbc774902b07260e8c39587310d8e1cdc3c48587229a0c0425d92a10c9204840ee8451000115365578a3b0d1e2ddc07a85f501c639fa093c32503820dfc093845b09021a3c05b8b77195e17d40ff8ed8889b244425e892f089a12a661f8a390f4a2dd2226c39f089a238c5bc444d873e19ec29b86b1065612843ba8729059e238c8158a04824f000c1bf8d8f1fa5034613180af09b2049c29b87670f461f542548263089a02bc09385370a4613642a684bd237a177c83687e90f560e7c8cd901b0c8603422a6c7e90ef21d9c3d1906d0942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc947724bd5864e2f52468c6ad220223425fecbfd0ae1388e24586be92d737146da473192d61cc24b4c1c10a3a0c944b44dad819a36b270bc60724751cc60e0851d156e1cc245fd249076e22fa706c46d246a2df26ffc53d014537f635182849bc71454286499b80d2266a0f5cc2703d5377653d83ed14ad372622d84590d65371683f8dc69b2f0ad46cb4dbf97ea2f9c25f8bea9aaf1ddc6ab4db1852637626abc7a30faa355a6d4d1a50541369619d90109b3f0b3c8db4d7d993e35f46454d9b87da06026cbc2af16252fde2fa8bf6874b15e409183a4830321ec0c08f3c9b1f48247d28f3c8fcb122c25f87e49b030ad48494d4d9afa327a678c6770cf2337261bcb4300ba324256fccf115be06ac61b4d4b95ba2b3425f8ad49a930cf409f440988120d9a6a1c21b01fa3f1269fc2cf22d534ee813887e9a63187c7474d1d8f163e6a687c2ab1a99341e87686b281ff03f407f4c71a0c21892529c39714a5040e6388102953b1a8454e85af00a21b02654c3ed08ed329659d8c8b00ba2b32492c21f03262492650c55d158908567db82150d5d32660ca86b0990f2e2c0a2819d0d6526a60a1819b033a1ac22dcc541135116de2db85b886fb095474a40ad86fa02b2634c79f0e652aae6348aab035e2b72555ca3718d22aaa63ecc8318960fb463747558ece1a643a2873f1b01175e3aa85d698f749340514c798142087a62ed185146d290e62e89e6947328e46b4444d947611345214c758dce046a638cc71198a0e5c1ce8ca098e30e641ce8c8a94833e545204c698352069c61a4c5d94fe06ac51b4c5b8cc634ea629d045255d314624587e4989b355413d4c4599760e5c64c4a3187320e74643475ba1161d6a1efcc451b950f762b8856b017a116424043d987b231341ee83df1c19278e5188de323f5174610d89e28a6314c42e88ec087b3313470983d91c51313e00e83b0989b383c71283db1c59294623286ac9483312c2388c769473433c6c445d58c7e17522dcca3908e229022dbc47308da294207cc0f91bf10f3e6e383cf1b8916d62da85b70b723dfa2dacf510b6a3d52622cdc907b2371210ec21d20920d9a621cdcb23be36e2609c3ad0e9d302e2d3874e901b3f444064c09875a059a603cdc907a6371a0e3c08d013a071a3b6c2670ed9115e22b875a86130c246d84c059c4637743058e3297fb11642b54bdf817a43da5edc47d0e9d2f6686491931c5d23d682f81a10d6103b628a80ec8fbb1f7431a41e18cc6078244ac39d11ea21120d8c8950362397a1f0c5eb08da0e5c1f048d39b4e234c6d24bd58a3204625e2c01d027d249615386ae8fcf145449244a78c86129a0a9c8bf00c203740a9428f80a6013c14141d5a25a1f9c888828f03a92b3e32a9201061a1aba20ac415087113262648ace975314dc47c4b7f873e149a594c6170895236e0ff8dee91430a0c68382849027228494d8a2e8ebf11cc594443b88e63e62181c30308762a3a254d0db095104e6718875e825b042408580d30259005600a81388a73145429c46bf8cce1afa3d3c3391025090e8ac8242847f147c11f473786461e9a00bc0170e6d0e2632b83888b170ea42c540d78caa035a06ac19b01a9160600e88da875316041d44a9980923942186c30d15312d96333908885d319dc174462b9b5618aa1c5d2170715244e04e89128fff0e5c3ff42e78c020b9a339c6731c7d1cde004873687130e246d449918cce3d2a3b4c6750ed11d7e3af8a9689ab264426a8d9e81af196c06b90788baf48042eb4b1f873a0e64525454d86820cfc2a64acf9d86305a562cbc50d612ae619c891e956f070428e8cfd019646620a9c38d02a52ad6190817c8a5b19fc2964ab3867246822eacff506cd163e22c845b0d59091632d86551312175209cc31f003a001c122858f048204e40514ab1859e470a4aec48d12b914e60dd8538882b002c03a4129825210524a8c51512a1262e4c5827c92a319444a844df81660a0206bc53701ae1ac2169c31d0cfe0ce426f881923de1abc0ce82d2954b19ac30a8fa8947f2014098853720a128f644b83ae945b03d469549518cae14dc4a8901c94330c9c08c43a98752494a50acb6f1002082c24e81e493af19240e1832306cd0de62bf8e7106f247024dfc51d201526f615f80be9347145429cc5390ad926861ea8d62932f023403b4991959e2b124c5cdb30501078e32c81e30b55261607492ae92ff1454352496b800e01e24b4c02d00f2466229ac457252114b628a852c87f314d4285897906fe0fe46b0495988ce1b1a4a6c6230c42028a4a3c2ab128d252e2388c46928f0cac49149458a3615c2498c32700e6147c0bc492f834a3a2a491c1c11bb11d1e0e088b90e8e06d20a9c51f02a50af67cb82bc924306a426591fe923f481435749118cfe1eaa13fc1a704fd1e963d286ac921b023487a4901a31a4142475cbe1065a3032462c6b3032a0d0a458c08f013e07120dec1bd036e3f7c00181371ba122b619c827504d61bfc0ae8dd0914b06f40db835723fa4044051488f83f207ec5bf4869a33a365a424d0fb06c920be3148dfe881b0d643c442f98aea0be2204c0bf0c7d101e417840d0812101c731440d9ef21034732400f801e2684203840d1a8520be7338f8108163dea409d0a90c7d20165c581450a7a1ac23fcc82f02f51d8e17b836a8e63) (ReplayFast.packedGroup 6 0xc8c363808d0142090415c831710b2248c09b8ca3090633cc676847119f60ffc1f68e1e8d8f1afc2088bf91b4e1b1c04f812f1382195431286ae8d8f1b1c35f841117f2369c48f864b22061e746768cdd092612443c788c18ef23202363c6bf08222fe46d389c707d240d467d8ced07da328c45d8dc90d8d1afe208833917f110465e3841115c20b3c6c74411978e369c35f86170cd60c8c2258bd5198e33cc676841115051afe67b8cfb198e2f1c70e8cf10aee1afc3d788c09c3b122c66e48cd89262332700c667178d129e3be84a69b6b45dc0fc87230e2e38c26d3cb55127a2f1a6d0c1a51e05363e2e98cc6982745cc0098cf692f3169c1d647139826000234ece011c0d089e1138c428a1b2e440fc8b2e80db14dc30c851b0c9a1a74325850d203a1ac40cd82a912f2123c03687131cde02e41404d278c12349a06dc6570cb2036a6c4c0fd1b121a3c70c83c7003a04246c24d899c3a0f1c00e81091b1131c626284bf141d176e33185da98b7316c5e1437d8352155212ac25506f931966d38da107aa368a631c00500320eba603cc071b95318635183530ad9317e37584670ad930067328af88be348fc2f84b53980247445a94c0183fe49f237ac6f513892f5e1928b798cd639aa2f8c6150d82490c2f84987930e1cd258cc92303820f724a0c67d18e11fd62bf86010cfa470481f80a1054e0f144a045e98cf646cc8f786690c2e0a8c3ab90c705cd0a8e19c831d0c2e1abc8f7891f1aea02341518367050205bc7e7422f843608ba2accd7b1ae908be8bb82ad045d13fe07384d70fea137e38f87771e550ba65bc82e91e8a2c62174cdb518c20ba463285e9254d0ba66da8c6118c615e46c784df06562f5c30f85ed05d1137e77b8c011d0e317c7a587010cf60c8c08c86170cd60d9c5e0855924d22f5474a84ff1b52137a6c7cef718023a1c62f8db506720c747a28b1902323d2c1b38d8f18ca19ec8128701123e15640de81c69b1f318c6da8d8f18c13d2e6318ef7180236d463082ab0572247c2df867b18c93d166da8c611e7717b479ac2af043608bc8bb4f2b85b6191c801492b855a24aa77bcc631b6a318430f86670bda1652743c589000136d66da8c5f1c122de26f2c6670ecd36de157892a9b6b36d458c893d16f136d66db86011b6936de30b857f1b6e48ec2d48ccb03e62de46f28c650cfa426c1bc4de58bfa3a1a38ad17d0e2936de00083a71b6b38d4632492b83f20974853892a961b0ad458643d39b7236dc1e98db49a970f4c6af81111afd2c361578b0c89ab13546a5422b9bca38741158dc69deb02cc6d94eef8c0248ea765d2991d953ba659b81f91731228601b803111413b661ec90e713c53b4e24584c118cd182e30586309da307e44314e058bfe489a6e2cfed23f240f421b40c7818e0f126b7c6671251353e4ff8237145530fe79e92571d0112be21c9109214205dc03a441b8b96464a187c30f22e1079661381e4849b106c1264227987e353c1138dc5095e35ca6a7cdb5095e35c25e0c195032e1c0259ccb391782133408a8d6e97832f046a74d77856a0abc5834c3f987e12bc6bb4de3a2f60a6c83a406380c6310a470c55d04e6378a29ad2910a6a2382700ce0107a63812765d02521ae38ba6bdc0a1210d27c64fb89f107da27f26adce071ab604446bd4ec3920a38b476181111aee08ac6b94ec39b9608ac6f44e2d9c5a04446c44d4383ce0a4c13d4c4f800e313a4b7c96f07f5311e14d9024987f371479d4c3d8d8a405c8124aad801e2ab461e8c471a8630fa739c21b01fa39ca760d0c923261ab23afc46d0ebd3aa622d8e2e9cc749b44ff46d988ce1b6249cc667127131c6300869291c3118c2b6458b98e238ba2c1c19311c240921b2ce6306c9008666580210412162a103c6170b06081c2d744df89be262a74ac51709c53a4e334818887c30ef41f04e89a1920e041e383830a1512ae2608733160a1e0430e84ab23e901ee03d89fe9903320466e8cc7124e328a03dca5701ea2d7c03d8ecb13cd39fe3b392629ceb15e4747443b8bd610ea738d1b1162139ae28f90ac9ccf18546d64445843e309c22245db8cca199c5cc443d8bb610f242dc2ab10b5399659d80e91519398e8468362989b25a4626479983fe1e62695c06d017d09660ff81fb15dd0956695825504b23aa272fc1fb03fe27a272ac1231769394e5328cc103522b326eac6a106d535861ce8b869a830e7477b4c5b8bc22f1a5ddc48b0982412a426c46d109910ee21d8b0b0ed11d0e331874280a7014c027828088af115c6ea49798a3635044bc80a292b3014c5dd48f380e60c9c28f8f65159e05e21fcc65307f11d0e3f488f318b515f61e28fcd08c60dfa1ebc74307ad14ae19283390afa14ac8f789590d5d344629f862111f12b3e065884a8e0b33fc4258d1084c71c1415c8262913b007c44e44dd8d0213747fb4705838222e40da89230fce1bfc38243b78e6a0edc1e04969a16e32ba398c9690e620512226cb1f089907b60f68ace871311841c441bd88ce06f20f8c32303e1275e04389d684c722e41314055828e0152123c24701a92f165e28d609ca305f40658b8a9ba7374c3564e438c9209f2720c2f724a135ae1cf8d6a98f722e428e83f918f538fe07492289c6f002410e4e31855e0992622c32505ee0d8a518ca31188938ae945896e9c4f)) (q (ReplayFast.packedGroup 6 0x175a1fcc51507f2163a036c8190a2a01b46e145398a2a14dc40c84430bf6142c19183fd003a04fc139808b0a721a542ea45fb8ca6126c6a486b088870c8c29b851520f2143c6e984991f56110a2dfc9231b9219222c2cbb517562ba45c844ab9c762caa235c1ff15010a8e2318a5083bb3f641ab8700833311ac5088025804a28240388a04804b06640ee8a170bf600920ccca130546285c0cc87f307c33c043f442a389560aac509813907c22f5c4e886150cd63c04412867b1f820abc4f48dc31d2a0c8c28d8a0d141e0a8c50089a9024616fc3ac91ad187a0cf44068a05043611cc78844ab94263c047e081390956284c2f683e10b0a39c474a89e88b0b04e41f08bd713a212ac1518a01141a048c33d89a9142617b43358e7113d2370c28d8a0f187a281410d8f1708e63c342c28f108b7f284c2f68c3d04363c4c3478f148547284c2f6867b027219ac8d982a31ce227a2255ca17142616fc2f2413982721b5c50b41398272280c5028b55142628247808a07141612ac5004a0b856a362a255c3e11416146c33d8669035a12ac4f44b5588d607745084a078bfe28121f0c3e108d628421f0ca0716aa0f845094b558dae077450b43e1941228141f08a0a8daf282436b8a0a81b3180406c4b358d3245543a68469069e06942b84b0b8a3606b2576cb0b1e792ba690585e48bf717ec5024ae18bf207fc5744a1582ea417c1b342c38afe48441618a14955f2f1487c4a8383de26b41de9266821f043c6bf4a3b877a3622516d1d522d20e5c17445ab9bba2a121bbce350bca0ddc3858bfa85870b0c2d54817902e0ba216ac6a306260c5c16a9212938f295c8c089e692170cdc79748df9cbe237a3ffc1c30376369494b80a2825b41a4861812c8ff7199c89247f196be28b21edc3db1ab905e60bc802d0bc702dc2f147318d5a1cc42d4c65318f50cd633591f084830c741208335062d11ae50485e5140a17cc5dd8a0a827304e450141df8afe16a485882e683bb19ec1d386010afe187450581dd0c2a0ea40ef91c083bb28142ff8a09140e24dc493846d0c2e1dec4f486c30c6504e65078f0114121d9c3d18d9d0272281c0ee8a04827328145048a0f1e021d9c3f887fb0faa04e450784e91d2646f44f485df240d04e65078f010272242a0eec46b03ba27423fdc6dd1f46285a0eec39718ce1ffc866848709120fa429187fb1419054e246815282f7147c193807302f607724e1cbbf18b5270628d886e93670a7c30083a90fe9262630b89378eae0a7c1738037210124be2ff925a925724dc65d892b166a185c4978cbf172e199c3b387e90f7a405479e8def197a07cc14f49379c122e5a497ce35198124ae49e8b969213187c15a8efc918307ec57642fb9182200c17d48df93f207e450842fb961a237c15f82fb0c123dc246fc5fd11830afc6cb820d16a60bcc79b4849986a33d45a88bf512562ef224fc7ef093d205671a8d968fdf14dc80e82a90d610c0e01e8303118d1c0e111867f13111a9e01e92a91bda38cc1168dbc8abf1a844248dd488ff157c23f45e3886239348a845c588ce028a2d8c5a7118d06ce38181b283bf077c84d45a18cc61cca2acd01d190d13c633486e8893b20045b7849c857b0abc0fd82bc888f0abc0fd85f50bc505ee0bd82351a010c0e34786971885081e92382068453083415f8f4082570afc1068f3680432a9430b866b0d4a0edc0f783a9199600842bf85a9085204ac8dc84e9030504ae33f8da50255036633e869080430edc38786170cd61a940f783a9199626b430f85ed004216a406c842f01e626cc71941ef860628ec55780e316ed036632886592252111a010c3b70c2e19ac35283a910da008411482091996168421980d903de111e4d6870f0542483c15582b9123e0d5434985bf16bd07be33583b70752185c114820910da00843528aa50a2e168421980d9088e483c3f781ee888f1c3c4d6861f088e1a9c6ba867b013e0d9617b8364888f26b427884470d1a1a5c2f68f9089e300e42788b5f0bfa3e4206cc86d0b8a03642ac82671cf5156633d8e4081b3171432e80d909dd10464848559007908a691d86510b62185c9088ccb0cd608a419186a5082210cc15c8ab911bd08a6335861724764844328865722360bc4114480b8c3e0dda3e9c58700061aba35fc5791a611046352843305090ede335818886ef38d461d832d17f50cce28f866b1b8502be05786bf178d075e0d5874d0df20d3c6878936831b069c5b29144815f02bc70088c10fd102be0578bf9031a025c700841118720e845e3418d978e0edc3e98ced0656337424986670a3a02bc5fc832119e2063418a811f03ae02bc5fc8cfb182647b465141d7943233ec92a8cf6831b0edc2088c3906660cac67887d319da337424980af028e270c32f86550d62148c165866700661a64399902d1f7a0ddc393878b05b213e40eb802903191f4e19580af17f243ac32d87d2876f104461c82b51b9d02be40a80af064e104461c8bc70cce0edc34f886303e61d521dbc41118722f1c40a80af065a0c9c333873310161a6482d81a5076d02be570841118720cb45e380af15051c8619586b10d5e148c30e8721068e18c240acb551da22f1a3cec0dd125d1b1e3328814876f1c9c1db4015802a028c0a082411ba110465e384110d7f2b841658d8e88231afc2088bf91b4e) (ReplayFast.packedGroup 6 0x2ee42f681930bca2bc479e87b30fae2c420cac19315e217940ca8bb90af217b493c866e832b1794578819311022edc0c28bbd0c0219f41a28820832717940c28bbd15e2187430f8bb90cfe0e9c3578bb70656111c2fa80ed0a0a0ce43dc837316d906162fe8184831710140c581918bfe2df20c5cb8d031625045dc818f987a20d20c5c18b0a2e19a430a86a50cf620840cc88f50dde0d7451c418b8a2e18043478b7d177230f410d8ba31d120ef47ac87db1255061683886711745057e79e8bb882bb18b43ea90231255056e3008820821b4a14495405b9b1603b202cc3ed02463ecc69c8735030a1c8c38e87250f8a1e2c82d86f71f4e13ec89781570c86125424b82390476016c02c860d08a604320a6c667074102a638a8203056609943338fef05be053c596402b840615dc166823720c621440fb87230e3a00ac38b87c520b60db412e860f0c264304054814d08160a54227818b20a504d66bd90d882630abc0fc8233239503b65ae82cb01d902c60988bef026a02c45fa413196ba38d45fa80b3026104f62fa81ff1b0e165a09ac2b116b904c65f881311445035e1cc85f903fe3fca058c0d7016104c610d867705962fa407e82ed0e563d3c49540ed97d224ac4ce8a2281af02cc5f78bcf01da1874812832b01ad03b60598bef179e2fcc71c816881af345c5ae40b38c023042058cbf10d9e2d72036c71f11b5010e021806d09da14b2021c06d008614dc5d48885252e188c05880a3016603b433f849f23421d8406b866925220bc4334883b128217342e480010932059c7f488c681db221403692971752188c05880a3016614b4334867f008639bc2478951004604c434780ed01ea31040cc8ddf1ab20ad440940ed80da2ea405888850cfe188c737848f252e14dc0768043026a04dc51f41319076010c17840b3817202f473740b180da14dc8d080430a2a1f446f1806d0a5a022c5e089a30a6e14548d0819b0a1e10648c6841d0cd209348cb83e920f2126c3e88ba90c3a010c0588acb05e202ca068cd9107a2364a059c83b0b9a231a058c7570002066c0cf8bc1194e34bc05885df0d1e31044f089db1a822792058c8d9208202c4059406d826201b429b8e6f01a2162a098c06d09da1f9a090cc3715a9034629b851508aa116c068406d910a14dc28a806d024206fc0ad90790a1e194c3f783d7093d048607a806c81e327fc57c80e7167502ce13d8328814b31245e98b151b6e2dd2036c06d008614dc28a80a50e021ac435986530a1641e48b781910166010407891c50c063bc2078c70105e502ce05285370d62194c35985150a1611840468624814b03c402185370a2a0654090808d011e02940df80bb016642fc09e81070b16010c29b85150a8a13cc17a8625203a194c285907907020b1c01d8e350fe22d7c0238eb91d563abc73b8ebd1d6a3afc2248287031e12ca090c1950086221429b81210d960aa4230834308ea0712090c19500da03c402185370a2a4074329850b20f20b1c09080a1038a0574098885904f622741fe41318a6e010c71782fa824314dc80e865320f2010c4428121014503c6021888501e235ec26140f1817214dc28a86b10d66194c14e850b08c203c2036c0430a6e145403680b90262046418f91910d660a7450c88b101e104c686f8d0680db010c29b851500da143c28581910ca641443f7901d026e22c4312406d808614dc03686b3032a407432990791c5e0bd471a80af22de0e0428a81310ace0fcc5ce9001054a0cfc50c89ff146e28ac54285b509b105760ae84a8826314dc0368e2f0a2a2452090c0a1116204dc462406d88c201b431240f1910a14dc3e586cb1f5a41e2036c0430a2a023404e806d14320712036c461011a1fbc32990790a6e418415382a9013a074c30e83e900da0ff48f4801d0016048407883c28243047c0218e35015e069417a88c71c6a07cc1bb85790c1a1f243e787c5202a1d340908b7320c62f42090d07722b62cea078c801153901b60218aa502be0712021c8850a6e145407880430c7a1c0448a80f10a6e010c0e08515103206ec09088850c7a1ac4329907904e600741fe864b0e02159c20e9231063237e2021c0f100da14dc40c85151cde010c0988dd30d660cf43d38963155d04c60218e6f01e2206429b85150262022c4b18aaf01d904c609880f100da14dc44286950f4e1aec38083670ca641e40c9809d054e3a5c3038b6f0079064e29b80f1110a1a5431241319cde01b414e90f0808739bc29b804312461ac4359829d017a16a2021ce6f00da03c43d387e7110a0cec1928537067a010c05e8fd3026a13b407b8acb0d1e002407dc21d007903c6036853710321454050808f013e03c4737845508f2116c398812081e3344404f808f014201b429b88190a2a0704090845508c20f5c2b486b30ca623841ab83590036064c5b788c680db14dc40c88850a2a0c8c08c844301f617ec036850b0262027c22a8461027e39bc359801b000e03c41ac8a8b051609ea098c0fb110a01b429c40fb888614dc442837f02620fe43248fd301f619ec17b40fb8a6e098c442837f088604c42df833b064620641fc80430c923f4c07d81c105ee14543348c4c84c7098c442853706fe110c09885bf06760c8c40c83f9008619247e980fb038204d428a864d0ca6031c4b484ed01ee234413d868f0012))) (q (q (ReplayFast.packedGroup 6 0xd740e3868b22363bcc43781111c3236146f48ddb1b7236541dc80c10096094c01486bd0479044606e82e9022234148ed8d4b1ada35c41298d8305fe393457e41159b9604540888d9902ea35ca1b9c06301e90b1e6b284db1581098e09e8063046303d410d8c3d1aa504f60318ba714da2b4c07182e901ea32b426d8d6481130224621406788e6252a031d1bd05d2177c031813d0462186430a820d00ce098c2708db9058e23045d242c783fe0dca131c02119ae496c6694231864a147c437413d864a018c4e080630382159428f8bfd036a22e4192861502f218140ce8da5091d019e0cc89f514d634a453740639fb21a2c19280630a3a07042b28bfd10de0f740bc80671bb2032c19c81e080c7018c118860108fa0ba4334813d1c4e1a5c1d682c704c628c470742c7833229345358a6715c2296209ecfd9064a11f4174869f025a04f40cc8a4d107e29ac0ff82c710c60aac11c88a50dfd04f6131802119a632341cc846d1c4a360c088813c84c71384835423188fa0ba45368c8f19aa11b420c40638b6646f403186048307060c81e83d880c7018c2d98669076e185c4df8697040e088410d8dca80c7098c2d9832507f208c432990c30d2218145bc840b0a3a070443783dd07fa1694031440b84620c942d986530d2218145bc82e904c60fe423e840b167e1d7c20c440b8bde3cd2118cfd904c60fe41188f3b05d217bc2d986691662086c26d80e71d9a3a94345911a84630ba47ec826307f217bc2d9832501ba102c165821b00b608c40ff8b4116f2107428e8b18883b0ba4593846d167e11f420cc4e11c49102e0fc82df0e461c1c07043fd8d8a36c2033c3250a3a15944378cfd0902019c2f143f99e7627d208bd217022d098e8de85b3187a086c2d98199064a18141748b79171211b413185a3078647e41ef4263864a033c131847d1eb90fce3d98f3d0bc90f5e1458aca879f130481c43c3879e372a1d4c3c70792007c63c413d859604f21b1c6c505260d8a1d0c0e503310de607e8e7c86ef130c3c4437383f22d021b6c53d19323f6a044cd5123b6044404443598b9643147174333853a311a194c54d1d8d0c4e1ce84b6861f0f040a487348613132c3d042ef88e219948ad8fcb0d861c8211ccf01050e28743f487790f0a1ecc11c8a1b124e287a11cc23901da010c510848d032619ec50f84c1108a4024512838d0c2a1d5c51390370a461ab430e82ee85f738240cc4239943e287417d89d3097e122c11c42fb94520bec1848a2685f7287c0c982fb144a0c3c30b8757143a0e34930430f93d60c3c361915b14390c3e189828685f7064c17d8663061e286c74989eb1fe21412189c47305f60abc31a430f85f61f9450e4309943e10ec14342fb8bfe0a1a17ac2b50cc1064e5158685143d005e2bf86011b4a056c2d68193002e411a16ec5ed12110b1e2f98399109905a672f82870be605a42cb839d13e505a616389fb1cbe0a1c2f987b90e4e418c4f5874d0cd2010c16e90250c3a27f4184816913e227b411f82d285bb0cac19c906713d90b1e72f828722ca1ebc3cf85c313e90ac61ce80e903fe0b7c2c984a70e490aa60ad829e850f0a1c52342a78cce373c4318699055607cc39f8b4904f90a1e14382a713dd0a1e0cc80010cce0a1c1548a4518d23cf2154c15b03890a9e49e8198852b15fc0c94287949209ce2fe881684c7138426d892a8497208c1cc839d089a2af40718b868477147450c4239930a0662119c2191a8507de193899a83c3010c40240d381a604220e9c0bb08fd07162bf8eee837b066c18741bb8bda32ca0cfc1c10379064626e8d7c8317022c4eb415f81d212340918bb30a8e34e20aec6010dd9056e30087f5075226244004113981a0acc592410d86420c4a064c5791c8d016e1ab86c51b32372c08a81131aa603246b940218bca062c0ae810d176e185c01089371772016c0868bb702ba00841038b8d1256060410d85ed04420fb45d68bd5033203d46eb8ea680b700845c6892b02b62df43de83970eee40245d140219256199402d810d176e057474a8bad091a00842ef860102b62ee43de85790c3e19dc6cf824b0fc603b491582c9046a39ea010c15d021a2edc495805b1d2a2eb4246866516fa17fc0108bb90af2187c33b8d9f0bd203b2010c3330cd60c8c33e857f1cce00846b4415b821a2edc300815e821b200c5de85f5174604345c68ba31256122c33c805b02ba3a545d6819918e203f40ad87830972148c749867b0d622a5c8f7832b094603b20adc92b02ba1ddc0a9887f152d0436495857718e2406202dc05b177219fc0c5815b176e062c2f28191171a2db415a85f524e604320a9c7770f1a054a0c8c191033e2edc2f2892b03c22df20cfc15d0c32016c5dc8e3513662ef202dc5ed00b5062e71a8bbc80b7062c5b682b500b5062e5be818b176e17940cf88ef1255067e2f287af0f3e1da45d1418b83162e3470685e51f322bdc3ea418b8b6605741db831f16da38d45de867b0316244c48f892b06563ffa02dc05b16d906567b38eea830b420c085415d830a2ef40ca8b6d02ba177c0cf867d0d2606645d180fd15e20abc2f28f6703761ac455982dd06aa03b411b8ee2837706145de815d033e19f42ef8691174624ac2458665033203f433c84bd0a4639fa0c9c67d0c020de42d6415d83262bc4157815c833f) (ReplayFast.packedGroup 6 0x306014803b004e036433e86910bbe016c07a8001018200a202dc3ad01ea0664143805b01a613047628b1f14a5034e52580d714bd016e0cc882303fe225406b8a4a804f00ec01480271fda0f241d4903d078e47e4047800b00ee016c069828704360f7a069c0f511662ab202dc0f5135a016c0318098804f03d401d8029004e26b402d80990183133c1bc40999702396462a4063899e359202dc9ad03320a1c52a8a6105960e5c2608fc8804f00ec014802700c60a1c02d83bd248e088410d8dc680c73f6401380f50cd22ce41b0835d1fa2018c04e821901a5018e7ec80f5004e2ce40e1803b011243d4111405b80760a1c10d83c3121a088a013cfd901ea00ec014802700b61d3c14381ef16720d841ae8ef502224a3202dc0f5248e441c11080b5044e25e406940279fb203d401d8029004e401c923822100c60a1c0c183bd180e25e44b585d106c20f74697805b0add018e7ec803b167202241b089791d85009e031809901ea00a410c802681333f6407a806300521d3c04481ef03ce0a4c119825515ce396458b4027804e39ca031c74f050d009e4d6821b01fa3b8476e8edb1c8a009c76f405b833a484a01dc1691fb2030428d80ab0076066459c835d154a05a47ec803b033200a4060851b01562ce41b0809900b6050c031416982d203d2031c0fd1166018c76a41698052030428d80ab0132016c01d8199064a07044348aa5028722cc4478ae6818300ec0108029018206840cc84cb027d04b64e781fb10450306014803b033203045eb851f064a04b44598000818300ec06040998076138c28f809901833ca407a819903ba2ce204cc4e30a3e03d403a8e950c320c8c01d81990cd206847fd8fcf167101d630c8323138100ee334803b0a36370c01d851b00ea07742b54075807603040bf814300ea016c014851b0156148c7eb80f501322ce447f828710460b2c2ff8168818305fc0a180750076016c014851b015615a429180f50132030447f409983fe026446f859b1dd105fe0a1803b0a363fb40bf85690ae2118c86281c3216210520bfcfd90052050c03a803b00b6146c055866923f23f3433e87fd070a1a4416485df2122022414388df05b21c943be816910460f3c52f416985b21c8c3da828702d2492c2378a62828700ec28d8075038206d42b283250cd2204433e8bfd117226fc0bc819d1d1a123a03ac03b0a3601d4055c175034215aa03acfd90076016c30a851b005203646e2866906b630f4113405b8cd208345b78615137e3f6485581090156169c28d8615096203646e282190cd22a94918835d227a15c459c8075050e016c1e140ab9fb2185428d80d91b8a086433481d1137e0d6c069403b807607a419880290d2e02ac0a181c702fe3a844d681ef077a086c7a483a91e61071e06c81c70132237c4908b4c838f3a8479f8185855e273a0a1c33103d200ec0558fd90d2e0d840a185df030a1804841810b1672237c750859110450616198803b1fb21a5c0f480ab05260614044828721161d6c1e483d302ff07e44e78d6482873f641b086910cfa050c0c28b3882870a1c3ad818281573f643348801041a2dbc06c861502120f1c055836106b62ce414381431db210a40c141438eb6302a055cfd91002083406c83c704321a5c5b781090cd2034c40780ab1aca361470c835d038d00ee01d91bc81a708ac4828ec3150500ee198861900763a5419181e91fb219a4345817f01b208242d3859d043207f41b0835504de099c22b8143050e2ce486180d30cb9050e2d38c0b07861214126810b0716050c02d41fd8cd228545ec80ab8d2e02ac3a784851aca361470c880d038f1334541417f80763a543348fd90d16079430c8323113a3fa4108802f038e00043a7848524d21d441aa82a1050102ae0f78d6480770c8c30c828f09c63a5412881e906623f643348225034219ec7fd91bd1f9e2ce410e823106aa49a48128697050e3f5420d817f0d3a00ec1e9874f180e07f421984210522351c71080ab1c4908c60148367044e0a8c31f421d83d60872112cfd9044a03648a7868b00523f6447a870117b230f41aa8226844b19ec7ec86910bbe1c04717835525323544411925b0e1d07a61988fd90cd20c9428f86e917ae07a47b28e9500e60d843fc828b1f6107a65eb80290cd21ba419881e9044a08c411ec863047108c65eb80290662147c33486e9064a04b40f48225041a039c49584cb01fa3b5a112c1f903fe4a7c46f41e9841a07a434b8ea083d307e40ff8b4d15ca3c1c59b41d181ea2b2c0c48b6e838f3fb47e68438827f03f46c2413d924239644954115864a147409681c1167101c6270847306f9018e1578ae6805300a433e8691022a0dcc03882e90bbe018c09e89dd1582039c163413d85d204f41588a58827b07fc0718742822b0dcc03880290cfa1a44300806314d62b44071867d0d22180453582e91aca136c655407180c603d408a82e9172601c46b2411580c62a4c0cc80e51725022659c8361011104466a882250442088c11990a30012265a03ac0b7005e36cc03a842f1a1903061e981ee813b1694302405b967234bc2e8402980c600a4118813c805300a4031926680530ba409e85ef00c6098c10d80dd05d23f64334805b022a08940f482210432088c14983a91cae006c00f81d1011a0274050813f02122ce47168d5b0076)) (q (ReplayFast.packedGroup 6 0xe1c334865d00960124792928b21ae3c2c421865f070216f478e414b8cf6085209fc1090a121c04830819b0685042600d867b009201340258109042a3c7a084c01b021219a40b18165027d042633d804d008e012c10a8e6080370134023804b02ea04240c1814b02fe398454c870120c2006c5c541978c2e1d5a00dc01b049d05fe916814b021205d4334817f12ea19ec7498701037a25ba0bfc14b030604244bd8e2e8297060c08481750092011c025814b033a068c54c8e4b12f640920a5c109030605d48ec867b0cd22a640a291710296006c32e8543008e01340258e610142119c23184d102fe197a0c1c4f1021248bc0ba8047021201340258e6115320c443cd417f9cd2087c72e4109864e19a40844175864e19a4084817f02ea01240258183032e23dc8a088c8832f0124026927f221d060e024804b11e2450445e417582fe0124026817511fa264c46784230e7a1e4c887896482eb05fc0ba8073040e19ec024804d009648bc1508f1e82ff05d40398669008a0124026804b030648bc78f8d1b04d205fc0e2865f0d7e253c89f89aa82ff0114334817503060124026804b02fe264c23b89b6830701a403783270a321f44810824304d614fc18b833f014505fe3318049009a012c39987730f1625b4887899882eb05941938669027f0b8435240e5827e03920abc043245d04fe193817481cb000c07288af110605a445e40e581ca05d2088c04700962352072c32102220394073813f11d2136c0ab40e5864203920abc157115e220c0b4c665008e012c92c41578222039c889813f008623da088c047009620b440f882708461cec085c71711a90396024804b111a24ec47840038006042c0bf80030216044401384bd02ae05a412f819910ba220c68680e50a2a444c46441698222009c25e8169064601d40cb818282d301240238857103e05a444941978cd20b844bf8197103634d442041978092011c0739113145a21d43bf86f91389060e024804710ce20cc4a181699a7627120abc049008e22f40ab8838822301240238111117a20e40bf815787ca21aa088c027097a19a40ab811104be26fc42e4111804e12f40ab811102fe206a088c027097a055c023804b01ce22d4088816882ff0c940bac2e1019d05a601384bd01ce444c3348a2d23aa25dc4c1887112861854713415782ae1bcc80a877902d203a437d4169833221fc46141578092011c4e283a102ad042e085887d12e6239402480470dc5050e4e288e4821723940018049009a010c4cf810b120e108c39e8793022b443c4b9410b800614741928045008e36d417088a71136112c327852a8007000c085811510a6042c0018115133e23944b980e709ae444a08ac115028620e40a1804d0956256a0aac4e9004d050e0a18199009a12ac4614143809a012488787950e7e1e443b5878f0ef2009c25e91130cd2011c38680e90846209c40d86e9223e20ca08ac11512ed04fe89d8422822b21044648e5912bd04463bf8727134d042e00189b1131e25f42498027097a012402684fd00421e5439f842301da19ec8f785230d72211a001c049008e042c08888e50006241c211873d0dee045443e89c512e504564728003120e108c39d87c5022a26ec89689ca822b0c94335810880070c7419c8507131a045443e8137220644cc2dc83170d5e000c0cf86de822b2394024804712e603a469689c482230444334825f1c4e21740248047009606640d481550de21bdc82d811511560c1c31d8806822b19a412f8e2710ba19ec8f78523117a166c461411185c219a4713811110d6206c08a8861134e40bc21141158cf647bc2918e4910e104460248047022243fc0ab411181c603a441c410b8092011c4d88021021621dc1f28846821719a4192810985c23b9206bc5171b85034e0cc87350471030690c8020811340cc6d140679caa2d82031caab1485016e0db8dd88077065c2e2402985ee009e031867d0d2200a42e7803b004e11f406c8712805300a403180d900760eb433e8691004e11f444e80d2805300a4031803b004e11f406c83ad1fb21a5c181835500b60424044806680b7009c031803b08fa03641d6867d0d22007406940299fb2018c06c83d720d200ec013847d075a1a5c02d830300520d54033c2871c0e361417183de80b7018c06c8027007611f41d6805b0e9e0002014c02920d2009c34b813e80c7009c01d80291fb246f434588110d2e11f406b80671256018c14385b7021629f2031c35101ce1dd4394806318e619e4165921a80c7018c67f8fe10181019e7ec80290076009c8de85df0d16035c34b847d00ce0a1c2db810b14c229546ab89268217086c1de8f5d00b63e3a033c2cb0cf211f407e906b00ce086c176872b0e5e3d3c3e08f3d18ad019e0338c551df6039c8348ec881af1a5c23e8021033203f491a88f51df5034e00083590e9d030606c83c717b5016e1d4867d0b9e1a42013c03b004e14740e0856517fa016c8278cfc80b73f6402d8287004e14740e08bfd064a15940da803b0cd233fc7f0857d13c626fc1ee868b02f20d9c06586ab0dfe156202dc0270a3a07045fe802901560c942b2803b0cd2045467f89bf07ba15f40bc80cb159603dc71b8226804f00ec013810b02ea0684045809f090215ba013c03b0052009c33e80d90d220eb42ef805b018207bc12584cf07cd) (q (ReplayFast.packedGroup 6 0xfa487e88f3034a22ec234802b14fe0664333803902d901ee03e823500f6299454281990cce039441b89e681cb0664542823502122a041db80e482130d7c88840e5950a08d40158a7f14ae4a0c07280af021604242ff8a488217013451b88550c3a369433f82f703ce23e43d581f109a21b62084c611134a46ea072c5790c3e17b4476407d833201f4235802b14fe013451b807b00fa07cc1918a650c2e0a0c02b80e5076e295c88f876b22b50396532819913ce2d7c2e986e313020b2408f8ffd032501f6542804d146e0664431819305ee060448880ae80f727fc0cc81f9033208f40cc802b0cce025c5af892880570424015810b008616ac07289ff138e2d7c07a807b0fe20234047807d016a0ffc0048eb11d3e09241298eac81cb000c0218a7b0056295c08589e7150a06644278a6516be04345408059032644c4072410d94ca042c0158a5713ce2a140cc81ff1ad5042e015804d146e14740e0810b021a2f542c089ff022306640268a37064a2a1453284c7008e047c09b873f1ea608e2086c10b0056295c0848a85009a28dc0cc8a7b0b5629940868111015e2f2414389ff072e11b415781f91e722f7c7a34111891a070428e832510f6095c3e487cd0a461de43c981b5097a22fa086ca7b14ca00ac2d5804d146e070428e832514ae2a141c68287200e473c2638b0f0ec9042e08580dd1502013451b81c10a3a00ac52b8a8514ca0e7c08680572332047c0218a7b19d2407c924410d821600ac67f81611502295c532839f01ba04240cc810d0b0243cc0ff8e5a821b295c53d85ab025233a2085ca851502013451b81c10a3a0c940158a5719fa05dc02b811f14ca010c53d85ab073e1d24924402b800604240268a37150a0664427810b021a27fc08a8a810222004c0154115809a28dc5eb810a822306640268a370212042c08689ff150a2a04731801305be08e46a787230e3a0b3438b905b04ba251c180410d83820c9428d8fb10c323eac039888b1eca0ae455b8c7b0e09042e28d8109009a28dc0cc8b5f021a064c18e8aa5150204440d680f5021504460868193009a28dc18e8aa50332279c731876f14c904365af89810331042e0ff8d12805700ac11c4109821240541f04109a3460662072c04d146e0c8c335861712fe29ec3c78aa50b562994246849081070aac7994081a2be29c203fcf3b015d013602682fb150101360cc8667009a01fc3f490150102034c0cc804d00fe0edc4f380811ade07cc33386990c2e19ac18f81d71f5229fa040c3b716bd01fe0cc866714ae1d9c3ea82b51c0a2922026ca85033227fc0268db7047101364ff82b303320d14333807f0d3231746b78faf0e9a1c6c393832b046a41dc13282d9029e013203fc1f9033101364f3804b85920432020c0410331012606e817a808f199434c404586de456c8a186c30a51010652b8a81150a29940ff81ca80371a8421a9215159e05f2001ce350036000c457807f1112011c6da401b80fe01044418041003601fc0248047103e069c07181510dee1d2c8f04041808a01040f981f903f6013412f88cf053e197c0c085e48083010400d82ad008e012c12d87190dee4464388878b0092013401080431192443c45e401b80fe006c001885710ca05a4435407f8092013404086f30de240543c5808300fe006c43a88c92256257a040c07f00360124023808110ea23244e2895e8103012402680810107443c27e849312b5020602282e100961e3c80a8081117a199c6f788db03e6259414f896d0d7e197a040c78b0cca1cca03fc07f008a006c001804310ba22bc010911903561bdc45e874b10f2039203fc0030092011c041807f0dc6243a03fc08300fe0b8402280810cd2000c024804d223206ac37986f7202a1d2c6f7912b069e0d2c0f982ab06561c04478831f126a0a1428185010bce3c1203fc0430106012402381090e4a1bdc03f4109808644ac49540838006006c432804310ee011433d886b09fe206a040c01b0102217433390b3084502060408049008e010c01080831255020604080450092012c88c86f120b6108c182832b117a039688c86f90f5a1c0429188c3097e37aa040c01b00060124023808110c9020e37a8422810322bc211873d0dee2714487407f938a24aa022c0450006246c00d887d00fe201c37b9119008626c203fc66711c901164cf8973003621f402480470286012402686f10f16045200dc01b009a012403f87110f16011408a899e808b010c022407f803601fc45380030222246a03fc0450086006c4cf807f0f221f144e5801b028e15cc022912d137619ac594407f803601240268114808b006c472801b13620114453801b0cce013402589cb0ee626ec1db913f12a9011600d800312360106023804b22ee042c391401b8006039400d8097003619a40a3807f010602040228049009619ec084922d027e01043808e2f042a25d479190bf1c561b2c77f841f08063c84279854b0a5e24ac010897d0e8239640d94041827e0424916801b0cf619a4024804b029605948128f1b1c561874024804b1a3225d402281750a82109c343816f00d63bfc051894d00820a7432f83811e163c6478e83470b763a3c48b4175a36a4a2c3e341658092012c09f801b0212052c4ba841f1e421aac79281a3245a19ec02285430a32059482c806b01460a6c3148f1882cb) (ReplayFast.packedGroup 6 0x52a01dc67b007100560f58924800f0ce46d5831d0176010c0e081c3000e47bc35789130075001e05d81c1013a38d402183390386010492e831d0caa13bc9328141000e007403b840116be1fc4090801501ca067c6e483b30a622e446488e591915067e19a82f7213d048671a8ca50242131462940bb813a0ce418e80bb23de074c92e8339063a02741b240bb813a0ce418e80bb033e1abc0e9c0e5188902ee19c925d063a0d9204ec67b013a47bc013855d0143009c33d82070f550276104809d03a6009c05d855d0cf618bc20680a1123e1aac6fb882f1bbd02865e0867b011a02847c184248413009c04e855d040f1a3c5a740e181c203ca04ec0bb0e020d5c41d802720c2088c8c88353118e0274437856309d102ee5e08da5040e38bc380862106a646441ab82091076250405d85cb18120002104c0a31d361e9a103cd3d004d07f65b781e5093a217a072c36101c907ee35884670d5d07c61928e512331016e19e908300b5060619c862b1e660604341418ba52e369419c8ab31b56062c6ff41ed8c920aec29e86ba83d338ac201413b8a8204ec6b341df8cea388a058c02120c602c20eec4d31971075e322917683a3199c35f413588fa38a2036c1d1184604d460e81d700da307a09acbff03ba303c23681d11846075c60f867b187a086c41a88210d1e077c09a8c1717b20ef44b589790785077e0e88c2303ae307c5ff8c1717b23d5a0eec1d7183e07745838f3b16cd07761db8aa70c2a0744611866903ae307c5ff867b027a24ac61e80431f52146c10d8c19063e371460b8bcb13520ef40918f0e83a31a040e841d783a202cc60e8c2116ce24bc5ff406d96ce01b45ff41d19c6a308a036c5750bde19dc036872b0f7a40a472785c0839719e407e87290f0240ac64d84b8827b15145538b67145e04f460b41c7a05a191c957410f8916319a044c089147231941ea810f1abd06de1e88e1081f3059c08080f88367146c19a416f8cd636b202cc1b300b205ba0d9c6170646193c7fc86591c7a195432d85e9036210cc6d482828363401c92382d682df196470b4059838a01640b781ec80b3185c32d864f1b4a1c0c02c862106460714147865504fa0aec17b842480b30c8c14786590caa1abc2ee86ad061a0cf42318e428007000c02c41a980061ada0d1c66304fd068629d87d280e7199c238807283370e646b04193856a1f54702418f8cce17fc239923682db2bb44ea40ff8336067438040e18d1e059a03dcd55184e093a007c07b009a3334070817f009a17fc0128c2d132a19ec15f907b1af60ddc040866902fe29d426788d3034e2b6428e8e93064e32540ab844b04ea05f401a800e81c30134012807b185a0ad4666867b104203843478a7511ea3b9a070c07b02fe00940268baf185a0ad42ff8667166a146c3ec8c9481031bac34d407b804a19ec499882105e2180461e807b106a29da03dcc3d010205fc5ec84bd0cf623d4070816c804b01340bf8027097a01ec5d780251742005c5d885ff077a30f46c4883480f7009c0bf804d00f629d4533801714ee2f642ff83bd14ee30f410d818e80f7013407f8cb501ce01346668027097a0b2c07e807a81ff009c00b80fe831f37043478f5a81ff05fc5ec84bd0cf623d461e80e10102333c2ff868f04363732070c2cb01fa0384073807a81c332dc10d83bd1db901ee7a78c7480eb17bc117404d8b1201ec704804d056a01340bf85f30bca49cc3b8404d8b12013403a807b04b205fc2f9839d0b2e1ee4384872701fe038457740ff82fe009c25e8259062645dc4fb4075809a1624106825902fe17cc3348c1916d60afc0b2839d1e72063c1d6823f032501360bf85f30b1219ec0268199172a2dac1ce81b1004e008447a807517420eb407f404d8b1205fc02681ff034205fc1ce85f303fe165c3db877d004e12f452e83230cf606c425b88e3094a29cc4ef823901ba147443788ad19f9068651984db0625064e4718bcc831f38fc5544183804e24ca0c0d25d1e6505fe0ba85fd05a1020e3d187d50aa60694041863082eb05a4637416f85ee24420b6c835176105a60b48b7b000205b46358601074e18840ef893d0c2e2c6a0b6c2dd18d905a60008c03002e31ac601802702d21a3c2d985ed043630f46e64169800225040c78c6a82cb0abc15a8b08819f0c84067409b88e60e6c04d874a82c338ac1fd415181ce137a0a7c3230221052e33f867b015e17b432a82f3106a1b140f390171d8e181c7bb880b1f0d01fe33d867f00fd051e79d8a8c82873cec5a1413f9e762d2a094c667100e1e4c83e811f062a045679d8b00822319ec17b80e4821b187c085c5e51e762d5a084ce35015d039633f83630cf638d441a80ae810320d4667407d8cfe194470b407b972a01367048cb4802b485c00a4041833201045af802b14ca29fc33387e90ef20202020c041150a00ac04b8d4f047206640268a37064a01ec1f48a6514fe199c40391410efa1e4c08f807d0a3e039453d84f50212069401c83ba821306640158a850082025c11c8d4f14fe450403d866707d2013451b8325023e01f428f80e514f613d440387a900721542072c5110a1e00e424d921e80fb0664015804113fe29fc03d866714ae16ac28c8581022200e46d0404180f601041db8bd50b5501ce4318de5238e1f54116863080830104039851f00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x408c805916460b740598b2080b30164050c6170001016602c80a100022c8c79d82cb22ee31fc38e8729050e0044174815b01fa19e410b82948143179402cc05905fa1a7c008867b00020cd410a8615014a02845738237055e026c021801702fe366c5c0409b802211f40108e0d1a3e026a050c011000202846db80af002e2c82057c5790376366c58e804302fd028600080110c3a187c1d38b211b6e2e0204cc5f515e901761748099050d0166350869f002219a400081190c2a027402c805d23660ce479990251aea0b4c050405d96b22bec5e98aa100ba36d202cc6a10d3e046402c809716b224f457d40598c2a004404e867b00863a34174801702fe2ae4468849317a62f742918256809748d4010401184e62e14000811b15760164606804b064e185c0088be111d60a9a008c66702362aec02c8c0d0fd61b0c3e2804b0c2e0c9c33580111896320c0898c7d10f602bc2bf8121089631da090c88705ea0e342ef845c8227046c55d804b0cce201c3d480110a3204dc0898c77148200e490c879d0aa9044e08d8abb0476012e02c8113164a07e408d8abb00b23034333869910c646147d7872717c20cac11a804b05b1004608d8abb00b23034333893f02422f8434c874d0e3600041db8b250226461483b832b034a004406e81f91add0046190851f02fa05dc7b0805702662354132823503e600442f8412182362aec00083b7025501ce11a86be80b32e1433386990e4e2e1402c8abb2256316202cc001190601645f0812918ee025c1db8a410262048463e807310f61e3405783390cfe468435785230c3a020a090c12900b22f840908096826304a402c8be1012e1f343c980730243048428c84b480e701645f08c6f18fa12442468c5880b304a463b8325170a04ac64180010cd60edc30b8c4b00e6218c30f81f3015e01645e4867f0afe3b9480380ac82573b44592412999060a5c5f0851d170a000419a8db716490486094865b127e048409b851911ba090439b845f0276028a094c121026e13ba090cb851576046e08d80e918b1046e90c8b84821735a44d08d5e81f31a3c6ac40e5868a01c407281ff021603e415a8dde81f320ec30292970cd236bc000889d04e209b41e28fe901f1042e6bb812a81cb01c4334834503320ad4072810b0f3204aa085c00103120eb40cd8df081cb068c548407f81fa065203bc0f51e86092c74c4071800201dc59b82af041a3ba40388e35198a176c2ff80e50a3a01fc03682bf04523cdc3478b3480ff17fc03b820d1dd238d4662802700fe36ea072c5ff00ee083477480711c6a3314072806d004e03d44118e990d1e3a8a072c5ff166e0abc1068ee90bb60d1407282bf04521a3c79b4077800201c471a8cc5006601dc41085df00da0ad42ed807f01cb1f6459a851b191101fe71a8cc500661a3c65588f514be03f46bc407797320b2c0388043196a38d466289670066009c25e8a5f1956000407e84930bfe072c03f86e5252e36940c5811b03da208c491833d0bb101c671a8cc50cd22e6449582cb00ee000423985ff14be0bc4038802702622b1c3478b37031204d204dc8070fd61ea43618e9c80ef000471a8cc514be24ac7ec84bd006601dc5f287ab00da0ad404d407f8002297c6618e35198a00cc6558ec111ea0ef426780fd14763baa03bc92b000212f45cc8077031e2cda03bca5f173211cc71a8cc50cd201dc2918e2f0c3a01c4563818900e63222038ce831e9a01c203bcb991c6a33142ed854f12921e8c644871f1d26208c39a406780424304076403b9a16101c6f089d8806719fc33d8e3500ce4714094803b008601dc019867b1c6a19fc0578067021626e4336804101ca039c66f8cdb00fe1f0c4e48c9081cb38d4020835113221dd203fccdf19b61b445a140778cf638d42f28067178619fc057803b00862ed401985e10c3e01fc4e482bd15f100ce71a80670076010c33d89b90cfe02bc415866d0c9600cc5e18bb50bca2dcc7e089c3160a2be403f851b0c3224d403b407fa502149c5c840339c6a02bc085803280cf00ec33d867f015e019c03f812101ca2be44e482dd16e5039601d867b008626e433f80af0af220ac33680e4824319ec5ab89c9029501fe033803b0cf604a403f85e516ae0b2c11d85d315c501fe33d803b008626e433f80af105619b40908bb51b362e42033c03b008619ec33f80af105601fc5da8fc10bca019c09f8b9080cf15e40218aa505ba2dcc5eb831d153e019c5588b60827f26d406441298cf619fc0948e35015e2e7c79d8b3a825338d401d8129008619fc33d80af1972052c0d98c8b1b363322094c67b0cfe38d40578b9f0d9e331201dce35007504560038f32821b001c736410b8aea15e467c40bb8a4a380c956901280ef34fc5b0403b8cf619fc057803b0bda01dc57c82af01761f5c086862c81770fcc0574077807619ec33f80af0bca0b740a78b72807719ec33f80af00763cec03b8b50807702ec33d867f015e00ec41580770286122c4c281470252045439981df0af2042a094c67b0cfe02bc0a1865505fa440c190813f0a4a067c1798d97057e04a43548f6e833f0bf433d867f015e050c32a8339025104862bc80e585961f8c3de8f3c817719ec33f80af105619b4325892b0bda0b2c10d8f3b1676332430f857905ba06ec3f0806d1916035c4dc4077829e) (ReplayFast.packedGroup 6 0x10c33d804b21f901ee8308e2f0cf61ac4048807b01461b2c7268fda80f738bc33d86b1013e41cc62f4023808619ec4ac811d04f6062401180d50f4a38bc830800102ae116c232807b0ada461c8f7809b075a03820abc959023a19ec13d802301aa1ac40c986bb0682067a06ac53d0341008e0c1811d008606b408e827b0086003c33d8023013a15740df86b101aa055c1788dfb1b1a13d46fa4023811e022c08e818904f6010c33d80bf0ab61ac412381f700461a3c0d7402381ea38bc007867b1076342c2c581c50b8e069c0118de0835f09ec0f3803c81cb039403641ad88f634ac8c38eb2834f27944f089db081e276208ec11d0305064e0518587247904760c9851b0d3e155c2b09061023a0004021867b1d82051c0708031075a063c692411d8326158428e851b00864a5c0e283ad0239068e6b483db1ac5066e0cc8e091045064e0c1867b0326048409588210d1e066a0cfc67b05e220840cdcecb118d064e4ac81830326010c33d819506da066c2b6853b023a00c41d692470c2e07146928583031f1a3c463411d800219ec070811d031e031a08ec00101c22f6433d811d033e04e434785cf118d067e31285cb079600f20cdc09d170506562ad80b71d5212020c9c67b047601a474983ad01e6156c2b3848120c24a5c46840f3800219ec1b680f3252e253405190251b4a0cfc17880c702cd03ce00086051d8203ca0c7c31f1225062634f8dfc82ff490451a41759c1227e20b6cb6900da48843634049a0c61cd40f9804882d3010c007404b809607a20b0c04b02c10056025801482cb012c0fe415b809628f206bc04b01ad01ee025807a82b3012c353415580960b0a0a8c04b0a69053e02581e4818f012c063414b8096462a0a3c04b0889050e0258e26827f012c4bf40ad809602b209ec04b089504e60258244826f012c1694135809626fa011c04b004504ce025823e8263012c7d4412b8096370a094c04b1d09048602581ac823b012c948411b80962e6a089c04b112d043e025924e8203012c87440cd8096033207ec04b126903660258100815f012c47d40ab809642da052c04b1ff1024602586a480ff012c32e404d8a2e003a015c04b137e070400d402580960622007c025001e01fc617802b185600040b68c308057024405780a500561474007802514660134000856901b230bc61290c9015502be0488025001e01fc617802b0a3a28cc0008c2523f202ae0558ef881230004012800f00fe30bc33b8a33097a309426480fd077a12ec3c387c10ed230c203fc0a5004a02cc026c025001e01346164025804a0292007c00f014a01345d78345016602440078ba100020d1409c80a500fe2ec2048c0a5001e01345d78091004200ac28e800117420d1409c84cf01fa03640558eed176217ac51d4091801e2e841a2813901fa0004052802b0a8a11cc1fb81af16b619ec27888f508fa34540ac404d809a029203ac5eb0001003e057800f014a02441a28075126612f401582cb021e3e8459989a709160472087c0a5068a48e2057c00f00ea024408780af167a029433d802b1d26046c64940af82fe02443338899015d043e052802b1f422cf203ac0a5009a02440908ccc801f0944052800f00e901fe33d8ec1097a17ac1de8a3b00fd02461a280a5022627dc0bf8933056629e425e80a5009a29d44fb802b012208e48b98a4f14ce043c52d4113814a00ac0bf8e93149e044c52d4075815e02941a2804d025229d403a8c10825306bc0eb4075814a199c1a285df0c0200040b282bf05e204a47b58473168a01d4671412988d24552090ce591969046e27f8c848227408c0c940af92563c2453940a59c6a05fc0528c9719723b4c66840a59372334402580a517da00ac0c48b4b176a05fc33c80af18662f5c6758cef0be61b42057c2b3012233ba052c04b005608fc8b98cea80ab11b4000402b80aa38d4089800f005501560bf812100aa38d45da4055815e015409080a5025230cc4818cb9034e046a094c4e50ce602be0908a9515b6139405788d7158504860078112823b072c38e411b82a21b9c08e41138236044c090804d19c104860528c2b004204846f7917703e62d140e28ce505ba338a090c0a518560ad4391871f0d861d14833832b204a05a430e85ff0c59044e08980a502422dac09e80e9107a3092090c11302fe11cc2ff8d80823702943ae81131c6a30cc673817f03ba1b4a089c0a515522a543338ad702fe1d9c3ea8473056a17fc31a40e380962c2a057c0e301ce2b0a052c0251c6a2ed456d892d1971028601987aa8097012c33586691a4d017644e83c480b30bdc620404b8cd20bda023ce350081004625682ea8003012c02e804700220aa4000404b8096016204dcbc10399016600885b3187a0bc441a404b802216cc0238669004e17b402589bf03de03d461e821b106a1a3c753404b82aa0042023c0a50bca0294350869f0022000408c8615008e187430f83a71701011e052805916c62b9c1598b7501360044023832b0e02148c050809700960084547863103561f7a050c0110d02010c0ba82e909262a6c31b8fbe808f029402c8b6306921d340238b768137028400080110c2a016405286810cf608545b18b5915ce17945ba82370566026c0ab804302ea0afc1b840a580b2029400086a10d3e046449e8b02814b24f434f86a10022)) (q (ReplayFast.packedGroup 6 0x44e6801b9fda038200ac67b030600d42ab855d0056006c09880cf00c200c40b88163002a044c1d84015809600ec3448035000a431c19980430cf63d9c173801500d60bc40b288c680d7036c3604061830600d42ae8557003600ec02181ce8097060c01d8689006a155c2ae853b0a7a010c051804b00d6018400d81ce80c301ac21c87f70881012e025806103061a3c002807f841a03d46d7812d1ab1018602580f5006a00ec0008005041a01c48638061021501c610680f503460186411812d0bf236ea027c0f5021602244d689cf03323c042f592411025012e30a804b009e20ec1d58005008619ec0aa814700ba053c105405d807a247c1aa82be809f060c01a90c701ea15743008f6700f5012e30a8183006a00ec00087572192038201ac1830cf61ac401d80050096013c1098035075a146c2b690e500ba20841788ac501f236bc0968ddf02662c3202ec03b0096013c1d6851b0ada1a2433d86b10ffe0d5c82b404f8306012c7b38e2f0c3a19ec358803b011640f402791ef06fe318408980f5154a027486990070ada01ec779883b06aa0562027c0430cf6022c00a804b000a208417882bf0b61012e0c18e2f00760004025868f0836059a025c1831c5e19ec01d8001104247bc0708465018d00ee02580430076060c67f8fe501ea156c717845b20c219ec35885610ace00141a08321019e3b3c0bc848f037a01fc2c5857f0c35012e021803b030633fc7f28fcd0ab638bc22d867b00961964027811b0b3e0b9c2c5404f81ea116c2ad86b10ac2159c02780cb07120174350817880bb158406c813502e242fc21f8480809f03d4358804303c243cc90a838903e210fc480404b819a01fc07b800905ad00ee025803b0306156c717845b20c219ec358856700020014021800f00ba11ec040804f085a465c218848f215e033c07f809b018e01840ba819880c3310434780851471012e025805d8cf6060c2ad8e2f08b600ec02e85610ace0654038817c8097060c0258f010cf6156c717845b0076017430e86b120c2159c2348001000a0204216843105e2026c0728061073a29a451a409b8eae162a030c83b0bbe060c7808199097a010c00780e500c21dec3da920302fd0216042809b09ea034204dc1b71c35021670583d11c29012e33d81830ab638bc22d803b00ba41843588567009611ec040804f215e0bc4620408182e6329c028848e809719ec0c1855b1c5e116c01d80050d62012c2b0856700860654240817d02e6091c19081e116de0212038c321024d017645c86bb016e33f201dc67b0306156c3588567000200ec82f805d00e217fc51c40718306001433d855b0d6238bc025845b0c3a0cac23480010086003c0cc8f0100e221b4534881323de1aec11c847b0bfe0abc0fc870b02c23dcc27a8f7480e3060c002867b0ab61ac4717804b20c2020403880d28103060c2ad8e2f0c3a11a400087230d8617fc319405d800a060c4e7805d03e6010c0078641097a35bc9578aea80bb00140c189cf0ab638bc22d8567010201742c5815d053e10ac803842d004634bc54386c7151102060c18005139e19ec2ad86b10076417c2b380010086003c040809b0be628e204dc19904722dc44f940818306001433d855b0d6200ec717804b20c201c60c0882080bb27e45a080711cb22bca01dc1830ab638bc002868f0075012e22d80bd0f4e26ba01dc1291bbe06146ac40378cce1652011c0430cf603fc90981e1156a0502002c183000a010c33d814f0046156c2b385610d6202ac02580370c2e0cd407e89a901ea3d9c82480b305e231046e08d0b0ba100de00280230ace1584055804b01ea010c2ad867b1c5e116c0a7800f00ba00dc347803b090202f483280e51ece31040cc81a701d2356201dc0230ab638bc0028561015619ec021814f00ba116c01d405d8ac20eb4627814b02420b5a025c327195d00de0118001006e208c2f980f50cf6156c358905f0ace28e40cd403781ea35a433d80230ab61ac400285611c5e116c0558037007704840254037a08203d4006918d01022412011c02317b24a5c8588197000a008c5ec929700b9008e33d80230aba1ac401b8c61063e328201bc023000a158c05580430cf6053c00081190075008e00280230a3a0c9c0558cae804700140118279015600bc13b826f04d2146c2ab898b011e19ec3588001000a03844bc8101208207642c54023800a010c33d814f0002008c07080370117005c0594023800a010c33d814f0002008c01dc0e1006f0eb401b8c4f0a36186421e402381ea0014021867b029e00042c180e10b4e042c4d685eb1ece28e454192b2800b010c0118005011e02f405a803b0a3618641c8403b8306008c00280b5017a02e415d808f0116026c8588fed078a434400e8cff0076147469b403b80860504608868f0075026e0c180010046001405a80bd01720aec04580e1075a491c803884b038a08ec14c810700f6042c4d684110c3e1c3a03dc68f1ab237845418df2800b008c1998005004e0b12002c0230cf60004002869f0d46146c2ab85611c5e01ec2328d7b01c246cc04ac15b248e228203dc69f0d460a3c199867b0d7641ec0514005800a19ec04a809f0a7607ec040807b0ada318419388b0800b0004199809b000a00641e280d5075e120407040d582560b1204dc3330cf6028c0f6907a8097) (ReplayFast.packedGroup 6 0x70428e832502ee05ac014916f00b2011a01ec45f026100be03a817080530c940e08cfd0a3a059c28e8029038222e41fa801f19fa0d54347868d026a00bc01e86c5021e0a9409c865702a222da017c20d005e185403c416b83820c9400f8367058205ac09a4173815a07e405541718c3600fc2cc8c0482d700cc746402980521d1a0b3c36b012202d413a855e80eb01d40b5857f021105660ac8d3282c73e1427a8f2682c311648774153815a24f4055414f829601ec8c2832b00661ac20a5c13f0fd21de40b3414582d20084291814e827f005c05980770e661e2c09f812b009a02b40198123231e148c358832b216904fe09f80770ece1d1401081db017104fe00b80b300ee05a400581230172058c34c400188e6000209bc4f30a4104c627983fe824f13cc0a2400f8a26003a08bc541001d040628c800e81af14540074083863e0ca202dc01f00b501960c581368087019408b4017863e005c09880210086035c05c80ad010601dc0d5902323c5020e18f80170262010c056828d01ba03948d790128087003c056882b063e005c098802101ca46bc29280bb00ee054c3d1854f1a4611a40d288bb1eca0fa406e8960802f005c07280430042020c00d80d3015a049c36d401781a6010c01084710106342401f810107d20fb400791af002e02e41ba807711ba11d4244852301ca0c2402341058356442a021c0830036034c01f8043001e041408489c30c3e2dfc056410581a600fc021800f07da020c00d857b007e020c0698043001e342447c80e50a464262041c13f0212020c30e80d3020a1ddc0b241058cfe0b9408287d502773814000408381061eec0b04083827e042430b80d3007e0c7c0418021008602440c59297001e0ffc05c810510560fb47da82f3206208d47b4832b20f60b52041c13f021219fc069810108e205c4003833923de3ccc0fd85230c92020c09d878d029505c60698471020a18c43ea877702cf034c0b2c0e5015a249c000413f81a600fc30f85790c2e0c7c6cd81bb001e04fc01041638e7e2242022c0b3007e011430e861f021219fc357832b059e306c82d816190561cca022c251025a00fc059882b015a0abc22380450036034c30a8faf1ce239d40f985df242204220aec47101a5053e8d783e2818303040a7802082b7199c3b3874503b6042a00bc31d02760ce4003801706cd05662f9800082af20ac3f541318c3204c20aacfcb019d053e71a926e803738d400d414b9c6a1612078ce3501e1018e71a8062828f38d442441439c6a30020a0ce3516a504ce71a850c825b38d448c41299c6a394a093ce352501048671a8bf6823b38d46df411b9c6a3532089ce351481044671a8b5e821738d456441079c6a1b82082ce350b19040e71a8956820338d447340ff9c6a228a07ece35123903e671a8cb081ef38d45f540f39c6a3362072ce351755038671a8bd081b738d461a40d99c6a322a06ace35165d034e71a8b9081a338d464840cf9c6a3052066ce35193d032e71a8952818f38d455f40bf9c6a2b7205ece35151902e671a8b72816738d45b040ad9c6a2e7a055ce351675028671a8b50813b38d4589409b9c6a22a2045ce3517c5022671a8b00810b38d45f340819c6a2a8a03fce35168501ee71a8af880ef38d454f40719c6a2b52035ce351599018671a897080bb039c4c040139c6a004c8b9801a809f0bdc050404b85ee0432020c72120cd00fe71a85e50596337c664899d008100ee0a1800e806b0fa4018c50b001d00ae2ff800080470e5c000401f8a3a0cd400280251c6a0eb40b586090206384a00ece350205006e0208bc31e12331200cc69f0e420a9a00bc649022207ea00acd09072a2b7c781400b8c32146c05240058306000401d801701c2005401a8005218a007c0058383003219ec105803d0796043c8124019830600d4862800b003e432400a80050d1e18042e7820f118d005600b80350076060c00080e1002a00648624015866600d429e853b014602d400b81830aba00ec000800501c24324862801f003a002c67f802302e60054038820b02b900560c18035002e00ec00080e1218a33fc8648015000a1a3c3008d59041a04b403b4017800a005400d91ab011a005a00dc01b002a060c8219007006a15740118172802f060c00a83ad248e006c63180352086155c2ae853b0a7a00ec00280430cf6028c00b82bf017e00c408080b3041619ec48f8583037a2d1c350818f03c5005e00a83ad0036410c33d8cfd002e2ae4018815a8037060c01a8015200e041482183ad218e157401d80050086006c046803f00962004015404b903a26f201fc08d103a0eb482190d3017e0afc015c67b002e051c03d805d1075006e00a8c63006a14ec29e80a3030600d42ae80150076001480390c70aae19ec08292470666006c350802b1b4a0cec25883690b061a3c08990d3007900ae35083ad20860004173807b009d006e00a8183006a401c1d68557008619ec48980910b3e06c40564015830600d42ae853b00760014344804b011a0ccc00a801b007e00ac7f186a10c2a1024178807e8057006c01a804306f5006e00a804b030600ec01a85570aba14ec00080430056006c21b402b811a000433d86a1122626a400d80f5000212bc00583c501c10056025808d030600ec34480350aae0054015861501e500ae00a81830076))) (q (q (ReplayFast.packedGroup 6 0x16c15780430f9e1c6c13080570061010e0b4803f007a034c1f68001046e0bf444f8fb50212187433f9297201a08540988f6306aa3d7a01ec001046e00240b482fd0e6a261c391832b0f8a227c084900d0c3a3ed403e402d801205a4000807b01aa03fc01e873507da1c8c38e80030f8a1e2c05e860d064a14740e0864309ee13f4291811f0059010605a8020802b01d406940018002005402080d3127a0352020c04b00820afc1798d210fd61b0c09d40418556045440a401580020052018d199156e049a00ac089127a02ca000c001011602cc333801501c21fac3618017856a04ea00ac00110520c8c00a80590cfe4a5c3ff81ed0ec5005601f8001011600540768471064603dc00b8085003604843f2401781ee03b408c8101023a340a00ac0b3010a010408e81c6800300fc00b8667002a045415c80310002042455c865500e639ea000c0170002043408a82bb0672010c33f808f05ca0ed430e894d0f8a067408b8dd1046a3ed40494031a432005a00ac001002e199c01f805102d21a643938097018200541f48e810002005c333815b110e008c0354015800205a406080170cce1a6439388070f5200cc033815b021611c40358053217a07cc00a8031013e003a00ac017059600040358667100e1df424491d700e21354084929d23ce00541c68bc8813f0c7c34f82ef0d620aac188827c80cf3a0400b4051807e019c0008017026e0c7c0288119003501462c4805080cf000400b8667007e019c30b801b012e02461f68090812f024c90c40918af600cc35681070249019e18f80910a36019a049c0d901d2031a022c2030089023e35686210d7500f60b4861d007a002407d810911f24034291832b007e0fb4166898705b608dc38e8d1d00fd00f60b484050c3a199c17e803f07da187c084867f11f2403410a803d06560afc40a8fcb1ebe08dc04e408d8cfe0422041c07b05fa0112040c82b0fd21de40b2402f815a46bc0174075817201dc0a785230209019e415801901ae019c06980b9029e041c291808280cf035c415803300321a7c16580750036019c01f80cf021601b41f6848d010204242bf929702de04c41798eb6810315e4418887a80eb0b2c00c80750102174c063408180ea0e7c06b882b0fd61ed43b5803f07da4a148a48627051101d616580d710560064351869f00d601b403080d90e6602a46f387eb205a1eec0a181f3040a1dac06f803f0eaa15dc1f691cd03aa08d41c980ef0505019e85e81f3003220ac34c87271d021fac36187330f761a7c01f806701b20fb443d8109242201541d140678fd61dac07480c700aa008c8a44053817e148c26a854e8083020407480848033147441586990e9a1fac361803300a60064036804112550066080801910561ccc3c5806700e9014e28e810110561ccc3c58067003201d4029408782ba0082029c4711255006628e882b0fd61b0c34f80530a3e1a8c069808b019e0334019808702260062043c51f01a61a7c029808b0266218a01bc023006d019e29180330d620cac415851d02021a7c02986a300ce021c29280db01da0a9c01040878d3e014c35180e501ee0a9c0b640678d321c9c399905b010e149406d8067016202841298fca810f03940b6807f0566373a041cfbf007d01f606a80d31b6e022a016c02d0a3a07048cc915106fd01be000801280d3000404b405380020c8409e8096800300fc00b800100a31ce400d40378dfa121a003c8cd01a1000630b8007014a0404019800123dd001e1798051064200dc00080070c2e005c01f8053011e027c6bd827d050a08d4037806903a20422034c3b70cfe2f244a690810bed014e02883210c2e014c03e828480a7185c01b800100a2014c1db81310642001c09e80690906028c097811302c63e0203ec3210c2e014401b8001076e04c409e8017007e0aac7968083065601f435840838cce05546e783ed1196036a029c321027a023436a833f04fa020c14e86550d69014600b81f32179001e30b8051010e024c0298d6705890006190861700020e34291813d002e199c01f83b7000e036408d8486800f0fb48bc8887125500061db832100020ce408a800700664a3c0fd80b70c9235d40878bc8800300fc00083ed076e0c8430b813d026a015c08984130ed6055a09ac001076e00f41908617027a0bcc09a40018642185c09e83b7002e199c01f8001019e187c084857f08ba044c2504135880e45fc0b040378642040408c400180560edc0668523002e00dc067811503220aac00087dc821f0cdc0ce890b0eda0c5a014c033016a05a400f80c701b200a40af808a80b3042400480b5187e00fa005c0590016042400d800905f2471400d8109028201ec8b082af1f2d016600d80590212002417c80b480b3042402c80fb8c3e00fa02cc009003604248e2814122c21ec43ea854900f6016431940b780661aba05ac01f1056052a03cc0f509da0c6475d407592ba00fa017c0231cf100a6019818b1e660ce415c891e80130024002811080130374014801f038214741928cfd0ada02dc0da813502ce10c403c8aff001200bc3478bdf01f500be28e81c10052037467e832502ee14740e0856d016e007c09a843100f2002457f842d232e2f7c240892308b60adc30d802f0b5a23e4303405980aa034a014c005064a070406e8cfd005202d43b1402981ba) (ReplayFast.packedGroup 5 0x1ac00180010a8a003c00c882b0e66416c3f490150066252478185230d620cac187401d800600042a2800f000e006423882cd10561d9c3d187e90ef200cc25f848b253a261400d80530d5a1ac430e832b007e007c8d380bc803303640c880932025001e41587670f461fa439687eb0d860054192800f008e001c00e80d2800f011c000800700ba05cc4314007807e000c00780150a8a001c0698087015a1b74681803b0c2e006c8b38c50800f000c007882b00021514399878b0fd21de480a8de50f06236c614898110c6006c0fa8a190202041c29284f91f3a482c06183f101960644003801903520c6c2bc91a90ea60f32007c82b0006000407c80e501a211c4007803e803f000c2388617002a00044158de50faa0c8c01982fd238e18c42ef82ab19960a84439827c803b000c26580150a8a000404386c907c6069429182cf20560cac1df401981b206448f380d0802f020406940158006151441588070f52005c0698015015a00bc00c8037004612240a28035110d005e01f8017003600740ac4017800220ac0018545022600fc00b800f00720b3481680dd00da20ac3f586c30ed63c0c1ba81a500d6006400f80ab064e185c745817d054e047c02b83472282182c88f401f90561fa480a906304a205ca007c73320b61fa43bc87eb0ed600dc37e80231e0625246a28a5d110e105c8f38e79030e029c29180eb07d20fac29984890f2e003c366811f1ea6017a00bc82b019e00ac4044003807e00b400b80410062016400181030ffe00a2001c033003e00240b48001008601ac0308002808705a4000815f003e01c401ece59008d00c600b802d0062000401f80cd007a0424079861f0af224ac30b8041059a199c245867503be1efc38e87c9019200ec7f580be807b00b401880170cfe033430b83231256000417e847d0226008c2738039012a3e2a018c001005a005c020803f0132006a00bc02d002e00fc018801b1a1200f40488168807b000404c80d28063000411d803101a6024c4c04031847605a4000803f00620424415814b0afe185c3f588730ed616bc1c68055229100c60b483ed0002187c43d87c5076a1fac03b86390749005e01080db076a1b0c00b80cc805b000417e802d028e000401e803101e22602018c03d02d200fc00082370cce0ed46f2914112721a6438b87c50e8a0cac39380311f6a184406580cf07de0cbc46a907704021fb201ec0b902d200fc06983ed00020bf4096807b1056450c8c2832b006100b601f8001005a00846db80a08063187430f808d0d5d00b6000803f02d200b411b803d01a600c403b8123195100c601f8001046e05a417e851d0382)) (q (ReplayFast.packedGroup 4 0x1fa008c00f022200340b48007008e00cc00880f702d2004e0af8070802302140368b8f00d5003e003804701f2000c0128013002100360038047001a003c034801180ba03da007c00701e6011c00680e709ae003c02780f50392018c2758e90801f001c07b804700ba003607c8007808e199c0018007001a00f4495800f076e2f5c0558c9d00d9003e003803d1256011c490806a801b011c00d8e59000e13ac18c8047006624ac006811101ea04a403589811d221fec042838f039100360018069010a260443185a101ba07cc022905b02f602aa005c0030a3602bc03286150015001e27680070013044417b8078800f000c003894508d2146c2b585230632011c012800902d2041c2284009808e199c00480e701e201b48c28a690656187405b4007863200cc00181a509da001c0e08025001e000c28d86b10f4a1ab4195800d01fa026c30e834c801f0c6400381c10006009427680330a763f5c3448377061620547b6400789da044407a8d648007005c000898100061514000800f000e0064238882b0ece1e8c00885230aa6069400e806b0e66416c3f586c3002a05241e0832b016e187431882ab06ce0c8c0a94011803e001c00e806b000600042a2800f00320b3441587e90e5a00cc358832b0cf242d44c081490022442a00fc007003a) (q (ReplayFast.packedGroup 3 0x2001c001004e001427440018012001c056807b105600040018033010602cc172806f0c3a039403b800b004246bc05d804d015e185401f801b22ce0312004c0070002000c095882b0a3e04fa000c009001a0bf4000400d801a000c00786670e661a6482d87270022004c024809c8027003c768800c8023003433381b9001f0034070800f127a0222007c14d0005003600680b3001a00060378000801b02e4196882b0e6642d482d811f1f3e08d40068003126221640d2885a801b02e4415832d230a01ea003c00f001a00440058169000e00cc07b801301f100460078111001a001c02380030022038c038816d031a) (ReplayFast.packedGroup 0 0x3000a3f64000400380060bc2002c4e9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30340 : (runProg 6 (evenMask 217) (s30340,get4 s30340 0) p30340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h27 h28 h30 h46 h54 h56 h61 h64 h68 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30340 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R (R Z4785 u76 76) u90 90),Z881,Z881⟩,⟨(R Z1922 u117 117),(R (R Z5589 u100 100) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2694,(R (R Z6849 u4 4) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z308 7),(R Z4190 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1126,(R Z4892 u76 76),Z1126,Z1126⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5700 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3071,Z7055,Z3071,Z3071⟩⟩,⟨⟨(R u27 Z512 27),Z4403,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5233,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2323,(R (R Z5961 u4 4) u68 68),Z2323,Z2323⟩,⟨Z3472,(R Z7297 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z4598 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R (R Z5358 u90 90) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R (R Z6758 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R Z7754 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4818 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1955,(R (R Z5613 u106 106) u117 117),Z1955,Z1955⟩,⟨(R u127 Z2868 127),(R (R Z6870 u4 4) u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4239 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z4967 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u46 46),Z5741,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3208 126),Z7091,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z605,(R (R Z4474 u100 100) u106 106),Z605,Z605⟩,⟨(R u126 Z1536 126),(R Z5253 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2396 u106 106),(R Z6493 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3566,Z7338,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),Z4644,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1730,(R (R Z5382 u90 90) u107 107),Z1730,Z1730⟩,⟨Z2596,(R (R Z6786 u4 4) u68 68),Z2596,Z2596⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4019 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R (R Z4842 u76 76) u100 100),Z1051,Z1051⟩,⟨Z1976,(R Z5655 u100 100),Z1976,Z1976⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4278 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5012 u106 106) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2244,(R Z5772 u106 106),Z2244,Z2244⟩,⟨Z3333,Z7146,Z3333,Z3333⟩⟩,⟨⟨Z647,(R Z4518 u107 107),Z647,Z647⟩,⟨(R u127 Z1595 127),(R Z5279 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2443 127),(R (R Z6724 u4 4) u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3613,Z7520,Z3613,Z3613⟩⟩,⟨⟨Z800,(R Z4696 u117 117),Z800,Z800⟩,⟨Z1788,(R (R Z5404 u90 90) u117 117),Z1788,Z1788⟩,⟨Z2635,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2635,Z2635⟩,Z3789⟩⟩,⟨⟨⟨Z269,Z4067,Z269,Z269⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4863 u76 76) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5675 u100 100) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6976,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z450,(R Z4305 u90 90),Z450,Z450⟩,⟨(R u27 Z1355 27),Z5049,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2260,Z5817,Z2260,Z2260⟩,⟨Z3424,Z7223,Z3424,Z3424⟩⟩,⟨⟨Z683,(R Z4560 u106 106),Z683,Z683⟩,⟨Z1649,(R Z5338 u90 90),Z1649,Z1649⟩,⟨Z2491,(R (R Z6742 u4 4) u68 68),Z2491,Z2491⟩,⟨Z3666,Z7638,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z843 65),(R Z4745 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1839,(R Z5530 u100 100),Z1839,Z1839⟩,⟨(R u56 Z2667 56),(R (R Z6830 u4 4) u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R (R (R Z4789 u76 76) u90 90) u106 106),Z909,Z909⟩,⟨Z1928,(R Z5593 u100 100),Z1928,Z1928⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z6856 u4 4) u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4203,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z4927 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5711 u106 106),Z2083,Z2083⟩,⟨(R (R Z3097 u28 28) u64 64),Z7063,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4416,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1475,Z5239,Z1475,Z1475⟩,⟨Z2336,(R (R Z5998 u4 4) u68 68),Z2336,Z2336⟩,⟨Z3515,Z7309,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4608 u107 107) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R Z5364 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R (R Z6762 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3722,Z7799,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3996 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z974 20),(R (R Z4822 u76 76) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1961,(R Z5623 u107 107),Z1961,Z1961⟩,⟨(R u56 Z2888 56),(R (R Z6876 u4 4) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z4983,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2162 u46 46),(R (R Z5754 u106 106) u107 107),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u127 Z3256 127),Z7107,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z620,(R Z4486 u100 100),Z620,Z620⟩,⟨(R Z1547 u90 90),Z5261,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2405,Z6653,Z2405,Z2405⟩,⟨Z3572,Z7442,Z3572,Z3572⟩⟩,⟨⟨Z771,Z4655,Z771,Z771⟩,⟨Z1744,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1744,Z1744⟩,⟨Z2607,(R (R Z6793 u4 4) u68 68),Z2607,Z2607⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4024 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z4847 u76 76) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5659 u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6919,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4283 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5016 u106 106),Z1235,Z1235⟩,⟨Z2248,(R (R Z5784 u106 106) u117 117),Z2248,Z2248⟩,⟨Z3341,Z7163,Z3341,Z3341⟩⟩,⟨⟨Z653,Z4528,Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5288 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R (R Z6729 u4 4) u68 68),Z2461,Z2461⟩,⟨Z3617,Z7548,Z3617,Z3617⟩⟩,⟨⟨(R Z807 u76 76),(R Z4714 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5413 u90 90) u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2644,(R (R Z6813 u4 4) u68 68),Z2644,Z2644⟩,Z3805⟩⟩,⟨⟨⟨Z287,(R Z4082 u106 106),Z287,Z287⟩,⟨Z1108,(R (R Z4869 u76 76) u107 107),Z1108,Z1108⟩,⟨Z2030,(R Z5681 u100 100),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7016,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,(R Z4375 u100 100),Z459,Z459⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5197 u90 90),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),(R Z5824 u117 117),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107)⟩,⟨Z3437,(R Z7249 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z690,(R Z4570 u106 106),Z690,Z690⟩,⟨(R Z1657 u128 128),(R (R Z5343 u90 90) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2501 u128 128),(R (R Z6746 u4 4) u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3674,(R Z7691 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4768 u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5552 u107 107),Z1871,Z1871⟩,⟨(R u56 Z2671 56),(R (R Z6835 u4 4) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3895 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4793 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1947 u54 54),Z5603,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6860 u4 4) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4218 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R (R Z4942 u90 90) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),(R Z5723 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3118 u128 128),Z7078,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z550,(R Z4434 u107 107),Z550,Z550⟩,⟨Z1487,(R Z5243 u117 117),Z1487,Z1487⟩,⟨(R Z2346 u125 125),(R (R Z6021 u4 4) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3527,Z7327,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z733 71),Z4624,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1717,(R Z5371 u90 90),Z1717,Z1717⟩,⟨(R Z2582 u54 54),(R (R Z6771 u4 4) u68 68),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3738,Z7851,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4006 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R Z4829 u76 76) u107 107),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1966,(R Z5628 u117 117),Z1966,Z1966⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z6881 u4 4) u68 68),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4265 u90 90) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1196,(R (R Z4993 u100 100) u107 107),Z1196,Z1196⟩,⟨Z2202,(R (R Z5759 u106 106) u107 107),Z2202,Z2202⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7122,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,(R Z4492 u100 100),Z629,Z629⟩,⟨(R u27 Z1558 27),(R (R Z5268 u106 106) u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2426 u63 63),(R (R Z6716 u4 4) u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3578,Z7497,Z3578,Z3578⟩⟩,⟨⟨Z778,Z4667,Z778,Z778⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5392 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2612,(R (R Z6797 u4 4) u68 68),Z2612,Z2612⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z4852 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R (R Z5665 u100 100) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6926,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4292 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5023 u107 107),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2252,(R Z5794 u107 107),Z2252,Z2252⟩,⟨Z3380,Z7176,Z3380,Z3380⟩⟩,⟨⟨(R Z673 u30 30),(R Z4540 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1633,Z5296,Z1633,Z1633⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6734 u4 4) u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3633,(R Z7590 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z811,(R (R Z4735 u76 76) u90 90),Z811,Z811⟩,⟨Z1821,Z5519,Z1821,Z1821⟩,⟨Z2658,(R (R Z6818 u4 4) u68 68),Z2658,Z2658⟩,Z3823⟩⟩,⟨⟨⟨Z291,(R Z4087 u107 107),Z291,Z291⟩,⟨Z1115,(R (R Z4874 u76 76) u107 107),Z1115,Z1115⟩,⟨(R u56 Z2044 56),(R Z5687 u100 100),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3021 57),Z7039,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4383 u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5201 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5841,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3451,(R Z7255 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z695,(R Z4581 u106 106),Z695,Z695⟩,⟨(R u1 Z1672 1),(R (R Z5348 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u128 128),(R (R Z6750 u4 4) u68 68),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3690,(R Z7695 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z859,(R Z4773 u76 76),Z859,Z859⟩,⟨Z1888,Z5567,Z1888,Z1888⟩,⟨(R u56 Z2677 56),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3974 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R (R Z4814 u76 76) u100 100),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1951,(R Z5609 u106 106),Z1951,Z1951⟩,⟨(R u126 Z2818 126),(R (R Z6865 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4224,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z4946 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5732,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7085 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4462,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1498 u125 125),(R (R Z5249 u100 100) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2384 126),Z6245,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3533,Z7332,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z742 71),(R Z4635 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R (R Z5376 u90 90) u106 106),Z1724,Z1724⟩,⟨Z2587,(R (R Z6780 u4 4) u68 68),Z2587,Z2587⟩,Z3753⟩⟩,⟨⟨⟨Z88,(R (R Z4011 u76 76) u106 106),Z88,Z88⟩,⟨Z1038,(R (R Z4838 u76 76) u100 100),Z1038,Z1038⟩,⟨Z1972,Z5645,Z1972,Z1972⟩,⟨(R u57 Z2936 57),(R Z6891 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4272 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z4998 u100 100) u117 117),Z1210,Z1210⟩,⟨Z2212,(R Z5766 u106 106),Z2212,Z2212⟩,⟨Z3321,(R Z7132 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z637,(R Z4505 u100 100),Z637,Z637⟩,⟨(R u127 Z1583 127),(R (R Z5273 u106 106) u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2431,(R (R Z6720 u4 4) u68 68),Z2431,Z2431⟩,⟨Z3593,Z7514,Z3593,Z3593⟩⟩,⟨⟨Z788,Z4685,Z788,Z788⟩,⟨Z1768,(R Z5398 u90 90),Z1768,Z1768⟩,⟨Z2623,(R (R Z6802 u4 4) u68 68),Z2623,Z2623⟩,Z3783⟩⟩,⟨⟨⟨Z262,Z4056,Z262,Z262⟩,⟨Z1088,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R (R Z5670 u100 100) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z6949 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4297 u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5030,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2256,(R Z5800 u107 107),Z2256,Z2256⟩,⟨Z3386,Z7213,Z3386,Z3386⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4554 u106 106) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1640,(R (R Z5328 u90 90) u100 100),Z1640,Z1640⟩,⟨Z2484,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2484,Z2484⟩,⟨Z3651,Z7614,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z825 1),(R Z4740 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,(R Z5524 u100 100),Z1829,Z1829⟩,⟨Z2663,(R (R Z6822 u4 4) u68 68),Z2663,Z2663⟩,Z3829⟩⟩,⟨⟨⟨Z296,Z4103,Z296,Z296⟩,⟨Z1121,(R (R Z4879 u76 76) u117 117),Z1121,Z1121⟩,⟨Z2058,(R Z5693 u100 100),Z2058,Z2058⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7047,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4392,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5206 u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5858 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,Z7274,Z3458,Z3458⟩⟩,⟨⟨Z702,(R Z4592 u107 107),Z702,Z702⟩,⟨(R u65 Z1689 65),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z7742 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z875 20),(R Z4778 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1908,Z5579,Z1908,Z1908⟩,⟨(R u20 Z2682 20),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R (R Z4786 u76 76) u90 90),Z882,Z882⟩,⟨(R Z1923 u117 117),(R Z5590 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6850 u4 4) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4191 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1127,(R Z4896 u76 76),Z1127,Z1127⟩,⟨(R Z2080 u120 120),(R (R Z5703 u100 100) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3092 u64 64),Z7056,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z515,Z4404,Z515,Z515⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5235 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,(R (R Z5962 u4 4) u68 68),Z2325,Z2325⟩,⟨Z3475,Z7298,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z710 7),(R Z4599 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R (R Z6759 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,(R Z7757 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3986 u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4819 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1956,(R Z5615 u106 106),Z1956,Z1956⟩,⟨(R u127 Z2869 127),(R (R Z6872 u4 4) u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4245,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z4977,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u46 46),Z5745,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3209 126),Z7093,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,(R (R Z4475 u100 100) u106 106),Z609,Z609⟩,⟨(R u126 Z1541 126),(R (R Z5254 u100 100) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6509,Z2401,Z2401⟩,⟨Z3568,Z7340,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),Z4650,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1731,(R (R Z5383 u90 90) u107 107),Z1731,Z1731⟩,⟨Z2598,(R (R Z6788 u4 4) u68 68),Z2598,Z2598⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4020 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R (R Z4843 u76 76) u100 100),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z5656 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6901,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4279 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),(R Z5013 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2245,(R Z5774 u106 106),Z2245,Z2245⟩,⟨Z3335,Z7147,Z3335,Z3335⟩⟩,⟨⟨Z649,(R Z4519 u107 107),Z649,Z649⟩,⟨(R Z1600 u91 91),(R Z5283 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2449 u107 107),(R (R Z6725 u4 4) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3614,(R Z7523 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z804,Z4701,Z804,Z804⟩,⟨Z1791,(R Z5406 u90 90),Z1791,Z1791⟩,⟨Z2637,(R (R Z6809 u4 4) u68 68),Z2637,Z2637⟩,Z3792⟩⟩,⟨⟨⟨Z270,Z4068,Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4864 u76 76) u106 106) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z452,(R Z4306 u90 90),Z452,Z452⟩,⟨(R u27 Z1358 27),(R Z5052 u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2261,Z5818,Z2261,Z2261⟩,⟨Z3425,Z7227,Z3425,Z3425⟩⟩,⟨⟨Z686,(R Z4564 u106 106),Z686,Z686⟩,⟨(R Z1654 u128 128),(R (R Z5340 u90 90) u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2493,(R (R Z6743 u4 4) u68 68),Z2493,Z2493⟩,⟨Z3670,(R Z7646 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R Z4746 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u4 4),Z5540,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2668,(R (R Z6831 u4 4) u68 68),Z2668,Z2668⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5594 u100 100) u117 117),Z1931,Z1931⟩,⟨Z2735,(R (R Z6857 u4 4) u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),Z4211,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z4931,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5715 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3106,Z7070,Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4422 u100 100),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1476,Z5240,Z1476,Z1476⟩,⟨(R Z2342 u125 125),(R (R Z6001 u4 4) u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,Z7320,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R Z4614 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z5365 u90 90),Z1706,Z1706⟩,⟨Z2563,(R (R Z6764 u4 4) u68 68),Z2563,Z2563⟩,⟨Z3733,Z7808,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z977 20),(R Z4824 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1962,Z5625,Z1962,Z1962⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z6878 u4 4) u68 68),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4259 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z4989,Z1182,Z1182⟩,⟨Z2194,(R (R Z5755 u106 106) u107 107),Z2194,Z2194⟩,⟨(R u127 Z3257 127),(R Z7108 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z621,(R Z4487 u100 100),Z621,Z621⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨Z2406,(R (R Z6713 u4 4) u68 68),Z2406,Z2406⟩,⟨Z3574,Z7464,Z3574,Z3574⟩⟩,⟨⟨Z774,(R Z4659 u117 117),Z774,Z774⟩,⟨Z1757,(R (R Z5388 u90 90) u107 107),Z1757,Z1757⟩,⟨Z2608,(R (R Z6794 u4 4) u68 68),Z2608,Z2608⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z4849 u76 76) u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5661 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6920,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4284 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5017 u106 106) u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2249,(R Z5789 u107 107),Z2249,Z2249⟩,⟨Z3372,Z7164,Z3372,Z3372⟩⟩,⟨⟨Z654,Z4531,Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5290,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R (R Z6731 u4 4) u68 68),Z2463,Z2463⟩,⟨Z3618,Z7567,Z3618,Z3618⟩⟩,⟨⟨Z808,(R Z4715 u117 117),Z808,Z808⟩,⟨(R Z1817 u107 107),(R Z5511 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2645,(R (R Z6814 u4 4) u68 68),Z2645,Z2645⟩,Z3806⟩⟩,⟨⟨⟨Z288,(R Z4083 u106 106),Z288,Z288⟩,⟨Z1112,(R (R Z4870 u76 76) u107 107),Z1112,Z1112⟩,⟨Z2041,(R Z5682 u100 100),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7026,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z460,(R Z4376 u100 100),Z460,Z460⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5198 u90 90) u106 106),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5826,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3443,(R Z7250 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z691,(R Z4571 u106 106),Z691,Z691⟩,⟨(R Z1658 u128 128),(R Z5344 u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2503 u128 128),(R (R Z6747 u4 4) u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3675,(R Z7692 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z853 65),(R Z4770 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,(R Z5557 u107 107),Z1874,Z1874⟩,⟨(R u56 Z2672 56),(R (R Z6837 u4 4) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R (R Z4794 u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5604 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6861 u4 4) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4219 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z4943 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3119 u128 128),Z7082,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z553,Z4447,Z553,Z553⟩,⟨(R Z1495 u125 125),Z5245,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2347 u125 125),Z6114,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3528,Z7328,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z736 71),Z4627,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1718,Z1718⟩,⟨Z2584,(R (R Z6772 u4 4) u68 68),Z2584,Z2584⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4007 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z4830 u76 76),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1968,Z5630,Z1968,Z1968⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R Z6883 u4 4) u68 68),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4266 u90 90) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1197 56),(R Z4994 u100 100),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2207,(R Z5761 u106 106),Z2207,Z2207⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7123,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,(R Z4494 u100 100),Z631,Z631⟩,⟨(R u27 Z1559 27),(R Z5269 u106 106),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2427 u63 63),(R (R Z6717 u4 4) u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3579,(R Z7502 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z780,Z4668,Z780,Z780⟩,⟨(R Z1763 u106 106),(R (R Z5393 u90 90) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2613,(R (R Z6798 u4 4) u68 68),Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4043 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4853 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R (R Z5666 u100 100) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6934,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4294 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5024 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z5796 u107 107),Z2253,Z2253⟩,⟨Z3382,Z7203,Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4545,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1635,Z5301,Z1635,Z1635⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6735 u4 4) u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3644,(R Z7595 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z4737 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R Z5521 u100 100),Z1823,Z1823⟩,⟨Z2660,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2660,Z2660⟩,Z3826⟩⟩,⟨⟨⟨Z293,(R Z4088 u107 107),Z293,Z293⟩,⟨Z1116,(R Z4876 u76 76),Z1116,Z1116⟩,⟨(R u56 Z2047 56),(R Z5688 u100 100),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7040,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4384 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5202 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨Z3454,(R Z7256 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z699,(R Z4583 u106 106),Z699,Z699⟩,⟨(R u1 Z1674 1),(R Z5350 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,(R (R Z6751 u4 4) u68 68),Z2507,Z2507⟩,⟨Z3691,Z7721,Z3691,Z3691⟩⟩,⟨⟨Z864,(R (R Z4774 u76 76) u106 106),Z864,Z864⟩,⟨Z1893,(R Z5568 u117 117),Z1893,Z1893⟩,⟨(R u56 Z2678 56),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3975 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z4815 u76 76),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1952,(R Z5610 u106 106),Z1952,Z1952⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6866 u4 4) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4227,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z4947 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z5733,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z7086,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4463,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R Z1499 u125 125),(R Z5250 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6269,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z7334,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),(R Z4636 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1725,(R (R Z5377 u90 90) u106 106),Z1725,Z1725⟩,⟨Z2589,(R (R Z6782 u4 4) u68 68),Z2589,Z2589⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4012 u76 76) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R (R (R Z4839 u76 76) u100 100) u106 106),Z1041,Z1041⟩,⟨Z1973,(R Z5648 u117 117),Z1973,Z1973⟩,⟨(R u57 Z2937 57),Z6892,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4274 u90 90) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R Z5000 u100 100),Z1222,Z1222⟩,⟨Z2213,(R Z5768 u106 106),Z2213,Z2213⟩,⟨Z3323,(R Z7133 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z641,(R Z4506 u100 100),Z641,Z641⟩,⟨(R u127 Z1588 127),(R Z5275 u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2435 127),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3594,Z7515,Z3594,Z3594⟩⟩,⟨⟨Z794,Z4687,Z794,Z794⟩,⟨Z1770,(R (R Z5399 u90 90) u117 117),Z1770,Z1770⟩,⟨Z2629,(R (R Z6804 u4 4) u68 68),Z2629,Z2629⟩,Z3784⟩⟩,⟨⟨⟨Z265,(R Z4058 u90 90),Z265,Z265⟩,⟨(R Z1097 u30 30),(R (R Z4860 u76 76) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2013 71),(R (R Z5672 u100 100) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z6951,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R (R Z4298 u90 90) u117 117),Z436,Z436⟩,⟨(R (R Z1311 u28 28) u30 30),Z5034,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2257,(R Z5805 u107 107),Z2257,Z2257⟩,⟨Z3390,Z7219,Z3390,Z3390⟩⟩,⟨⟨Z679,(R (R Z4555 u106 106) u107 107),Z679,Z679⟩,⟨Z1643,(R Z5332 u90 90),Z1643,Z1643⟩,⟨Z2485,(R (R Z6739 u4 4) u68 68),Z2485,Z2485⟩,⟨Z3653,Z7616,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4741 u76 76) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1830,(R Z5526 u100 100),Z1830,Z1830⟩,⟨Z2664,(R (R Z6825 u4 4) u68 68),Z2664,Z2664⟩,Z3830⟩⟩,⟨⟨⟨Z297,(R Z4108 u117 117),Z297,Z297⟩,⟨Z1123,(R Z4881 u76 76),Z1123,Z1123⟩,⟨Z2071,(R (R Z5694 u100 100) u117 117),Z2071,Z2071⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7048,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4396,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5223 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3469,Z7283,Z3469,Z3469⟩⟩,⟨⟨Z703,(R Z4594 u107 107),Z703,Z703⟩,⟨(R u65 Z1692 65),(R (R Z5355 u90 90) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R (R Z6755 u4 4) u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3712,(R Z7743 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z877 20),(R Z4779 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1919,(R Z5582 u117 117),Z1919,Z1919⟩,⟨(R u56 Z2683 56),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R (R (R Z4787 u76 76) u90 90) u100 100),Z884,Z884⟩,⟨Z1924,(R Z5591 u100 100),Z1924,Z1924⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z6851 u4 4) u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4192 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1128,(R (R Z4899 u76 76) u117 117),Z1128,Z1128⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5709 u106 106),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7058 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4408 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5236,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2332,(R (R Z5977 u4 4) u68 68),Z2332,Z2332⟩,⟨Z3509,Z7301,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z713 7),(R Z4603 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R (R Z5361 u90 90) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R (R Z6760 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R Z7760 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3988 u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),(R Z4820 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,(R Z5617 u107 107),Z1957,Z1957⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6874 u4 4) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z334,Z4246,Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z4979 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,(R Z5748 u117 117),Z2160,Z2160⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7103,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4478 u100 100) u107 107),Z615,Z615⟩,⟨(R u126 Z1542 126),(R Z5256 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2402,Z6513,Z2402,Z2402⟩,⟨Z3569,Z7342,Z3569,Z3569⟩⟩,⟨⟨Z758,Z4651,Z758,Z758⟩,⟨Z1732,(R (R Z5384 u90 90) u107 107),Z1732,Z1732⟩,⟨Z2599,(R (R Z6789 u4 4) u68 68),Z2599,Z2599⟩,Z3760⟩⟩,⟨⟨⟨Z194,(R Z4022 u76 76),Z194,Z194⟩,⟨Z1060,(R (R Z4844 u76 76) u100 100),Z1060,Z1060⟩,⟨(R u7 Z1984 7),(R Z5657 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6904,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4280 u90 90) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5014 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2246,(R Z5777 u106 106),Z2246,Z2246⟩,⟨Z3337,Z7148,Z3337,Z3337⟩⟩,⟨⟨Z651,(R Z4520 u107 107),Z651,Z651⟩,⟨Z1606,Z5285,Z1606,Z1606⟩,⟨Z2454,(R (R Z6726 u4 4) u68 68),Z2454,Z2454⟩,⟨Z3615,(R Z7525 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z805 u76 76),Z4703,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5408 u90 90) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2638,(R (R Z6810 u4 4) u68 68),Z2638,Z2638⟩,Z3801⟩⟩,⟨⟨⟨Z271,Z4071,Z271,Z271⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4866 u76 76) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R (R Z5678 u100 100) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z453,(R Z4307 u90 90),Z453,Z453⟩,⟨(R u27 Z1361 27),(R Z5194 u90 90),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2262,(R Z5819 u117 117),Z2262,Z2262⟩,⟨Z3432,(R Z7228 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z687,(R Z4567 u106 106),Z687,Z687⟩,⟨(R Z1655 u128 128),(R Z5341 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2495,(R (R Z6744 u4 4) u68 68),Z2495,Z2495⟩,⟨Z3671,(R Z7647 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4747 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1843 u4 4),(R Z5545 u106 106),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2669,(R (R Z6832 u4 4) u68 68),Z2669,Z2669⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4791 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,(R Z5596 u100 100),Z1937,Z1937⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6858 u4 4) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4215 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z4935,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z5718 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,(R Z7072 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4427,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1484,Z5241,Z1484,Z1484⟩,⟨(R Z2344 u125 125),(R (R Z6002 u4 4) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3521,Z7321,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4615 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z5366 u90 90),Z1712,Z1712⟩,⟨Z2570,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2570,Z2570⟩,⟨Z3735,Z7812,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3999 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z983 20),(R (R Z4826 u76 76) u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1963,Z5626,Z1963,Z1963⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R Z6879 u4 4) u68 68),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4260 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1193 20),(R Z4991 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2196,(R (R Z5756 u106 106) u107 107),Z2196,Z2196⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7112,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z626,(R Z4489 u100 100),Z626,Z626⟩,⟨(R u27 Z1554 27),(R Z5264 u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2423,(R (R Z6714 u4 4) u68 68),Z2423,Z2423⟩,⟨Z3575,Z7465,Z3575,Z3575⟩⟩,⟨⟨Z775,(R Z4660 u117 117),Z775,Z775⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5390 u90 90),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2610,(R (R Z6795 u4 4) u68 68),Z2610,Z2610⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4036 u76 76) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z4850 u76 76) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1992 7),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z6922 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4288 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5019 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,(R Z5790 u107 107),Z2250,Z2250⟩,⟨Z3373,Z7168,Z3373,Z3373⟩⟩,⟨⟨Z657,Z4535,Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),Z5292,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2472,(R (R Z6732 u4 4) u68 68),Z2472,Z2472⟩,⟨Z3619,Z7582,Z3619,Z3619⟩⟩,⟨⟨(R Z809 u76 76),(R Z4716 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1819,Z5513,Z1819,Z1819⟩,⟨Z2646,(R (R Z6816 u4 4) u68 68),Z2646,Z2646⟩,Z3808⟩⟩,⟨⟨⟨Z289,(R Z4084 u106 106),Z289,Z289⟩,⟨Z1113,(R (R Z4871 u76 76) u107 107),Z1113,Z1113⟩,⟨(R u56 Z2042 56),(R (R Z5683 u100 100) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3018,Z7037,Z3018,Z3018⟩⟩,⟨⟨Z461,Z4379,Z461,Z461⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R Z5199 u90 90) u107 107),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),Z5830,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107)⟩,⟨Z3445,(R Z7253 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z692,(R (R Z4575 u106 106) u117 117),Z692,Z692⟩,⟨(R u1 Z1663 1),(R Z5345 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),(R (R Z6748 u4 4) u68 68),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3677,(R Z7693 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z854 65),(R Z4771 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z5564,Z1879,Z1879⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z6838 u4 4) u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3939 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5606,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),(R (R Z6863 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4220 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z4944 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),Z5726,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3120 u128 128),Z7083,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z559,Z4451,Z559,Z559⟩,⟨(R Z1496 u125 125),(R Z5247 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2377 126),Z6213,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3530,Z7330,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z739 71),Z4628,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1720,(R (R Z5374 u90 90) u106 106),Z1720,Z1720⟩,⟨(R Z2585 u54 54),(R (R Z6775 u4 4) u68 68),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4008 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z4832 u76 76),Z1023,Z1023⟩,⟨Z1969,Z5636,Z1969,Z1969⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6884,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4267 u90 90) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4995 u100 100),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2208,(R Z5762 u106 106),Z2208,Z2208⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7130 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z632,(R Z4495 u100 100),Z632,Z632⟩,⟨Z1581,(R Z5270 u106 106),Z1581,Z1581⟩,⟨Z2429,(R (R Z6718 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3589,Z7503,Z3589,Z3589⟩⟩,⟨⟨Z783,Z4675,Z783,Z783⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5395 u90 90),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2619,(R (R Z6799 u4 4) u68 68),Z2619,Z2619⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4044 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z4854 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R (R Z5667 u100 100) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z6936 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4295 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5027 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R Z5797 u107 107),Z2254,Z2254⟩,⟨Z3384,Z7204,Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4547,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1637,Z5305,Z1637,Z1637⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6736 u4 4) u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),(R Z4738 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R (R Z5522 u100 100) u106 106),Z1824,Z1824⟩,⟨Z2661,(R (R Z6820 u4 4) u68 68),Z2661,Z2661⟩,Z3827⟩⟩,⟨⟨⟨Z294,Z4091,Z294,Z294⟩,⟨Z1118,(R Z4877 u76 76),Z1118,Z1118⟩,⟨Z2048,(R (R Z5689 u100 100) u117 117),Z2048,Z2048⟩,⟨(R u57 Z3032 57),Z7041,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4388 u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5203 u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2310,(R Z5848 u117 117),Z2310,Z2310⟩,⟨Z3455,Z7268,Z3455,Z3455⟩⟩,⟨⟨Z700,(R Z4590 u107 107),Z700,Z700⟩,⟨(R u1 Z1675 1),(R (R Z5352 u90 90) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),(R (R Z6752 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,Z7730,Z3707,Z3707⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z4775 u76 76) u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1898,Z5570,Z1898,Z1898⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3976 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4816 u76 76) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1953,(R Z5611 u106 106),Z1953,Z1953⟩,⟨Z2825,(R (R Z6867 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4231,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R (R Z4948 u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5734 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),Z7088,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4464,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u126 Z1530 126),(R Z5251 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6278,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,Z7336,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),Z4641,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1726,Z1726⟩,⟨Z2590,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2590,Z2590⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R (R Z4840 u76 76) u100 100) u107 107),Z1044,Z1044⟩,⟨Z1974,(R (R Z5653 u100 100) u106 106),Z1974,Z1974⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4275 u90 90) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R Z5002 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,(R Z5769 u106 106),Z2242,Z2242⟩,⟨Z3325,(R Z7134 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z644,(R Z4507 u100 100),Z644,Z644⟩,⟨(R u127 Z1589 127),(R Z5277 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2437 127),(R (R Z6722 u4 4) u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3595,Z7517,Z3595,Z3595⟩⟩,⟨⟨Z798,Z4688,Z798,Z798⟩,⟨Z1773,(R Z5401 u90 90),Z1773,Z1773⟩,⟨Z2632,(R (R Z6805 u4 4) u68 68),Z2632,Z2632⟩,Z3786⟩⟩,⟨⟨⟨Z267,(R Z4059 u90 90),Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4861 u76 76) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R (R Z5673 u100 100) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6965,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z440,(R (R Z4299 u90 90) u117 117),Z440,Z440⟩,⟨(R Z1312 u28 28),Z5040,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2258,(R Z5809 u107 107),Z2258,Z2258⟩,⟨Z3415,Z7220,Z3415,Z3415⟩⟩,⟨⟨Z680,(R (R Z4556 u106 106) u107 107),Z680,Z680⟩,⟨Z1644,(R Z5333 u90 90),Z1644,Z1644⟩,⟨Z2487,(R (R Z6740 u4 4) u68 68),Z2487,Z2487⟩,⟨Z3656,Z7623,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4742 u76 76) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1832,(R Z5527 u100 100),Z1832,Z1832⟩,⟨Z2665,(R (R Z6827 u4 4) u68 68),Z2665,Z2665⟩,Z3831⟩⟩,⟨⟨⟨Z298,Z4115,Z298,Z298⟩,⟨Z1124,(R Z4884 u76 76),Z1124,Z1124⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5696 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z3046 121),Z7049,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u27 Z503 27),Z4399,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1447,(R Z5226 u107 107),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5957 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3470,Z7294,Z3470,Z3470⟩⟩,⟨⟨Z704,(R Z4595 u107 107),Z704,Z704⟩,⟨(R u65 Z1694 65),(R (R Z5356 u90 90) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),(R (R Z6756 u4 4) u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3713,(R Z7749 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z4780 u76 76) u117 117),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1920 u117 117),(R Z5587 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R Z4788 u76 76) u90 90),Z897,Z897⟩,⟨Z1925,(R Z5592 u100 100),Z1925,Z1925⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z6852 u4 4) u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4200,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z4921 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5710 u106 106),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7059,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4415,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5237 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2334,Z2334⟩,⟨Z3512,Z7308,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4607 u107 107) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R Z5363 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),(R (R Z6761 u4 4) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3721,(R Z7768 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3995 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z971 20),(R Z4821 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1960,(R Z5618 u107 107),Z1960,Z1960⟩,⟨(R u56 Z2884 56),(R (R Z6875 u4 4) u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4247,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z4981 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u46 46),(R (R Z5753 u106 106) u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 Z3255 127),Z7105,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,(R Z4485 u100 100),Z618,Z618⟩,⟨(R u126 Z1546 126),(R Z5259 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2403,(R Z6562 u28 28),Z2403,Z2403⟩,⟨Z3570,(R Z7357 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z770,Z4654,Z770,Z770⟩,⟨Z1734,(R (R Z5385 u90 90) u107 107),Z1734,Z1734⟩,⟨Z2602,(R (R Z6791 u4 4) u68 68),Z2602,Z2602⟩,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4023 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R (R Z4845 u76 76) u100 100) u117 117),Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R Z5658 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6918,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4281 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5015 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2247,(R Z5781 u106 106),Z2247,Z2247⟩,⟨Z3339,Z7158,Z3339,Z3339⟩⟩,⟨⟨Z652,Z4526,Z652,Z652⟩,⟨Z1614,Z5287,Z1614,Z1614⟩,⟨Z2459,(R (R Z6727 u4 4) u68 68),Z2459,Z2459⟩,⟨Z3616,Z7541,Z3616,Z3616⟩⟩,⟨⟨(R Z806 u76 76),Z4704,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5410 u90 90),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2640,(R (R Z6811 u4 4) u68 68),Z2640,Z2640⟩,Z3803⟩⟩,⟨⟨⟨Z284,Z4079,Z284,Z284⟩,⟨Z1103,(R (R Z4868 u76 76) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z5680 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z456,(R Z4308 u90 90),Z456,Z456⟩,⟨(R (R u27 Z1362 27) u28 28),(R (R Z5196 u90 90) u100 100),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z5821,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3433,(R Z7238 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z689,(R Z4568 u106 106),Z689,Z689⟩,⟨(R Z1656 u128 128),(R (R Z5342 u90 90) u106 106),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2498,(R (R Z6745 u4 4) u68 68),Z2498,Z2498⟩,⟨Z3672,(R Z7650 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z849 65),(R Z4749 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1844 u4 4),(R Z5549 u106 106),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u20 Z2670 20),(R (R Z6834 u4 4) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z4792 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5598 u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6859 u4 4) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4216 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R (R Z4940 u90 90) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),(R Z5720 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3117,Z7073,Z3117,Z3117⟩⟩,⟨⟨Z547,(R Z4431 u106 106),Z547,Z547⟩,⟨Z1485,Z5242,Z1485,Z1485⟩,⟨(R Z2345 u125 125),(R (R Z6014 u4 4) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,Z7325,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z4623,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,(R (R Z5369 u90 90) u117 117),Z1713,Z1713⟩,⟨(R Z2581 u54 54),(R (R Z6770 u4 4) u68 68),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3737,Z7823,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4002 u76 76) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4828 u76 76) u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1965,Z5627,Z1965,Z1965⟩,⟨(R u56 (R Z2901 u54 54) 56),(R (R Z6880 u4 4) u68 68),(R u56 (R Z2901 u54 54) 56),(R u56 (R Z2901 u54 54) 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4263 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4992 u100 100) u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2198,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2198,Z2198⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7118 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z628,(R Z4491 u100 100),Z628,Z628⟩,⟨Z1555,Z5266,Z1555,Z1555⟩,⟨(R Z2425 u63 63),(R (R Z6715 u4 4) u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3577,Z7489,Z3577,Z3577⟩⟩,⟨⟨Z777,Z4666,Z777,Z777⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5391 u90 90),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2611,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2611,Z2611⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4041 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),(R Z4851 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5664 u100 100) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6923,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4291 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5022 u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2251,(R Z5791 u107 107),Z2251,Z2251⟩,⟨Z3375,Z7173,Z3375,Z3375⟩⟩,⟨⟨Z663,(R Z4539 u117 117),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5294 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6733 u4 4) u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3620,Z7587,Z3620,Z3620⟩⟩,⟨⟨(R Z810 u76 76),(R Z4734 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1820,Z5514,Z1820,Z1820⟩,⟨Z2649,(R (R Z6817 u4 4) u68 68),Z2649,Z2649⟩,Z3809⟩⟩,⟨⟨⟨Z290,(R Z4086 u107 107),Z290,Z290⟩,⟨Z1114,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1114,Z1114⟩,⟨Z2043,(R Z5685 u100 100),Z2043,Z2043⟩,⟨(R u57 Z3020 57),Z7038,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z462,Z4380,Z462,Z462⟩,⟨(R (R u27 Z1366 27) u28 28),(R Z5200 u90 90),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5833 u117 117),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3446,(R Z7254 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z693,(R (R Z4576 u106 106) u117 117),Z693,Z693⟩,⟨(R u1 Z1669 1),(R Z5347 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2505 u128 128),(R (R Z6749 u4 4) u68 68),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3689,(R Z7694 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4772 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z5566,Z1885,Z1885⟩,⟨(R u20 Z2676 20),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3966,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4797 u76 76) u90 90),Z917,Z917⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5608 u106 106) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R (R Z6864 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4223,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z4945 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2102 57),Z5730,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3123 u128 128),Z7084,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R Z4455 u117 117),(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨(R Z1497 u125 125),(R (R Z5248 u100 100) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2382 126),Z6217,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,Z7331,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),Z4631,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R (R Z5375 u90 90) u106 106),Z1723,Z1723⟩,⟨(R Z2586 u54 54),(R (R Z6779 u4 4) u68 68),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4010 u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R Z4836 u76 76),Z1032,Z1032⟩,⟨Z1971,Z5641,Z1971,Z1971⟩,⟨(R u57 Z2935 57),Z6889,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4271 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1202 56),(R Z4996 u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2210,(R Z5763 u106 106),Z2210,Z2210⟩,⟨Z3319,(R Z7131 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z635,(R (R Z4499 u100 100) u117 117),Z635,Z635⟩,⟨Z1582,(R Z5271 u106 106),Z1582,Z1582⟩,⟨(R u127 Z2430 127),(R (R Z6719 u4 4) u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3591,(R Z7512 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z787,(R Z4679 u117 117),Z787,Z787⟩,⟨Z1765,(R Z5397 u90 90),Z1765,Z1765⟩,⟨Z2620,(R (R Z6801 u4 4) u68 68),Z2620,Z2620⟩,Z3782⟩⟩,⟨⟨⟨Z247,Z4055,Z247,Z247⟩,⟨Z1082,(R Z4857 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R (R (R Z5668 u100 100) u106 106) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z6937,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4296 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5029,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2255,(R (R Z5798 u107 107) u117 117),Z2255,Z2255⟩,⟨Z3385,Z7211,Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4548,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1638,(R Z5308 u117 117),Z1638,Z1638⟩,⟨Z2481,(R (R Z6737 u4 4) u68 68),Z2481,Z2481⟩,⟨Z3647,Z7613,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4739 u76 76) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1826,(R (R Z5523 u100 100) u107 107),Z1826,Z1826⟩,⟨Z2662,(R (R Z6821 u4 4) u68 68),Z2662,Z2662⟩,Z3828⟩⟩,⟨⟨⟨Z295,Z4095,Z295,Z295⟩,⟨Z1119,(R Z4878 u76 76),Z1119,Z1119⟩,⟨Z2052,(R Z5691 u100 100),Z2052,Z2052⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7043 u28 28),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4391,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5204 u90 90) u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5855,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,Z7270,Z3456,Z3456⟩⟩,⟨⟨Z701,(R Z4591 u107 107),Z701,Z701⟩,⟨(R u1 Z1678 1),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2512 57),(R (R Z6753 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,(R Z7739 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z869,(R Z4776 u76 76),Z869,Z869⟩,⟨Z1899,Z5575,Z1899,Z1899⟩,⟨(R u20 Z2681 20),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3983 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R Z4817 u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R Z5612 u106 106),Z1954,Z1954⟩,⟨(R u56 Z2826 56),(R (R Z6869 u4 4) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4235,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z4950 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨(R u126 Z3207 126),Z7089,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,(R (R Z4473 u100 100) u106 106),Z599,Z599⟩,⟨(R u126 Z1535 126),(R Z5252 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),Z6473,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,Z7337,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),Z4643,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R (R Z5380 u90 90) u106 106),Z1729,Z1729⟩,⟨Z2592,(R (R Z6785 u4 4) u68 68),Z2592,Z2592⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4016 u76 76) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z4841 u76 76) u100 100),Z1046,Z1046⟩,⟨Z1975,(R (R Z5654 u100 100) u107 107),Z1975,Z1975⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4276 u90 90) u106 106),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5010,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2243,(R (R Z5770 u106 106) u117 117),Z2243,Z2243⟩,⟨Z3327,(R Z7136 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z646,(R Z4508 u100 100),Z646,Z646⟩,⟨(R u127 Z1594 127),(R Z5278 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2441 127),(R (R Z6723 u4 4) u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3596,Z7518,Z3596,Z3596⟩⟩,⟨⟨Z799,(R Z4695 u117 117),Z799,Z799⟩,⟨Z1787,(R Z5403 u90 90),Z1787,Z1787⟩,⟨Z2634,(R (R Z6807 u4 4) u68 68),Z2634,Z2634⟩,Z3787⟩⟩,⟨⟨⟨Z268,(R Z4060 u90 90),Z268,Z268⟩,⟨(R Z1099 u54 54),(R (R Z4862 u76 76) u106 106),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z5674 u100 100) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,(R Z6972 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z446,(R (R Z4300 u90 90) u117 117),Z446,Z446⟩,⟨(R (R Z1314 u28 28) u30 30),Z5045,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2259,(R (R Z5812 u107 107) u117 117),Z2259,Z2259⟩,⟨Z3417,Z7222,Z3417,Z3417⟩⟩,⟨⟨Z681,(R Z4559 u106 106),Z681,Z681⟩,⟨Z1646,(R (R Z5336 u90 90) u117 117),Z1646,Z1646⟩,⟨Z2489,(R (R Z6741 u4 4) u68 68),Z2489,Z2489⟩,⟨Z3658,Z7637,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z840 65),(R Z4743 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R (R Z5528 u100 100) u117 117),Z1835,Z1835⟩,⟨Z2666,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2666,Z2666⟩,Z3832⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4116,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1125,(R Z4887 u76 76),Z1125,Z1125⟩,⟨(R Z2078 u100 100),(R (R Z5698 u100 100) u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7051,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u27 Z509 27),Z4400,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1461,Z5229,Z1461,Z1461⟩,⟨Z2322,(R (R Z5958 u4 4) u68 68),Z2322,Z2322⟩,⟨Z3471,Z7295,Z3471,Z3471⟩⟩,⟨⟨Z705,(R Z4596 u107 107),Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R Z5357 u90 90) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R (R Z6757 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,(R Z7753 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u20 Z879 20),(R Z4782 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1921 u117 117),(R (R Z5588 u100 100) u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30340 ok30340)
