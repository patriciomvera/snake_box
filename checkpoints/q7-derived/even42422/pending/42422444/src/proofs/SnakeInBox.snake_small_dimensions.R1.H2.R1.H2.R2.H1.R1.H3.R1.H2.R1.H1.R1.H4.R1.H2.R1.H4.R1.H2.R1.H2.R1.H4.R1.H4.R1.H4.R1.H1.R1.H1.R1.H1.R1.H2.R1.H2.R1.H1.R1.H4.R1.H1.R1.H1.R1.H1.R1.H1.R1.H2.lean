import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8265096202707324796972) (lf 90117) (lf 90117)) (node (lf 1414164371814563866) (lf 1130494775867523092) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 128108474179749) (lf 3408231)) (node (node (lf 918828892453707908) (lf 1035951066443415604) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125907840344261) (lf 1130512369932877872) (lf 125907840344261) (lf 125907840344261)) (lf 13651122103079349665842) (lf 105557411659787)) (node (node (lf 1279039888305635348) (lf 8043681238323460374586) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1495239061920104516) (lf 855760899175350284) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 141303889002688) (lf 900805692213346332)) (node (node (lf 90067113590792198824411146) (lf 1008918473831350348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16510599366) (lf 108863999901766) (lf 16510599366) (lf 16510599366)) (lf 3473717) (lf 123158187999296))) (node (node (node (lf 106663500726404) (lf 116553870131252) (lf 106663500726404) (lf 106663500726404)) (node (lf 4362592311) (lf 16846274582) (lf 4362592311) (lf 4362592311)) (lf 9076843046387410583718) (lf 3359091)) (node (node (lf 3422773267) (lf 900825483422728246) (lf 3422773267) (lf 3422773267)) (node (lf 15503794375) (lf 1044939575007182910) (lf 15503794375) (lf 15503794375)) (lf 9224480056518695862450) (lf 102261695397899)) (node (node (lf 4228112411) (lf 900825485704495168) (lf 4228112411) (lf 4228112411)) (node (lf 1958097) (lf 909820588183601174) (lf 1958097) (lf 1958097)) (lf 3326217) (lf 8265042150715703230492)) (node (node (lf 97318390292645) (lf 1117009263874359380) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610245066907) (lf 891820484265033796) (lf 122610245066907) (lf 122610245066907)) (lf 3473729) (lf 119860995244116))) (node (node (node (lf 13221601413) (lf 918839882200645684) (lf 13221601413) (lf 13221601413)) (node (lf 106115691421873) (lf 138001460477984) (lf 106115691421873) (lf 106115691421873)) (lf 136904835899593) (lf 3473789)) (node (node (lf 14295408773) (lf 1026932871938015286) (lf 14295408773) (lf 14295408773)) (node (lf 44535120437257) (lf 1103509466014089296) (lf 44535120437257) (lf 44535120437257)) (lf 2040055) (lf 123152416636939)) (node (node (lf 12013838499) (lf 9150566950839874437184) (lf 12013838499) (lf 12013838499)) (node (lf 123709085556937) (lf 828755800930730020) (lf 123709085556937) (lf 123709085556937)) (lf 3326231) (lf 12885426228)) (node (node (lf 1450033) (lf 16846274677) (lf 1450033) (lf 1450033)) (lf 53332690018337) (lf 3178833) (lf 136354877866086))) (node (node (node (lf 221195) (lf 1008918473160097844) (lf 221195) (lf 221195)) (node (lf 46734412128323) (lf 1130512369261789222) (lf 46734412128323) (lf 46734412128323)) (lf 7047094321) (lf 954848888546885643)) (node (node (lf 85232590957989897477251082) (lf 1117015860944044086) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 128107132035209) (lf 7305793433487435923464) (lf 128107132035209) (lf 128107132035209)) (lf 2105595) (lf 126454307012636)) (node (node (lf 125355399856260) (lf 8265123239698251857992) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933972369429) (lf 7674728331454972461094) (lf 48933972369429) (lf 48933972369429)) (lf 3211559) (lf 15033172022)) (node (node (lf 12550824083) (lf 138004682309640) (lf 12550824083) (lf 12550824083)) (lf 6778806339) (lf 3473755) (lf 94565113970732)))) (node (node (node (node (lf 155659) (lf 8412697176895033917484) (lf 155659) (lf 155659)) (node (lf 9224227824150620029082) (lf 138004682407956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9003074083391570215076) (lf 3359083)) (node (node (lf 3288473613) (lf 1117018059967332404) (lf 3288473613) (lf 3288473613)) (node (lf 125908377247941) (lf 130853695823920) (lf 125908377247941) (lf 125908377247941)) (lf 2007251) (lf 102258474139659)) (node (node (lf 86322065875085) (lf 8265096210403906191418) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912724082885) (lf 7453250294686092181516) (lf 114912724082885) (lf 114912724082885)) (lf 3252619) (lf 1116978477548355612)) (node (node (lf 12483657899) (lf 1117004865827848268) (lf 12483657899) (lf 12483657899)) (node (lf 66526426865737) (lf 130855843856464) (lf 66526426865737) (lf 66526426865737)) (lf 3424567) (lf 136352327729216))) (node (node (node (lf 4630585349) (lf 7113982004) (lf 4630585349) (lf 4630585349)) (node (lf 4228309039) (lf 1130500273828397082) (lf 4228309039) (lf 4228309039)) (lf 7047274597) (lf 3375481)) (node (node (lf 14161240211) (lf 1008911876090232886) (lf 14161240211) (lf 14161240211)) (node (lf 44535120453701) (lf 138004682801220) (lf 44535120453701) (lf 44535120453701)) (lf 958517) (lf 981890277923356683)) (node (node (lf 53330676293661) (lf 8265060184905422045248) (lf 53330676293661) (lf 53330676293661)) (node (lf 1827015) (lf 828753601236353050) (lf 1827015) (lf 1827015)) (lf 3260685) (lf 8486457122796149047324)) (node (node (lf 6936768500368374268044) (lf 9150612001129799385178) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1126021967331803290) (lf 8191291225207982391364) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195205) (lf 14227947604))) (node (node (node (lf 73735) (lf 1026926274868150324) (lf 73735) (lf 73735)) (node (lf 1153027620231151792) (lf 138003608223776) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 136355080093896) (lf 3383707)) (node (node (lf 1252017190627065862) (lf 1008922871206674486) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 57730333810761) (lf 130857453920360) (lf 57730333810761) (lf 57730333810761)) (lf 13872496543863466164312) (lf 136347495776267)) (node (node (lf 15235080355) (lf 1026926275271098432) (lf 15235080355) (lf 15235080355)) (node (lf 5704933443) (lf 7674755351953225105444) (lf 5704933443) (lf 5704933443)) (lf 3375389) (lf 14630469684)) (node (node (lf 11215908654132681342992) (lf 137997836353544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1585320401457315872) (lf 3375445) (lf 954857684640104492))) (node (node (node (lf 24740152582149) (lf 1117004865827602484) (lf 24740152582149) (lf 24740152582149)) (node (lf 55531042054213) (lf 1130525563401519142) (lf 55531042054213) (lf 55531042054213)) (lf 202317119488048) (lf 11543085067)) (node (node (lf 120409073885339) (lf 126450951569462) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663051) (lf 7674737322161552801800) (lf 1663051) (lf 1663051)) (lf 2105533) (lf 8486276978811053899804)) (node (node (lf 56628540203047) (lf 1008916274808094792) (lf 56628540203047) (lf 56628540203047)) (node (lf 12544308436063486623764) (lf 7453340383171314171946) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3195179) (lf 16643981366)) (node (node (lf 11363716796102272647188) (lf 1130494775330652172) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15504023779) (lf 3318163) (lf 7379562415175108132908)))) (node (node (node (node (lf 548899) (lf 8486511174787770613804) (lf 548899) (lf 548899)) (node (lf 12685107373) (lf 138000520839190) (lf 12685107373) (lf 12685107373)) (lf 13208400238713586335814) (lf 3506539)) (node (node (lf 5435957257) (lf 918836583665713206) (lf 5435957257) (lf 5435957257)) (node (lf 7822338331541218279556) (lf 891817187676307518) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023635) (lf 123151745204235)) (node (node (lf 103364630364300) (lf 9150566947541339553850) (lf 103364630364300) (lf 103364630364300)) (node (lf 1062963875027697860) (lf 909828289194442764) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3449251) (lf 8264979100320919928860)) (node (node (lf 26941055131685) (lf 9150566961834990714964) (lf 26941055131685) (lf 26941055131685)) (node (lf 1549304248956297288) (lf 891817185730150462) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3473723) (lf 125357748158536))) (node (node (node (lf 2483200005) (lf 918836583665713204) (lf 2483200005) (lf 2483200005)) (node (lf 12886466746) (lf 1130517866014703642) (lf 12886466746) (lf 12886466746)) (lf 66527500755017) (lf 3473785)) (node (node (lf 46732801187861) (lf 954873077803057206) (lf 46732801187861) (lf 46732801187861)) (node (lf 48933703852103) (lf 1103509465343000646) (lf 48933703852103) (lf 48933703852103)) (lf 2023543) (lf 1008918473160097803)) (node (node (lf 1335331) (lf 8043735284817523802176) (lf 1335331) (lf 1335331)) (node (lf 53331750395977) (lf 1071971070858887194) (lf 53331750395977) (lf 53331750395977)) (lf 3244303) (lf 105564659515436)) (node (node (lf 8707709974640019669132) (lf 8486529217773582450784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510338079) (lf 936857580050448454) (lf 6510338079) (lf 6510338079)) (lf 3227975) (lf 136354072559706))) (node (node (node (lf 1122313) (lf 918844280247222324) (lf 1122313) (lf 1122313)) (node (lf 13356277955) (lf 1130517866685792292) (lf 13356277955) (lf 13356277955)) (lf 199018786078762) (lf 3506559)) (node (node (lf 1507476) (lf 1008926169741606966) (lf 1507476) (lf 1507476)) (node (lf 114912455614661) (lf 828753600028393480) (lf 114912455614661) (lf 114912455614661)) (lf 141303956300009) (lf 102265050841116)) (node (node (lf 1351717) (lf 7822338331533634011208) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 882806693175001126) (lf 14295916739) (lf 14295916739)) (lf 3490077) (lf 868404)) (node (node (lf 12886352044) (lf 1130507969201946632) (lf 12886352044) (lf 12886352044)) (lf 140752589668560) (lf 3490133) (lf 94565113954348))) (node (node (node (lf 81000833945388945089052676) (lf 116555346772020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97926681079912863791333380) (lf 1130512369530224682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 958547) (lf 13690830859)) (node (node (lf 119859250954395) (lf 7822284280641524072506) (lf 119859250954395) (lf 119859250954395)) (node (lf 14698520779) (lf 936823495189987336) (lf 14698520779) (lf 14698520779)) (lf 7986733119) (lf 900805692213329948)) (node (node (lf 1368226) (lf 9150620998433449492552) (lf 1368226) (lf 1368226)) (node (lf 134154714497220) (lf 936845485422542896) (lf 134154714497220) (lf 134154714497220)) (lf 3457325) (lf 119859250413626)) (node (node (lf 11437512784544503578646) (lf 1130512367516958732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007331) (lf 3490145) (lf 7527172396562072010796)))) (node (node (node (node (lf 1597573) (lf 102258474139700) (lf 1597573) (lf 1597573)) (node (lf 12684992669) (lf 138002265882646) (lf 12684992669) (lf 12684992669)) (lf 128108608413863) (lf 3408241)) (node (node (lf 1204243) (lf 1026922976333217846) (lf 1204243) (lf 1204243)) (node (lf 1468213065706651654) (lf 1130517868430622782) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 2056371) (lf 864793387331960843)) (node (node (lf 2214846487) (lf 7822320312737077985344) (lf 2214846487) (lf 2214846487)) (node (lf 1062963875027648652) (lf 1071967771384430604) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3211529) (lf 7822284264148849655836)) (node (node (lf 1351106279510458404) (lf 9150593983432754987092) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1558297154224275530) (lf 1071971073274806334) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935) (lf 119860458373196))) (node (node (node (lf 11074084997) (lf 1026922976333217844) (lf 11074084997) (lf 11074084997)) (node (lf 35738356162593) (lf 137999849668640) (lf 35738356162593) (lf 35738356162593)) (lf 13282196222757368004680) (lf 3375485)) (node (node (lf 14295408787) (lf 1117002666804314166) (lf 14295408787) (lf 14295408787)) (node (lf 48933166964745) (lf 138002265997386) (lf 48933166964745) (lf 48933166964745)) (lf 974951) (lf 1026940568519524363)) (node (node (lf 3422871587) (lf 8265123235300205346880) (lf 3422871587) (lf 3422871587)) (node (lf 12396644407632368042000) (lf 107758045659168) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3162391) (lf 125355869110316)) (node (node (lf 4228259887) (lf 1117015860944126048) (lf 4228259887) (lf 4228259887)) (node (lf 1843423) (lf 1044949469739286608) (lf 1843423) (lf 1843423)) (lf 3195211) (lf 136354475212896))) (node (node (node (lf 1188989884648439812) (lf 109958276907060) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 13624729795) (lf 134702523793446) (lf 13624729795) (lf 13624729795)) (lf 15906676909) (lf 85765396856843)) (node (node (lf 1269787) (lf 1117012562409111606) (lf 1269787) (lf 1269787)) (node (lf 114912455614601) (lf 101164197281800) (lf 114912455614601) (lf 114912455614601)) (lf 1121531563521933496) (lf 116558702215196)) (node (node (lf 125905692565667) (lf 8043735289215570313288) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728659) (lf 101166210547750) (lf 1728659) (lf 1728659)) (lf 3244321) (lf 13422362678)) (node (node (lf 3557187619) (lf 1130517864806744072) (lf 3557187619) (lf 3557187619)) (lf 17181712592) (lf 3342681) (lf 981879282806997036))) (node (node (node (lf 112711552966797) (lf 1035947767908483124) (lf 112711552966797) (lf 112711552966797)) (node (lf 117111747289283) (lf 1130525563669954602) (lf 117111747289283) (lf 117111747289283)) (lf 974899) (lf 94561624227851)) (node (node (lf 18143888236565) (lf 8486367067296275890234) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388921925) (lf 7010429357724455305228) (lf 44535388921925) (lf 44535388921925)) (lf 25636356158) (lf 1026906483658752028)) (node (node (lf 1400875) (lf 8412697194487219961932) (lf 1400875) (lf 1400875)) (node (lf 135254830104774) (lf 936856486981271620) (lf 135254830104774) (lf 135254830104774)) (lf 3244337) (lf 109964048269376)) (node (node (lf 1531963) (lf 138004682342412) (lf 1531963) (lf 1531963)) (lf 13134604255219359170596) (lf 3424613) (lf 900814490588217388))))) (node (node (node (node (node (lf 155653) (lf 954857686116761644) (lf 155653) (lf 155653)) (node (lf 1414162721943142426) (lf 1130507970007253012) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9003074085041039229124) (lf 3424615)) (node (node (lf 9961448981879765155846) (lf 123152416636980) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 125908377215173) (lf 1130514568956166192) (lf 125908377215173) (lf 125908377215173)) (lf 2023669) (lf 119852807651339)) (node (node (lf 1279039888305635340) (lf 8265042167208377647162) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1495239061920104460) (lf 828752500785184780) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3187075) (lf 918820090991263772)) (node (node (lf 90068884532267569981440010) (lf 9150593979034708475980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135254830104774) (lf 130855172767814) (lf 135254830104774) (lf 135254830104774)) (lf 3522869) (lf 125357211287616))) (node (node (node (lf 1089541) (lf 119852807667764) (lf 1089541) (lf 1089541)) (node (lf 4362592303) (lf 137999044313114) (lf 4362592303) (lf 4362592303)) (lf 9076870068535266164902) (lf 3391859)) (node (node (lf 5570256915) (lf 918839882200645686) (lf 5570256915) (lf 5570256915)) (node (lf 15503777987) (lf 138004682752062) (lf 15503777987) (lf 15503777987)) (lf 991349) (lf 1116994970222804999)) (node (node (lf 6375596059) (lf 9150485886046581620800) (lf 6375596059) (lf 6375596059)) (node (lf 1663175) (lf 936853181466918934) (lf 1663175) (lf 1663175)) (lf 3178765) (lf 900805694495195164)) (node (node (lf 97318390292621) (lf 1008926170412744794) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610245001371) (lf 8560181070686570725444) (lf 122610245001371) (lf 122610245001371)) (lf 3522881) (lf 123159530176596))) (node (node (node (lf 11074183301) (lf 954868679756480564) (lf 11074183301) (lf 11074183301)) (node (lf 141300197744825) (lf 138001997414432) (lf 141300197744825) (lf 141300197744825)) (lf 1117020816129425608) (lf 3506557)) (node (node (lf 117108525670533) (lf 1035940071326974006) (lf 117108525670533) (lf 117108525670533)) (node (lf 57730333745221) (lf 138004682899536) (lf 57730333745221) (lf 57730333745221)) (lf 2023655) (lf 1117015860944044039)) (node (node (lf 15235063971) (lf 8486511185782886891584) (lf 15235063971) (lf 15235063971)) (node (lf 123159329734856) (lf 828759099465662500) (lf 123159329734856) (lf 123159329734856)) (lf 3195163) (lf 13422362676)) (node (node (lf 4362477615) (lf 1130484879457419272) (lf 4362477615) (lf 4362477615)) (lf 53332689952801) (lf 3244369) (lf 16643981418))) (node (node (node (lf 352267) (lf 1026932871938015284) (lf 352267) (lf 352267)) (node (lf 55530505150531) (lf 1130514568285077542) (lf 55530505150531) (lf 55530505150531)) (lf 24696914000) (lf 981870486713761803)) (node (node (lf 85232590957989897410068490) (lf 1035953265466703926) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1044949476249747652) (lf 7674728314962298044424) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2056429) (lf 10469851164)) (node (node (lf 1026915284114751620) (lf 981894677043822664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734814781461) (lf 936839987864404006) (lf 46734814781461) (lf 46734814781461)) (lf 3227943) (lf 15301640246)) (node (node (lf 102266595197074) (lf 1130484879725854732) (lf 102266595197074) (lf 102266595197074)) (lf 7181492323) (lf 3490139) (lf 1116987273641377836)))) (node (node (node (node (lf 548875) (lf 8486484153190006341676) (lf 548875) (lf 548875)) (node (lf 9224227824150619963546) (lf 16844587030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9003074085041038983332) (lf 3391851)) (node (node (lf 5435957261) (lf 136347495776308) (lf 5435957261) (lf 5435957261)) (node (lf 117111747289221) (lf 138004682637360) (lf 117111747289221) (lf 117111747289221)) (lf 2007219) (lf 105557411676171)) (node (node (lf 103914386137229) (lf 9150539925943575281722) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713566560397) (lf 1071950179198124044) (lf 112713566560397) (lf 112713566560397)) (lf 3260675) (lf 7084387479601361141788)) (node (node (lf 102266125508770) (lf 8265123246295321624660) (lf 102266125508770) (lf 102266125508770)) (node (lf 66526963769417) (lf 15973417048) (lf 66526963769417) (lf 66526963769417)) (lf 3359035) (lf 112163608428616))) (node (node (node (lf 1409392645) (lf 136347495350324) (lf 1409392645) (lf 1409392645)) (node (lf 4228309023) (lf 1130507970409906202) (lf 4228309023) (lf 4228309023)) (lf 66527500755045) (lf 3408249)) (node (node (lf 1220629) (lf 1026926274868150326) (lf 1220629) (lf 1220629)) (node (lf 48933166964805) (lf 1130514570432561222) (lf 48933166964805) (lf 48933166964805)) (lf 2040053) (lf 1008911876090232843)) (node (node (lf 10625612834976808796176) (lf 8412634137495366893632) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1958087) (lf 7674701303260138422298) (lf 1958087) (lf 1958087)) (lf 3326221) (lf 9150593952646429409308)) (node (node (lf 8707709976289488486564) (lf 1035947768177016922) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1126020317460381850) (lf 8560226106682844512324) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3342661) (lf 136353669906516))) (node (node (node (lf 188423) (lf 1035933474257109044) (lf 188423) (lf 188423)) (node (lf 4765294659) (lf 16846274592) (lf 4765294659) (lf 4765294659)) (lf 136355080077512) (lf 3408255)) (node (node (lf 10256632915856606773254) (lf 1026937269984591926) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 48933703852041) (lf 134706148212840) (lf 48933703852041) (lf 48933703852041)) (lf 1693419988264583272) (lf 94568469331996)) (node (node (lf 12013887651) (lf 9150611986836148224064) (lf 12013887651) (lf 12013887651)) (node (lf 5704933395) (lf 828755801064947750) (lf 5704933395) (lf 5704933395)) (lf 3391773) (lf 15033172020)) (node (node (lf 12886352044) (lf 1130494775062216712) (lf 12886352044) (lf 12886352044)) (lf 1585320401457250336) (lf 3391829) (lf 981879282806980652))) (node (node (node (lf 42334217707533) (lf 981901273039798324) (lf 42334217707533) (lf 42334217707533)) (node (lf 55531042086981) (lf 138004682555430) (lf 55531042086981) (lf 55531042086981)) (lf 202317119488048) (lf 425995)) (node (node (lf 120409073868947) (lf 136347495776310) (lf 120409073868947) (lf 120409073868947)) (node (lf 58829979623499) (lf 891787498916200456) (lf 58829979623499) (lf 58829979623499)) (lf 2007229) (lf 85765531271196)) (node (node (lf 10846928735012479320070) (lf 9150593976835685220424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102762974708232082422267924) (lf 882806693846089776) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3260715) (lf 105565599039546)) (node (node (lf 1387172460461588500) (lf 1130496974353940492) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15369789635) (lf 3342687) (lf 8043645201829859950636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900881645305900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685107357) (lf 16845832214) (lf 12685107357) (lf 12685107357)) (lf 13208400238713586335782) (lf 3539307)) (node (node (lf 3288604689) (lf 954865381221548086) (lf 3288604689) (lf 3288604689)) (node (lf 8412634141899923931268) (lf 1130512370872401982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023603) (lf 7113981963)) (node (node (lf 846763051944411276) (lf 9150593969139103825978) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 936861435992506508) (lf 936849886958714892) (lf 936861435992506508) (lf 936861435992506508)) (lf 3482023) (lf 837755299711893532)) (node (node (lf 26941055131661) (lf 8412724220483030745172) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794139) (lf 936853182003937342) (lf 1794139) (lf 1794139)) (lf 3522875) (lf 126457259802696))) (node (node (node (lf 4630814725) (lf 954865381221548084) (lf 4630814725) (lf 4630814725)) (node (lf 1573055) (lf 1130525562596212762) (lf 1573055) (lf 1573055)) (lf 8121032805) (lf 3506553)) (node (node (lf 46732801122309) (lf 981894675969933366) (lf 46732801122309) (lf 46732801122309)) (node (lf 57729796874311) (lf 1130531063107223622) (lf 57729796874311) (lf 57729796874311)) (lf 991351) (lf 112157300195339)) (node (node (lf 2617548835) (lf 8265096213702441074752) (lf 2617548835) (lf 2617548835)) (node (lf 5436448841) (lf 101166210138144) (lf 5436448841) (lf 5436448841)) (lf 3260687) (lf 116559775957036)) (node (node (lf 8707709976289488437388) (lf 1026943867457142880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1576312652513886238) (lf 1071971073811677254) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3260743) (lf 125359358771296))) (node (node (node (lf 1188959098322862084) (lf 954873077803057204) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 13624713411) (lf 138004682539044) (lf 13624713411) (lf 13624713411)) (lf 199018785882154) (lf 3539327)) (node (node (lf 12349243528) (lf 1026940568519524406) (lf 12349243528) (lf 12349243528)) (node (lf 128106595147973) (lf 882806691161735176) (lf 128106595147973) (lf 128106595147973)) (lf 141303956185273) (lf 105563585773596)) (node (node (lf 55528894341157) (lf 8265060189303468556360) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916691) (lf 891813892429758502) (lf 14295916691) (lf 14295916691)) (lf 3522845) (lf 16643981364)) (node (node (lf 1466419) (lf 1130511267736879112) (lf 1466419) (lf 1466419)) (lf 15101313232) (lf 3539285) (lf 1116987273641361452))) (node (node (node (lf 81000834017446539126980612) (lf 1117009263874179124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97926681115941660810297348) (lf 1130514568553513002) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 958515) (lf 14227767307)) (node (node (lf 981886983818403986) (lf 8043645209526441345082) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 120410282221763) (lf 8191291192222633558024) (lf 120410282221763) (lf 120410282221763)) (lf 25636552798) (lf 954848888547082268)) (node (node (lf 15436406946) (lf 1117002666804592712) (lf 15436406946) (lf 15436406946)) (node (lf 134154714497172) (lf 130853695586352) (lf 134154714497172) (lf 134154714497172)) (lf 3522861) (lf 123157785346106)) (node (node (lf 11437512780695877238806) (lf 1130514566540247052) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1876069) (lf 3514795) (lf 7822320301741961707564)))) (node (node (node (node (lf 1335443) (lf 105557411676212) (lf 1335443) (lf 1335443)) (node (lf 1564735) (lf 138002668584982) (lf 1564735) (lf 1564735)) (lf 9076870068535266394310) (lf 3457393)) (node (node (lf 1543675923) (lf 1035930175722176566) (lf 1543675923) (lf 1543675923)) (node (lf 12027736542807803314182) (lf 104461457096766) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1859795) (lf 918836583665713163)) (node (node (lf 4228128799) (lf 8043681241621995257920) (lf 4228128799) (lf 4228128799)) (node (lf 1712331) (lf 7010456383720266088468) (lf 1712331) (lf 1712331)) (lf 3227913) (lf 8043645193033766928412)) (node (node (lf 1351106279510458380) (lf 1026937270387376212) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1558297154224275482) (lf 130854635110462) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375425) (lf 123158993305676))) (node (node (node (lf 13221568645) (lf 1035930175722176564) (lf 13221568645) (lf 13221568645)) (node (lf 175926223028272) (lf 138000118136864) (lf 175926223028272) (lf 175926223028272)) (lf 136904835916005) (lf 3391869)) (node (node (lf 117108525670547) (lf 954875276826345526) (lf 117108525670547) (lf 117108525670547)) (node (lf 57729259986953) (lf 1130525565817438282) (lf 57729259986953) (lf 57729259986953)) (lf 974903) (lf 119853881704459)) (node (node (lf 6644097059) (lf 8412697187890150195264) (lf 6644097059) (lf 6644097059)) (node (lf 14027432137) (lf 999906875724562464) (lf 14027432137) (lf 14027432137)) (lf 3227927) (lf 136350985551916)) (node (node (lf 3154468903) (lf 9150621013826612281444) (lf 3154468903) (lf 3154468903)) (node (lf 1827035) (lf 130855843070032) (lf 1827035) (lf 1827035)) (lf 3375437) (lf 126459138850916))) (node (node (node (lf 1188989885118226438) (lf 1117002666804314164) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 14161633475) (lf 138001058676774) (lf 14161633475) (lf 14161633475)) (lf 15906480301) (lf 837755296490422283)) (node (node (lf 50031738724379) (lf 1026943867054456886) (lf 50031738724379) (lf 50031738724379)) (node (lf 128106595147913) (lf 7305766411889671651336) (lf 128106595147913) (lf 128106595147913)) (lf 2056411) (lf 119857237147676)) (node (node (lf 125905692565637) (lf 8265096218100487585864) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 999900283486847014) (lf 14698569923) (lf 14698569923)) (lf 3277089) (lf 13690830902)) (node (node (lf 3557187603) (lf 137997836812296) (lf 3557187603) (lf 3557187603)) (lf 1859683) (lf 3359067) (lf 1008900880973873196))) (node (node (node (lf 94568470126724) (lf 119853881704500) (lf 94568470126724) (lf 94568470126724)) (node (lf 125907840311491) (lf 138004682588202) (lf 125907840311491) (lf 125907840311491)) (lf 811091) (lf 837764092583575563)) (node (node (lf 18143888236557) (lf 9150449853951027707962) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535388921869) (lf 7010456379322219577356) (lf 44535388921869) (lf 44535388921869)) (lf 17249018081) (lf 1035913683047710748)) (node (node (lf 58826892337187) (lf 8486484170782192386124) (lf 58826892337187) (lf 58826892337187)) (node (lf 14899888326) (lf 107764488273988) (lf 14899888326) (lf 14899888326)) (lf 3375413) (lf 112163071557696)) (node (node (lf 34638576050203) (lf 137998641578004) (lf 34638576050203) (lf 34638576050203)) (lf 13134604253569890156580) (lf 3457381) (lf 9150485875051465343020))))) (node (node (node (node (node (lf 286725) (lf 9150539918246993887276) (lf 286725) (lf 286725)) (node (lf 102816351084699) (lf 1130514567077117972) (lf 102816351084699) (lf 102816351084699)) (lf 9003074085041039229092) (lf 3211625)) (node (node (lf 1140957193) (lf 1117015860944044084) (lf 1140957193) (lf 1140957193)) (node (lf 117111478853765) (lf 1130517867491098672) (lf 117111478853765) (lf 117111478853765)) (lf 2056437) (lf 136347495333899)) (node (node (lf 1279038238836817932) (lf 9150485882748046737466) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1495237412451287052) (lf 828753600296828940) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3195139) (lf 1026906483658768412)) (node (node (lf 102815948431523) (lf 9150611993433217990732) (lf 102815948431523) (lf 102815948431523)) (node (lf 53332287332425) (lf 936859785516154954) (lf 53332287332425) (lf 53332287332425)) (lf 3359031) (lf 126456722931776))) (node (node (node (lf 872488965) (lf 123151745204276) (lf 872488965) (lf 872488965)) (node (lf 4228341815) (lf 1130494776270176282) (lf 4228341815) (lf 4228341815)) (lf 9076870067985174806694) (lf 3424627)) (node (node (lf 10403094675) (lf 954868679756480566) (lf 10403094675) (lf 10403094675)) (node (lf 1892551) (lf 1130512371275055172) (lf 1892551) (lf 1892551)) (lf 958565) (lf 918839882200645643)) (node (node (lf 4228112407) (lf 7822338327135587500096) (lf 4228112407) (lf 4228112407)) (node (lf 1827019) (lf 114355115524118) (lf 1827019) (lf 1827019)) (lf 3195149) (lf 9150485866255372320796)) (node (node (lf 95119232770189) (lf 9150593986731289870426) (lf 95119232770189) (lf 95119232770189)) (node (lf 1126021967331868874) (lf 7674755369545411149892) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3547567) (lf 125358553464916))) (node (node (node (lf 13221666949) (lf 981890277923356724) (lf 13221666949) (lf 13221666949)) (node (lf 141300197744817) (lf 138002265882656) (lf 141300197744817) (lf 141300197744817)) (lf 136355080093924) (lf 3539325)) (node (node (lf 954848892909928580) (lf 1117004865827602486) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 48933166948361) (lf 16846274648) (lf 48933166948361) (lf 48933166948361)) (lf 2039929) (lf 1117015860944044043)) (node (node (lf 11476983971) (lf 1008911876761583680) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 8560081973902582349860) (lf 1728595) (lf 1728595)) (lf 3244315) (lf 13690830900)) (node (node (lf 4362477613) (lf 137997836271624) (lf 4362477613) (lf 4362477613)) (lf 53332287299617) (lf 3260753) (lf 94561624293420))) (node (node (node (lf 614411) (lf 1035940071326974004) (lf 614411) (lf 614411)) (node (lf 46734412161093) (lf 1130517866820010022) (lf 46734412161093) (lf 46734412161093)) (lf 24696913968) (lf 1008892084880637963)) (node (node (lf 102814874558611) (lf 125351439925302) (lf 102814874558611) (lf 102814874558611)) (node (lf 936859236700815496) (lf 882780299661443080) (lf 936859236700815496) (lf 936859236700815496)) (lf 2056381) (lf 136349911810076)) (node (node (lf 125355869642884) (lf 9150566955237920948296) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933972254741) (lf 1071971071664193574) (lf 48933972254741) (lf 48933972254741)) (lf 3260711) (lf 15435874358)) (node (node (lf 1387172460461703204) (lf 1130488178260787212) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 7181459523) (lf 3539291) (lf 7084387488397454164012)))) (node (node (node (node (lf 286739) (lf 981879283881033772) (lf 286739) (lf 286739)) (node (lf 9224218816401005428890) (lf 137999849668630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1892455) (lf 3441003)) (node (node (lf 2214731785) (lf 864793387331960886) (lf 2214731785) (lf 2214731785)) (node (lf 125907840311429) (lf 138001461477438) (lf 125907840311429) (lf 125907840311429)) (lf 2056439) (lf 112155286749195)) (node (node (lf 86321998758028) (lf 8265123232001670463546) (lf 86321998758028) (lf 86321998758028)) (node (lf 114912724033677) (lf 828759097855049740) (lf 114912724033677) (lf 114912724033677)) (lf 3293443) (lf 7527109337371195686940)) (node (node (lf 12483649698) (lf 8412697198885266473044) (lf 12483649698) (lf 12483649698)) (node (lf 1549291054346960968) (lf 130857454469224) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3391803) (lf 116561655005256))) (node (node (node (lf 2483134469) (lf 864793387331960884) (lf 2483134469) (lf 2483134469)) (node (lf 96111964126363120197550110) (lf 1130512368456482842) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8121032807) (lf 3424633)) (node (node (lf 29139004465171) (lf 1035933474257109046) (lf 29139004465171) (lf 29139004465171)) (node (lf 57729259987013) (lf 1130517868967493702) (lf 57729259987013) (lf 57729259987013)) (lf 2007269) (lf 105560230330379)) (node (node (lf 10625756950164884652048) (lf 8486421113790339317824) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1958111) (lf 7674728324857902694426) (lf 1958111) (lf 1958111)) (lf 3162383) (lf 11543150636)) (node (node (lf 8707655931444491223180) (lf 9150621008329054142554) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1826911) (lf 999906875724726340) (lf 1826911) (lf 1826911)) (lf 3162439) (lf 123159932829786))) (node (node (node (lf 319495) (lf 105560230330420) (lf 319495) (lf 319495)) (node (lf 5033730115) (lf 1130507971080994852) (lf 5033730115) (lf 5033730115)) (lf 58830516477995) (lf 3441023)) (node (node (lf 12416360585) (lf 116555346772022) (lf 12416360585) (lf 12416360585)) (node (lf 57729796874249) (lf 138004683096168) (lf 57729796874249) (lf 57729796874249)) (lf 1693419988264583256) (lf 10469408796)) (node (node (lf 15235113123) (lf 9150620994035402981440) (lf 15235113123) (lf 15235113123)) (node (lf 1745107) (lf 7453250308979743342630) (lf 1745107) (lf 1745107)) (lf 3440925) (lf 15301640244)) (node (node (lf 1450156) (lf 1130496974085505032) (lf 1450156) (lf 1450156)) (lf 1585320401054597152) (lf 3424597) (lf 1008900880973856812))) (node (node (node (lf 42334217805837) (lf 1008922871206674484) (lf 42334217805837) (lf 42334217805837)) (node (lf 46734412128261) (lf 1130500274902138922) (lf 46734412128261) (lf 46734412128261)) (lf 974965) (lf 12482723851)) (node (node (lf 102265051635858) (lf 7379562422871689527354) (lf 102265051635858) (lf 102265051635858)) (node (lf 58829979607107) (lf 8560181037701221892104) (lf 58829979607107) (lf 58829979607107)) (lf 1941693) (lf 837755296490618908)) (node (node (lf 10847144907794593103878) (lf 8486529204579442917448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12544308434414017740820) (lf 130854233178160) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3309867) (lf 109963645616186)) (node (node (lf 34638307581975) (lf 1130500272888872972) (lf 34638307581975) (lf 34638307581975)) (lf 15369789603) (lf 3408225) (lf 864785693569187884)))) (node (node (node (node (lf 1204357) (lf 9150593961442522431532) (lf 1204357) (lf 1204357)) (node (lf 12953559213) (lf 138001460477974) (lf 12953559213) (lf 12953559213)) (lf 131407277777095) (lf 3285391)) (node (node (lf 5436088337) (lf 981886979388424246) (lf 5436088337) (lf 5436088337)) (node (lf 8412670170696942895236) (lf 1130514569895690302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056419) (lf 136347495350279)) (node (node (lf 103364630315148) (lf 9150620990736868098106) (lf 103364630315148) (lf 103364630315148)) (node (lf 1062963875027697804) (lf 7674728317161321299980) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3383707) (lf 9150422815860589019164)) (node (node (lf 24741897609229) (lf 8486511196778003169364) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909905995) (lf 8191291221909447508030) (lf 52232909905995) (lf 52232909905995)) (lf 3277119) (lf 136352864600136))) (node (node (node (lf 9463472261) (lf 981886979388424244) (lf 9463472261) (lf 9463472261)) (node (lf 1564858) (lf 1130531060154433562) (lf 1564858) (lf 1564858)) (lf 7047258185) (lf 3187075)) (node (node (lf 10182981059645083369476) (lf 1008916274136809526) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 44535120453641) (lf 138004682817606) (lf 44535120453641) (lf 44535120453641)) (lf 8121147495) (lf 116555346771979)) (node (node (lf 2885984291) (lf 954868681233039424) (lf 2885984291) (lf 2885984291)) (node (lf 6510223437) (lf 936853181466918944) (lf 6510223437) (lf 6510223437)) (lf 3293455) (lf 119858310889516)) (node (node (lf 3288719403) (lf 9150612004428334268512) (lf 3288719403) (lf 3288719403)) (node (lf 15101321435) (lf 1044943972181147718) (lf 15101321435) (lf 15101321435)) (lf 3342663) (lf 126458870415456))) (node (node (node (lf 9740205138888510980100) (lf 981894675969933364) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 14161584323) (lf 1130496976098770982) (lf 14161584323) (lf 14161584323)) (lf 1630361895557480490) (lf 10469212171)) (node (node (lf 1507464) (lf 1035947767908483126) (lf 1507464) (lf 1507464)) (node (lf 110514274869385) (lf 891813890416492552) (lf 110514274869385) (lf 110514274869385)) (lf 1153058410315284712) (lf 109961632350236)) (node (node (lf 10773132750418740527108) (lf 918844282260521032) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1794259) (lf 909828290939273254) (lf 1794259) (lf 1794259)) (lf 3178785) (lf 12482723894)) (node (node (lf 3691421747) (lf 1130512367248523272) (lf 3691421747) (lf 3691421747)) (lf 17181712606) (lf 3178841) (lf 900814488306368556))) (node (node (node (lf 95118293049477) (lf 1008926169741606964) (lf 95118293049477) (lf 95118293049477)) (node (lf 117111478853827) (lf 1130517867088445482) (lf 117111478853827) (lf 117111478853827)) (lf 974947) (lf 15033171979)) (node (node (lf 119859250946194) (lf 8265006138411358617658) (lf 119859250946194) (lf 119859250946194)) (node (lf 119860459299010) (lf 8560226073697495678984) (lf 119860459299010) (lf 119860459299010)) (lf 25636552766) (lf 981870486713958428)) (node (node (lf 15436406946) (lf 8265096220299510841420) (lf 15436406946) (lf 15436406946)) (node (lf 1098995421161226388) (lf 891820490707484740) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178801) (lf 12483117114)) (node (node (lf 16711688377) (lf 1130517865075179532) (lf 16711688377) (lf 16711688377)) (lf 57731139018789) (lf 3375461) (lf 8043681230626878980140)))) (node (node (node (node (lf 1597587) (lf 109955995058228) (lf 1597587) (lf 1597587)) (node (lf 35738356244535) (lf 16845045782) (lf 35738356244535) (lf 35738356244535)) (lf 9076870068535266394278) (lf 3482023)) (node (node (lf 1812111379) (lf 102261695397942) (lf 1812111379) (lf 1812111379)) (node (lf 1468229558381068294) (lf 138001460691006) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1859763) (lf 981886979388424203)) (node (node (lf 6375612447) (lf 8265042170506912530496) (lf 6375612447) (lf 6375612447)) (node (lf 1712327) (lf 855765297221861396) (lf 1712327) (lf 1712327)) (lf 3260681) (lf 8265006121918684200988)) (node (node (lf 1351104630041640972) (lf 9150611997831264501844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1558297154224209946) (lf 1071984267414536254) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408193) (lf 125358016593996))) (node (node (node (lf 10000375941) (lf 1116994970222805044) (lf 10000375941) (lf 10000375941)) (node (lf 175926223028256) (lf 138000520839200) (lf 175926223028256) (lf 175926223028256)) (lf 128108608659657) (lf 3416479)) (node (node (lf 10537312389) (lf 981896874993221686) (lf 10537312389) (lf 10537312389)) (node (lf 48933703852101) (lf 138004682850378) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 1117012562409111559)) (node (node (lf 11208532131) (lf 8486484164185122619456) (lf 11208532131) (lf 11208532131)) (node (lf 15101206733) (lf 936859778536783904) (lf 15101206733) (lf 15101206733)) (lf 3277079) (lf 442420)) (node (node (lf 4228243499) (lf 1117018059967381604) (lf 4228243499) (lf 4228243499)) (node (lf 1843297) (lf 1071984268622495824) (lf 1843297) (lf 1843297)) (lf 3457357) (lf 15301689444))) (node (node (node (lf 13422895236) (lf 954875276826345524) (lf 13422895236) (lf 13422895236)) (node (lf 15235375299) (lf 1130507971215212582) (lf 15235375299) (lf 15235375299)) (lf 130307430383788) (lf 864776894657298443)) (node (node (lf 85231410240267290920763402) (lf 1035951066443415606) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 114912455598217) (lf 7674701293364533772296) (lf 114912455598217) (lf 114912455598217)) (lf 2056379) (lf 123155772080156)) (node (node (lf 94569074278532) (lf 954873079279550536) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569875) (lf 1044936279760633894) (lf 14698569875) (lf 14698569875)) (lf 3326241) (lf 14227767350)) (node (node (lf 3959873587) (lf 1130525561388253192) (lf 3959873587) (lf 3959873587)) (lf 6913040483) (lf 3391835) (lf 1026915279751790636))) (node (node (node (lf 112160656171140) (lf 1117012562409111604) (lf 112160656171140) (lf 112160656171140)) (node (lf 125908377182403) (lf 101166881873968) (lf 125908377182403) (lf 125908377182403)) (lf 811059) (lf 864785690750451723)) (node (node (lf 15944730714125) (lf 7527172404258653405242) (lf 15944730714125) (lf 15944730714125)) (node (lf 42336231399437) (lf 7453178237092054122508) (lf 42336231399437) (lf 42336231399437)) (lf 17249018049) (lf 1116978477548339228)) (node (node (lf 58827831877675) (lf 981896876067078220) (lf 58827831877675) (lf 58827831877675)) (node (lf 16510599378) (lf 130855038550084) (lf 16510599378) (lf 16510599378)) (lf 3391797) (lf 116561118134336)) (node (node (lf 1414164371814629418) (lf 1130488178797658132) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13134604255219358924836) (lf 3506533) (lf 8265060173910305767468))))) (node (node (node (node (node (lf 548869) (lf 8265123224305089069100) (lf 548869) (lf 548869)) (node (lf 9224227824150620029098) (lf 1130517865612050452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9003056068993060733092) (lf 3228009)) (node (node (lf 2214731789) (lf 125351439925300) (lf 2214731789) (lf 2214731789)) (node (lf 125907571875973) (lf 1130525564072607792) (lf 125907571875973) (lf 125907571875973)) (lf 2007267) (lf 102258474139655)) (node (node (lf 1279039888305586188) (lf 8043699252721969889338) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1495239061920055308) (lf 828755799320117260) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3227907) (lf 1035913683047727132)) (node (node (lf 11544125602) (lf 9150621000632472748108) (lf 11544125602) (lf 11544125602)) (node (lf 66526963769429) (lf 114361558040656) (lf 66526963769429) (lf 66526963769429)) (lf 3408183) (lf 12885770304))) (node (node (node (lf 2483101701) (lf 125351036895284) (lf 2483101701) (lf 2483101701)) (node (lf 4228341807) (lf 1130496975293464602) (lf 4228341807) (lf 4228341807)) (lf 1908841) (lf 3252619)) (node (node (lf 12013756563) (lf 981890277923356726) (lf 12013756563) (lf 12013756563)) (node (lf 1646665) (lf 1130514570298343492) (lf 1646665) (lf 1646665)) (lf 958549) (lf 981890277923356679)) (node (node (lf 6375858207) (lf 8043699256020504772672) (lf 6375858207) (lf 6375858207)) (node (lf 1958091) (lf 855768595756744730) (lf 1958091) (lf 1958091)) (lf 3244301) (lf 8486421093999130017820)) (node (node (lf 97318390243469) (lf 1026940568922259546) (lf 97318390243469) (lf 97318390243469)) (node (lf 1126021967331868826) (lf 936856480538820676) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178821) (lf 126458065109076))) (node (node (node (lf 13221798021) (lf 1008911876090232884) (lf 13221798021) (lf 13221798021)) (node (lf 1153027620231151800) (lf 138002668584992) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108541542600) (lf 3359103)) (node (node (lf 10256632915856606773254) (lf 981901273039798326) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 57729259970569) (lf 138004683014238) (lf 57729259970569) (lf 57729259970569)) (lf 66528440295513) (lf 125351439925259)) (node (node (lf 12013854883) (lf 9150593972437638709312) (lf 12013854883) (lf 12013854883)) (node (lf 6107603027) (lf 7674728330355460833316) (lf 6107603027) (lf 6107603027)) (lf 3277083) (lf 14227767348)) (node (node (lf 3288702993) (lf 1130488177992351752) (lf 3288702993) (lf 3288702993)) (lf 1585320401457315920) (lf 3342673) (lf 900814488306352172))) (node (node (node (lf 1155085) (lf 112157300195380) (lf 1155085) (lf 1155085)) (node (lf 55530505183301) (lf 137999850078246) (lf 55530505183301) (lf 55530505183301)) (lf 24696717360) (lf 85769020735499)) (node (node (lf 120407060603027) (lf 1117018059967332406) (lf 120407060603027) (lf 120407060603027)) (node (lf 1044949476249747592) (lf 8560172030501967134728) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2105581) (lf 7379472334386467536924)) (node (node (lf 1368103) (lf 8412724213885960978504) (lf 1368103) (lf 1368103)) (node (lf 12544308436063486623812) (lf 828759099868315690) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3309863) (lf 868406)) (node (node (lf 1387172460461703188) (lf 137998104789004) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 7181459491) (lf 3277151) (lf 8043618180232095678508)))) (node (node (node (node (lf 548883) (lf 9150566939844758159404) (lf 548883) (lf 548883)) (node (lf 12953559227) (lf 138000118136854) (lf 12953559227) (lf 12953559227)) (lf 57731273252903) (lf 3457387)) (node (node (lf 3288473609) (lf 900822184887795766) (lf 3288473609) (lf 3288473609)) (node (lf 125908377182341) (lf 138002266783818) (lf 125908377182341) (lf 125908377182341)) (lf 2023651) (lf 116553870131207)) (node (node (lf 103364630364308) (lf 981886980462428218) (lf 103364630364308) (lf 103364630364308)) (node (lf 130306155323533) (lf 882806691430170636) (lf 130306155323533) (lf 130306155323533)) (lf 3416479) (lf 8043618171436002656284)) (node (node (lf 1417261) (lf 981901274113589332) (lf 1417261) (lf 1417261)) (node (lf 1549304248486494280) (lf 7674737351848366751806) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3440955) (lf 123158724870216))) (node (node (node (lf 4630618117) (lf 900822184887795764) (lf 4630618117) (lf 4630618117)) (node (lf 12886466746) (lf 1130514567479771162) (lf 12886466746) (lf 12886466746)) (lf 7047274569) (lf 3449251)) (node (node (lf 46732801122323) (lf 1116998268757737526) (lf 46732801122323) (lf 46732801122323)) (node (lf 40136939708425) (lf 1130525565549002822) (lf 40136939708425) (lf 40136939708425)) (lf 2007253) (lf 981896874993221643)) (node (node (lf 10625756967207516225552) (lf 9150503900445091135552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1712209) (lf 7674755346455666966554) (lf 1712209) (lf 1712209)) (lf 3211535) (lf 11543167020)) (node (node (lf 8707709976289488486540) (lf 1117012562409242714) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510338139) (lf 1044942872669519940) (lf 6510338139) (lf 6510338139)) (lf 3211591) (lf 125358956118106))) (node (node (node (lf 581639) (lf 1116998268757737524) (lf 581639) (lf 581639)) (node (lf 5033746499) (lf 1130514568150859812) (lf 5033746499) (lf 5033746499)) (lf 199018786078794) (lf 3473791)) (node (node (lf 1212552) (lf 1117009263874179126) (lf 1212552) (lf 1212552)) (node (lf 57730333745161) (lf 7674539163777948139528) (lf 57730333745161) (lf 57730333745161)) (lf 1693419988130267224) (lf 10469425180)) (node (node (lf 8338730055520019054755) (lf 1116998268758081600) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698586323) (lf 828759099599880230) (lf 14698586323) (lf 14698586323)) (lf 3473693) (lf 15435874356)) (node (node (lf 1573041) (lf 1130500272620437512) (lf 1573041) (lf 1573041)) (lf 141302345490641) (lf 3473749) (lf 1026915279751774252))) (node (node (node (lf 80999653353768227677749252) (lf 1026937269984591924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97926090784102505085681668) (lf 1130507971483648042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 958563) (lf 12885426187)) (node (node (lf 119857237680274) (lf 7527136375461634375738) (lf 119857237680274) (lf 119857237680274)) (node (lf 12175256454401242972170) (lf 7674755336560062316552) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 1153058959936815292) (lf 864776894657495068)) (node (node (lf 88859811120685952352403462) (lf 9150611991234194735176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308436063486509076) (lf 7674728336952530599984) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3375405) (lf 116560715481146)) (node (node (lf 11437512784544503578662) (lf 1130507969470382092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504007363) (lf 3440993) (lf 9150449846254446313516)))) (node (node (node (node (lf 1335429) (lf 1116987273641803820) (lf 1335429) (lf 1335429)) (node (lf 12953559197) (lf 138001863180310) (lf 12953559197) (lf 12953559197)) (lf 131407277777063) (lf 3375473)) (node (node (lf 5436219409) (lf 1008908577555300406) (lf 5436219409) (lf 5436219409)) (node (lf 1630279) (lf 936853183950094398) (lf 1630279) (lf 1630279)) (lf 2056403) (lf 136347495350283)) (node (node (lf 2214846491) (lf 7527172407557188288576) (lf 2214846491) (lf 2214846491)) (node (lf 1062962225558880396) (lf 7674755338759085572108) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3178761) (lf 7379562406379015110684)) (node (node (lf 26941055082509) (lf 1008922871877861460) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909840411) (lf 8560226103384309628990) (lf 52232909840411) (lf 52232909840411)) (lf 3309887) (lf 116561923440716))) (node (node (node (lf 10000343173) (lf 1008908577555300404) (lf 10000343173) (lf 10000343173)) (node (lf 1581121) (lf 138004682457114) (lf 1581121) (lf 1581121)) (lf 8121032777) (lf 3219847)) (node (node (lf 10537312403) (lf 109958276907062) (lf 10537312403) (lf 10537312403)) (node (lf 57730333745223) (lf 1130517869235929162) (lf 57730333745223) (lf 57730333745223)) (lf 8121147447) (lf 1008926169741606923)) (node (node (lf 2886000675) (lf 9150539929242110165056) (lf 2886000675) (lf 2886000675)) (node (lf 6510223433) (lf 999903577189629984) (lf 6510223433) (lf 6510223433)) (lf 3326229) (lf 123156845821996)) (node (node (lf 3288719399) (lf 9150621011627589025888) (lf 3288719399) (lf 3288719399)) (node (lf 15101321435) (lf 8191291228506517274698) (lf 15101321435) (lf 15101321435)) (lf 3162443) (lf 15033253984))) (node (node (node (lf 9740205138888510980100) (lf 1008916274136809524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15235326147) (lf 1130500274633703462) (lf 15235326147) (lf 15235326147)) (lf 15906676941) (lf 774704900767711243)) (node (node (lf 12349243528) (lf 119853881704502) (lf 12349243528) (lf 12349243528)) (node (lf 128107132035271) (lf 936849886690279432) (lf 128107132035271) (lf 128107132035271)) (lf 1153058410315284664) (lf 112160655638556)) (node (node (lf 10773348923200854310916) (lf 9150503904843137646664) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 936849888703545382) (lf 1728707) (lf 1728707)) (lf 3211553) (lf 12885426230)) (node (node (lf 3959857203) (lf 1130514566271811592) (lf 3959857203) (lf 3959857203)) (lf 140752589668560) (lf 3277145) (lf 954857684640120876))) (node (node (node (lf 112710479093893) (lf 1026940568519524404) (lf 112710479093893) (lf 112710479093893)) (node (lf 125907571876035) (lf 138000118513706) (lf 125907571876035) (lf 125907571876035)) (lf 974931) (lf 16643981323)) (node (node (lf 1286173) (lf 8412580091001303466042) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 1044909887320686600) (lf 1679437) (lf 1679437)) (lf 210014640521278) (lf 1008892084880834588)) (node (node (lf 1884327) (lf 9150539935839179931724) (lf 1884327) (lf 1884327)) (node (lf 134154714382484) (lf 909834889216999492) (lf 134154714382484) (lf 134154714382484)) (lf 3211569) (lf 136351925076026)) (node (node (lf 16644571321) (lf 1130525561656688652) (lf 16644571321) (lf 16644571321)) (lf 13134604255219359170628) (lf 3391845) (lf 8265042159511796252716)))) (node (node (node (node (lf 1597603) (lf 112155286749236) (lf 1597603) (lf 1597603)) (node (lf 4362592315) (lf 138003608223766) (lf 4362592315) (lf 4362592315)) (lf 8781695141208057757862) (lf 3506545)) (node (node (lf 1812127763) (lf 1116994970222805046) (lf 1812127763) (lf 1812127763)) (node (lf 1646791) (lf 1130525565012131902) (lf 1646791) (lf 1646791)) (lf 1728691) (lf 1008908577555300359)) (node (node (lf 2080595991) (lf 8486403099391829803072) (lf 2080595991) (lf 2080595991)) (node (lf 1827025) (lf 101166210138134) (lf 1827025) (lf 1827025)) (lf 3293449) (lf 9150449837458353291292)) (node (node (lf 1351106279510409228) (lf 1035944469642133588) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1558295504352788506) (lf 7674737355146901635140) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440961) (lf 136353133035596))) (node (node (node (lf 11074117765) (lf 900825483422728244) (lf 11074117765) (lf 11074117765)) (node (lf 175926222913568) (lf 104461456883744) (lf 175926222913568) (lf 175926222913568)) (lf 136904835915977) (lf 3441021)) (node (node (lf 14295474325) (lf 1008918473160097846) (lf 14295474325) (lf 14295474325)) (node (lf 57729796874309) (lf 1130525566220091472) (lf 57729796874309) (lf 57729796874309)) (lf 16712130791) (lf 1117012562409111563)) (node (node (lf 11476967587) (lf 981890278997311552) (lf 11476967587) (lf 11476967587)) (node (lf 15101206729) (lf 828753601907441700) (lf 15101206729) (lf 15101206729)) (lf 3293463) (lf 12482723892)) (node (node (lf 4228243495) (lf 138001997799494) (lf 4228243495) (lf 4228243495)) (node (lf 53332690018385) (lf 130856782643288) (lf 53332690018385) (lf 53332690018385)) (lf 3490125) (lf 136354743648356))) (node (node (node (lf 106507) (lf 981896874993221684) (lf 106507) (lf 106507)) (node (lf 1613893) (lf 1130511269750145062) (lf 1613893) (lf 1613893)) (lf 1958118) (lf 918820090991050763)) (node (node (lf 85232590831888008332066826) (lf 123152416636982) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 128106595131529) (lf 855758701897170952) (lf 128106595131529) (lf 128106595131529)) (lf 3113076) (lf 125354795368476)) (node (node (lf 125355869642914) (lf 9150539933640156676168) (lf 125355869642914) (lf 125355869642914)) (node (lf 1744981) (lf 130854233096230) (lf 1744981) (lf 1744981)) (lf 3195173) (lf 14630469686)) (node (node (lf 12550824099) (lf 1103509461182251016) (lf 12550824099) (lf 12550824099)) (lf 7181475939) (lf 3440987) (lf 1035922479140749356))) (node (node (node (lf 112161729912964) (lf 1026943867054456884) (lf 112161729912964) (lf 112161729912964)) (node (lf 117111747322053) (lf 1130507971886301232) (lf 117111747322053) (lf 117111747322053)) (lf 679987) (lf 94565113888779)) (node (node (lf 18143888187405) (lf 7822320309438543102010) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388872717) (lf 1071941383104970764) (lf 44535388872717) (lf 44535388872717)) (lf 17248821441) (lf 837755296490635292)) (node (node (lf 58827831894059) (lf 9150566957436944203852) (lf 58827831894059) (lf 58827831894059)) (node (lf 16510501062) (lf 936857586492899398) (lf 16510501062) (lf 16510501062)) (lf 3424565) (lf 119859653066816)) (node (node (lf 1414164371814629402) (lf 137998641659924) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 130307766132901) (lf 3539301) (lf 8043735273822407524396))))))
set_option maxRecDepth 524288 in
private def p21037 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30aa66ecce719ba33ce1968aa299e30ad4024824f053133be53d8ca913f1339e673809119d63372673ccdd064a339c6768cdc819301240648a208a130484030850899db0ca41968ab48c17182c31e864b09e5339e66e8ce719d30cb455e4ce799ce06f403081210092020c29886270b6214bc31b85690a8633740c18ce919d70c7c1968ac299d301246744a0f8192283a53bcc53049e012414c82b914ed33a615a829899cf33741968a7b18a629ac10d8cbd024201842848a2099cb093c67282b91589339602482988acf14b431a85170ace062a671c1b9037e295a670c04909ba2984538818d026205b2527c321149d142604f81ed0a1133766688ac719ba0c8c6474aa3986e2a8a660c049156a33045544cdf804a01ca66ec39719b7334455e4cd78092093c66b4cd98092335e15a829a99ab020c29886270b620a6c669c40d08bd3346246849706560e0a3f2c1930fc9333e0078298949f012426e8a4514e62adc0468c53031a0ad4531813f037e293c61ec083004e30f2666ca7914ea0e5c18d8a729997001c02a4cc998a629ea663ca1f072e2862283c6270a0d331655181bd14f5330e1d68297191d330601482af00a9060e0de81fb001e004407182ed03051f9611c81fb0fc932fe28f81b914dd32f653581bf1545188e31e8623090132ee26e8cb9843e1d5265bc13703f6063c0c04cb5844232d262dc4db09ba229c11288f28193027c06445678092159a625c1fb0459310e046805b8092016a2b3c02700a5062e53d818b14a514fe246849700c601946218a728a3f06f40da8a7e800b012428f85e90ace05ac00680051895147e024851f0a7e316a65ac4db09ba087c44a4cb3844a1a62501ca0301360322658cc590a8915b62f4856c995f32bc51b418b827e062a657c1fb14f532b609f81ae995716642da4ca989ba068c0c44ca7827e05720d0c52f0105062e26e81a10315329607b812a98f731ec0954ca3892a12346414ca18a36149a64fc063030130862518c20993b30b40528114993711e427b4c5389ba314a64cc64b0b1b18f42c64c9798b2156264ac5c70a5716642954c938c5a167a648c4df0c5618f431d4c8f891a125c1bc4c3d987a0152646c015006a04540794c8589ca13840668246984312cc26540f189b6137407a80f109ca006c00a80a502ba069c08a45dd8c7a17722c5cc210b1518b6317862c8a6b14d4041477589ba1dd464282250ecd172e31e85ca991712a40eb81e6990b13743ba8751190a32260eb81fe990f12ec27a4c858b26169432984f509761d9a641c41d19030cac2104beb83ae07924ffc4db09ba029408480f293fb077411281fe93cb2fac4e349e393fe27f44f180f913c927f607f80fb13f927fe4ff8a2301fa279a63fca450232286263ec6270ac531ee2ac851b8c4e146a63cc093147131de02580c88a13012c2844c75812e020a639c6490b1531c6049808f1391149631b852497bb120426f8bdd0c4131be28a84f698db128c28a8c248beb2f342fa4c49890231242fa4c6b809a317a634c03500f5319e2728035006e044a632c5310105318e31385b098c301340278a6098bf04dc0b64c5d8036063262dc0530006031a2bbc6370aed3166313853a8a13020c29885090a76032a62bc06100c6289a62ac6350a7130f661e85168a8f18542a34c53828a0632628c43d02c116b631a85ac8a07140c2aa812c989f137426d80f0989b020c29885090a7603222b2c53d0c2a1592625c0c700a614e431a8516989319243104c4789ba0622622c0951585310e19183829883192c0b2c63d0c15057e0af801702c930fe08f8a20987b18d42964c3b812e15d60e485750a0614b40414c39956a0c8c55e4c3789ba08d261ac13d02e105ce09e81728c371194289c5130c3530ce25984f5179f2f3c2644c3180762f9a617c4b90c8f13d428ac6470a2a18e631c84de985b137426d80f497a712cc5e94c2b892e12341bf4c19895e09fc1b841499832162a0a3c14702921282614c0db0201309e31485150c8e309625984f68afb18f42be4c1d89be0f2c60e863a8287050c010450f8bba143c3258c23897613da610c5150b3608f22c2c6490b09307e1e385cb183b18f42f6457f895e0d3405f83728a2315fc11e85110b3d306e3238c198c9215ea60bc1e717ef137c5fb857e899b128c26641f589fa12ac26081f509ad189631284808b9b18bc2e64c158b92176e32485da982714442c481f098231374104820b03be061a607c54d181b18bc2bf4c0b842e13ba604c4f308c6191c3248616980f12b41b84c05828204fc6004c03980204fc0c3420d89ba08441064c0189ba08325ffc4c109b12ff62d98bfb8c2a14f21fec4a507fa2fe626f85f917ef18bc31f41438282050c250437b86460dea5fac4c109a92fce25f84d897e30ebc1e54bef8fde084447d4bed85be01721c0c38109220dea1e7c3cf09dd2fae4eb839713b92fa618e837a97cf0b7402e4be589be08ec31d863d0b392f8e10c84ee97c30bac1cc8bdf89be176c5eec6490c712f6e175845297b3128c26583f90c5617de31e85f6833306645ebc4df0ae218743204bd585d60e7a5e9c4cb17a313d45e7c629179b192432340a9815203ba5e5c49b09222f260b88420978f128c25b84cc86a70d441a98020978b07142354bc3838a0662264c4a309912f0619983371305) (q (ReplayFast.packedGroup 6 0x136c26e8687112a227451082ed013e29ac09b8509019614f429d86150c4e142c2b585450026060406e802300d2063c07b807b13f1287e00189e0941f028c53d4227891a125c1134a07958e13841eb8ac309b613740fd890d0786292a4facab7012a29124f7ca99012a29024e0c003139202544ec4383870606f40dd8a5c87070e0c53749bf872e16e61e183b28007028c00184db09ba03d40528051019d159e11c812a8a3f147c65f8a6c8a5729ac0f680c68007000c51b4383837e295214ecc5d01e903260928127143d000e0518aa309ba136c66e85670006023c0518a8b0006021467780a3865a3342050c23911e5020627284e10492015e65a8c5a801b08e462d4003986e000c55180a10006243c030804900ae028c0408c53197e020c29786370ad2150c66e81fb01c60384006809d01ee06040c78193032228244fc80c914a5028648780610092015c051808118a632fc04185310c4e14ec4e040038006243c030804900ae028c0408c53197e020c29786370ad2150c050829d06422a6214ec00319ba01840fd80e301c2003404e80f70302063c0c981910642281c4fa8a510193010c03d40a198a60c8453a40818102243c65e806100920322040c0810642000c66e84db09ba159c54c40818642015c00184dd14ca29d454c81bf031204840c789be80af028c54580a300060c845424003986e02840018c53198a01840248cdd053a2a8c09080830a5e18dc2dc85690a8614b431a85170a55000e48780a11546028465e80610092020c29686350a2e0a741c18c3900062aa402b400380c20124041852f0c6e16e42a18cdd0046001c001802505de037c4df89f905ee03dc0c78080937f01840248cdd196a15d2295c0d9187229ec65781830a560ccc177438381462a2c050c4dd046a0a740518cdd00c2012426d84dd070627bc6298cbf065a0c9c1958523137e2aac5578a93014229c24f7c29d00c20124196832b0a46298454981bf010614c4313856319a629840248c5f19c10e0e051832b15010a761c18c3f053a314c1c18c37198a2932295ccdd00c20124295429d853a30fc14e8a0f13de05e4526c2b500c20124041852f0c6e150c29686350a2e337406c805700062a8c65780e2941f30dc65e49ef89c6139405184dd053a29ec0c4818d027e06cc00f80610092020c29685310c6a189c28b85b113de339455e49ef852e136c17a830b19810a7626e832d053a08d4291429d986e0a722b3c1fb0ee10a7619382b50146018402484dd053a27bc0c6813f0ace297453f8a4d036e30f22b3c2b5014601840248ce30acd0a7619380a300c2012428f829d010527be19380a300c201245368a6f0372159e67c80828147339c051856706420cac55640a183f602824e0c049141d13c664b812e814730dc0514383892e123414b8227865a0e0a051c4f10146048429183291525028e1138aa30146314c1138cc500c201240418aa509e313c4487c121023e2852278c2271546028c6298227198a018402480830a62189c2d8852f0c6e150c6618cdd09e207ec071800f19b210340bb44f198a629e419285310c4e16c46298a7714e5089e0518c5319ba018402484db09ba0cb4193832b0a46089c54989bf14e22abc55581fb037a02864878083089a13c429786370a86028407145238242048c54f417f865e13841e183d702fd089e193832d0146314c0308049044e0a740418a41037a28ea113c32f0146314c66e8061009213841eb829d010605fc1e18a9f037a29e20bfc4db09ba24344d1817f044e29ba14eccd30a62189c2d8852f0c6e150c66b8cd919ee2a52051c4dd046a148c0518a9906422a8a051c52319d6148c14e8cbd0145159e55a831d1585028e09080610092020c29786370a86337426d84dd158e2704561856706362af40fd890f01c6113427880a1814602845ee429d8242148c0308049064e0c841958ab714ca2ab412781bf010614c431385b119a60a72291c9ef19e6148a527c5af0c6e16e2064c0830a62189c29d80c893df0484291806100920ca41968325197a020c29886270b6227bc5308cf114c527be4f782b519d927be03081210092020c29786370b7215a429686350a2e0cb4194832519ba2b145558a4f13de0bba562c0610242012404185310c4e16c429786370a86337456281fb199e038a562c061024201242b3808295530b2c562452b81c6000c02a45238a56148c549832b1545148e295804919ba148c0308121197a020c552c52f0c6e15a42a1812100c230e42b381830a5e18dc2dc8543024233740308c390ace0bbc0fd82f705f20bec0708aa913f203dc4f8c04100f9148e090806109ba0c9c1958aab14c206fc041852d0a5e18d431b85230a8615a42dc8a4f05de001c0c18a71195206244f8818f00e5293e0df806105ee0be417d8aa513e232a40208a71196e01fa4f7c049199514ae2958a9f14ba048c5518cdd00c201241938a95049e27bc6698cd693df16bc2d886370c4e16e429882ef01060bec0dd89ef195229ba295c061009204842958cbd010614c431385b10a5a18d428b85b5856a012467a452b864e048415a80610092137467c8083037a06fc5278a55049e32a40c4829913d2063c2da82fb0a56337a67cc0490a5e14c431b86270a8616c414c8cf782423374030800f049e038c0fd8a4e99eb332c14c4ce7852e) (ReplayFast.packedGroup 6 0x3cc08a8c85019a015c54782eb1426032c03d40a3801a139427084e30146032412381cb036227fc06840cb83da296a03dc07b114503260e78023019a0c8405082370192298c63f8a4513ea286455b8a05157207b404d83c509e2031a064c0230642138c064803500ba032c03f831105aa089a065c03500ba033419080d90eea117c6518c4f05be01e406580f105d604840f68a6505f2297a090c4db0ebd03c627083d9090a125c1b9875b03da29945008a6714be0d944ba83c51471032e27083d9090a125c1b98a1b141627ec50e8a17078a0d9417c89748193008c06684e5022a313a051c0f100190286025804d1419008e00189cb13ae27244e281bf023607b44f08065009a000c26e83211382020c29886270ac6334c0b78131026e06344e6400d804628bc0068c53146e0cac516824f1456289c0de8c57064201a45188a350566288c027811b012a3352034c41708bd008e0068c5318ae028c0118a9515460c84520811714fe024c629851f06562a4c02780830a6618542f38a99065a26fc54f402389c213940518249001a314c0118a83148a29cc11c81fb19d215aa011c4e109ca028c124800d0142008c0348cc903f603240404069801a028c27084e50492314c0118069065230aa034c2ed019607ec5438a49047201a2011c3210045032626d84e309ba00dc01a8c670076278c18b870f0e260bac3864023801a0cac05184e109ca0924050812118a6147c62b832d01920bb4011871b006a142429785310c6e189c2a185690b62060c22f8c530656008c206841705360a9c02e429b85362ab42308ab28143314c050832d143d07366228a4a814700340518a1f18a6139424684e3092e073461a81b1006a01740bb817f85420dfa051c32d001a314c62b852301462a5454f839715462a7c5208c5306420cac54c89ef152605fc1e1804f0317020c29986150bce0eca051ccdb001a334450f8c5309ca138c61a80a3031606c40e6418b892a123401a805d05c20b6420d817681472b1c0658a7a804713841eb84dd009e29c45578aad148607ec1e1869e801b0034011832d146d008e011800d145628946718a291446024c517806502360134041852d0c6a155411c80a3064228da051ca331446024c51883c3025d00360068023152a028c551418189762f72051ca5d065a028a070c03900b9028e1908a41022e018453f8093009a06dc54f80830a6618542f383970b722a6203dc21f00f501a626d84dd11e60e5c563400d81462af401180a300d22a2c0068a4b19c629ac11c812100c2013426e8ceb0312063c61d400d8046028c00684e109ca092429e8a48801b13842728249158e0e5c00640818d0e30aa034c0230146338c0908061151601a450f8081063e0ca46308a7b03f62b0c63a852f0c6e15a4070813714d5038601a84e30302063c03f831117da118456640818046028c27084e504922a2c27184dd035e29ec0408069063e008c0518a8b14f604dc0268ce30242018407086370a5e141c56140e183f601842b48181032627e2034c0230146138427282490b2a01a406480a119c603840658a688147028c26e8189031e008c671812100c2062c5318a83148a013411c80930ae9062e01180a309ba0634098832d09c2139412484db0e360c8419583d718c21f945328a39031629a23f2c0610242338c28485310c4e158c669816c8e37136c27084dd147a2a1c1cb832107ae2a141e18939043e2432343c2d900b9020651c87e513d101a60348a69072e02022cac4e109ca008c1248a5500d20bb2051c023014629cc0fd8a8309ca13841248a4504720cb42b5c4db09ba23cc2708abb075e0f5447a40a38642028a293c533010501a602684e109ca008c1248ce302420184293856b01020e5c52482390126020c29986150b2a01a4625456b950e14f61cb80568a4f13842728249065e29b451d8ccd0019032627284e309ba06bc08880c903f6149c29e839714921f944fb453d89b6137447987e70472064c4f3452789b6137451e89ed150e03ec1cb870e8193136c53689eb147629e407d8239072e1c6a050c00309b613744e689cf139227940fd80a08147028c52a81fb0046295c27284db09c213741248a39047223cc1cb832d14d1028e01180a319c61394270824901920cb4070c04d0242018417681fb026e142429786370a8615a40c0818f18d203dc07080dd013e331a284c507150a291c04980828a0f020c04b809514790bb627083d709b629b451d8a7914ea062e11c8397078624e2064c4e109ca008c12484e3062a044419684e509c606bc26d84e109ba0f5c0c581fb01920e5c3878907121a23cc3f3806d0252279a0c5c4e107ae29b44f58a3b14f229d417d8239078624a2051c003139a07ec19680a281970e5c50340c989ba27dc5248abf01f60bec38640a389c20f5c00184db09ba27944ee89d913920f0c486407b89b6137444e889505d62242011c0a3146e028c55180a3143e008c26e818d00f6005c14f805c80f7028c65e80231952323c18f807b14c6286455b89f30116142203dc4dd0312063c0c68c61026205e40308a21158633bc0c58ab5013e093c01682fb011601cc00985070a4d008e011807b121e28da03dc07b14560cb4064407b865a148a011cc57014628dc5078aa3157a0e0c0118a6b03da2882034c397198e07b4534402383f6))) (q (ReplayFast.packedGroup 6 0xfea501c4a3140332445e349ff838a2f924fdc39109aa14824fcc02505f601c24fbc50d080527d61de838c814f029c07a49f38b3a08f22b9c04b1899151608f85730a8a03724f7c135032a327a041c1b50392020c64f49ed88a227ae10d8179024927a628586510bc2140c22789e788ea13ca4f2cc0d0b3d278e03c811493c31d4c219874c93bb2f3427949db866e30224ecc3dd07f1275e27e84ee81db029407649d589f615424e9c4410aa127460c1849b0415273e2818452939b129c1d449cb87b20c7c1ea49c987ee14ec30649c7921e0dba4e2c1e908fa0fea4e1c4a9075111ae1d4851308d527061298290937f075429581e4921f1424201490d875e0f22483c34f056523ce2e585f707ee11ec1b3489d843e080244ac1d5044207c23f3c3a90a06115212ac49b06e2082c023825505211f961a682b28b1f163c6068c8a8eeb086c104471b8a0a100a389c4d90b750f1e2f683c68e1f097c0c1470d81d20a6a34fc283180d1a1e1f680208c930ebc1ce46458a1218cc26646438b9a0da2320c4b3099917be2f685ef0b9618b41b48477099918fe1f683eb004118f61a782268c7703a431bc355053518d6032806308a518be10884ee8c4f324c11e4625817e0aca310c1c50335187605881048c2b140c1d4460f8c72075c63982028c1313c42f0460783ae080a301c06500be17e22fdcc91099917e619a83028be7018402f85f18252040a2f5c5df0c5a13322f4c3df08a914d61a3839e845b13c42a7407b837208e429a807b0459179e01a807c8bc70eec1aa82268743116c18b40a9874202a22ecc03b17d9175e1aa83b5044d174601380548b8f095c14845c1869a060a2dfc347073116f602a8ca100e116e61a68c188b6f0f1419c45b184960a622d5c2ff00e116a628b8c55035916960f2857d0b3a08ea2d1c3c50259166663986388b2f09441484595878204b464b8c768b2730140ae40df98ee32c406f41ad823e027c63b41a9835a13b40d445898b820ce22c1cbf907f5016e28d805a8aef0c3403f457398b231da2b8c4050ad714bc11e425784ae095425045698a2a13ca2b3c4030a1a0f1a2b1c5070805157e1a3826506cd14fe1d6853e8ab712ac5ff40598092016202ac04900a90fee25283fa81bb018406e416b809a05aa039c05f00e5037e03080de81c701840714299809e0a620b6c04d02d90bbe03282ee80e3017c0384553866a0c020f4c4a903d1079e25481e683d712a40f5436b894e0daa1b7c4a706dd0db6253836c86d3129c1b441e589520792265c4a30995133e25184ce86cf129c1b343f7894a0fda1fcc4a507f115462558bf48a9718bc31245438c5e180a29ec62f0b1114ee31785f8875718f41d545398c7a152a299c6270c0d14c631a85b68a5f16942d1452d8b4a164a295c5a50b05148e2d285728a3f16942a9450d8be617c2285c5f30bc514262f985d08a0f17cc2df45058be61542281c61d0c1d13c630e85bc89bf18742fd43a58c920e9226cc6490c11135e2cc85ea89ab16642ec44978b32171a242c5990b55120630a85e6882f18542eb440b8c2a156a1bbc63706ed102631b85a8880f18dc2af44058c8a137a201c64309bd0eae31d84de8753190426f43a78c7e137a1d2c6210901004e28680128707142c00943778a0a004a029c08d0092014a1bac4a917d50dce2558bf286e312b4202420989ba0822176c4ab09a90ace25783728537136c1d3424989b60ea2123c4db0755089e26d83a4841712b42014207895a102a0e6c4ad080d072e2568408837b12bc1bb4183895e0dc20b7c4af06e904de25584d8826312ac26b412b89ba082a092c4dd040d000e00189da8243000c4ea40f38006274a078c0031399032e00189ca8193000c4e240c78006271a051c00313a1028622b84ee80a731ec029409b8c3a15c2041c5770ad1020622d8310800b023c002407b8bd2165a002c1250009008e61b800d801a008c61680a501a101be02f8089032e00b403740238102008c0068003010628544e88a9514fe01ec6278497153a290452e81b70006274408c80a1091a03dc02e809b01462a6204dc09300ca31d41e285030a59020e00680a109c2139401182490006121424b808313ae298c5418c7f148a286403d80cd03da024c11c8a05013614e41b98ab90c6a22942aa8365025e2a9c1e28be7156d020e0068023091a13842728249019201ec242805d01060b8426a81f68107028467180650106049406580a109b6137462780f501ee026406340cb80ca1422063c1250a5a14c431a86270aaa14ec06381ed14ae28e463c85668107282c508811b012608e4041852d0c6a155409580f7189d03260328ce30142000c26d84dd1396273c63889c5139207b40928239010614b429886350c4e155429d809b1386029465280f28137026c063402380460206006817100af006c6164023801a008c54a800313a2139426d84dd00ae32a40c6801b01e604540668a8c80af01945208a15023202841c18aa3064227bc04185310c4e14ec5468119000627440668a028047003402b8cbd09ca13840118247039d01ee01b80c88047008c066807b0102032627284db09ba3232051c2d906fd01ee01180cd157a28840928a09039a026c05080651442020c29886270a7614aa02bc321001a008c06c877509ca136c27184dd014632a40c683150036) (q (ReplayFast.packedGroup 6 0x126c24f8c0303960c2c0884cf9893a300a50ac4a7142927ae4f584f499ef086c0924cdb89860a841bc44b5896a336a67ac1d5030133ce0a98cf183aa0792677c26b094e100c1d38c390a0e14ec182819517452fce1098bf2958f2b1c2024ced937e1012675c06d0806141c1824a35870e02c451a4ce983aa338a61fc1290ae128d651a8c3e8a2308842884ce788062fdc0f3850919cb11fc1b64ce382a20792670c4b31969337e06c863699bb019c0d94cdb8856132a61ecc3d06d9336625485fa8ad715ac3294cd78442231a66ac3df17f20fe2549c3df1525334e26184a08c5f13743174cd19916079c0ea8898999f0c6c18c49d7842a275a666c60d0a762a32665c4a3094a2222664c5dd078d331e0558c8a998b02ac0f34cc3895613ec2774cc18976088427a4cbf8a1619442794cbd89861092510c4a914412ffe5ff846f08e211544e2839e97ff18e43f385db17fd05365ef8534827f053409f8370993f21ac64f88708bd712cc1c385eb192d32de1c3838912d1132621684c898cf140c10d8c6694d30a045344cb5870e17ea61fc4cd0c5615f42e58c3e8a2314445254cb18252041a657c90f06d92a7e06c821b0a96074c54f4ca982ca329630c846299470cdc2314ca1897213ca64fca8710d9325e1a38398991f00840f08c8d86b2128260ac3470a6a30541b34c85979a28da63fc4b30bd531ee00c816093af12ac4eb4c7983aa299a613cc27099931d62198a5098e3114c635c50318cf193c27a46278c4e2f1a630c28d02b6072a62fcc0d03cd317625184a710e5316e2198c57875618ac6104c53894a30e2626c435151d312e0948100988b02940624c3f86d230f623f81e698730f7c3f34c2b896617ea561c385070e216a4fbc12913ed165608e85948ba710ac2e94411897210422dac0910b6916ae046812c80e700b403942bb85762b0a071c12301c5022e04585aa8a8b027c2a24bd389462f4a4ecc42913b128de1108c22945f01840328a2f064e28da60cc4fb0261304e01a805c980f01fc00b818697ff11ec1cf4bf581d209225f9c0e90ce30a6c30ac49f1801181e03080630c0d158e33584a90ac6139c335867100be019430a86030d820c0c19783d897db0cbc1e84beb80c201941a2834f073e1ada30ac06500c6114c25486148ce312a403280630ce2115c3598be78c2a114a338c67109521b1c5e7c6150c6919c65e7866908b619c25e7c06300be054c0ce8523176b12a42024bad97d20f425d1c26b14092d3621a8b4c937710d4217843713751e4e216879296d31e445a6c4370f7d1e2e13582690f1525be2148435086625c24b6c96f085a25b20b5c133037e05aa59dc34f05352ce6250825707e30fc40104b2789662f3c27942ef849a0be41774b21828a061a58ec4c30835174e25a83dd0ba6132a58dc1d517b92c1e1a38366960302ac3f249f793ee0f321d1c3a301dd2be608c80930ae52bb60e2823e959b0bf40384073832e01ca563c52b03d52b1615b82c315c12b0e5618ba1059e2e8a561c2c5058e2ed215dc2af05760ae45d741bb837631aa1d2caed05562b9a09dc5c1018904be08c812e827304ec09c83a4957f16cc6318bfb18ca002463b4abd87d20dc2211c49b091e0dfa20fc423091e107a55dc4b309e52ae622d807906312ade12782ee956b15f40f24aa784262a9a138c27108121462559c5170b5a0a622d2c1d50b492abe2c081e4955b08846118aab84762aa6297865293c708644f14aa781d2043a552ca3319152a8e22c82068b6b14742d985b4953f08441044a9d84960aac14c4147828e05c254cc21309dd038e1cb80e2952b0d5c12e84a08bc70bc42f140df823e027c07c80de95270ea4281844e938b140c2f045d38c5617dc1fb44c9896a13221b5c2690ba60dac23d847f07f616040f345d38b9e174c26f852b13892a3e1348a8d87be0fda51ac47708f228d2543c3af150e11ec23b8a8b8c16113a543c3af13d20e62479c385086a09a44794a8588f60d8c1fd4a6987d229a24e0c3710416011c4e04a8380da2a061d484f1060d27261ef89c9089d0e661d783988aa7158c2a94a7f87c6113a53dc21908b601e40d7427784ee0a1c0104a77844208f21bac4a906e929d627e855094e30fa4150842094df02ac0f44a6d874e30340f24a6b89460e2c2fd4a69887a082a533c4bd07c62f7252fc1dd14bd29960cb8b0694c70f742528bdc94c30cdc51843c993ee0f2252fc225141d29761a083d894af2f3427a4a5581560db2529c50906cd29461d5862b099d2936256845909dd160626f8580949707540f34a498156044a523c4c302fd2916251822517a50dd65fb837494870f7c1fc4a4185d6113a51ec2eb073128ee1a38368947305f41758b69164207b45a64a3586d2079c519c52b0ba528c61d4851308c528b628185908c37186c1d44a2b8752137c1fb4a298a061142513c61508a1284e1d4851308cd28465098a11163a03f45804a2598261932509ca13164d288e3198bc69443075c60b4a1d875e0e6a50dc355048d04c626081309433152c3264a178a260ea2321c643074d2856487836694272c6c07f8afa942303e407d8af884cf1e943cb82670f19283e0be863918e607f2506c14b029a12821e1c3c3077e0f1459d43c3975a0f0c59c41a3834601fa505c4b909e9282613483fc940f0d1c1cd4a0587be) (ReplayFast.packedGroup 6 0xebc279402b842615fc2fd80f70055157e3228b06805712a40fc84030a0e1424285855f11c2260c4b586c50d86362c4d289b917a6075413284bb17c22f7417583051b12048c1f383e5005602bc06ec0dd0a8e0e0a2afc4a90c7213645e684030a16157c1c48cb712a6355c4b0455f8952100c2848cd9117e22d42af88d08bf712a42fd878f12b229444c8478f89522c9c254878e8bf712a44ba89991192256c4c5899705d612dc2fd840318ae141c1618cd6992f2f7c5034c8385d6325a63cc2651a1530d642e886b186721c41758c9e97a7260c6c589a517aa26e25cac4a9042626444cc8b27934235a44bb4a1d868e2f524dbc017003e0a424b8c91b04ca249a4a8c18718060dc23c7cc2b071625444ac8d6912b918ce202852b03ca11e42fd44cf868e2872218c3ed07d62e5219dc213030e115c105837104f630145ca42438426090c0c3845706760a040e5859300ee010c089433b88ae090c10981870afe18c42c981cb06e2097c13d84490986043c055833b068a10c43d584a7195d10c622b82130486061c3188593039609ec1b889950436109c5e9433b895a13746a98d7e8487115c0748631067632f4105828104be0dc42bf82131b2630d410d878f04861d4c5618d73099e30ca121c45701d218c465e833b04160dc41098d93186a1e3c10d828104be15fc25482430f5618cc6438347142a0e1461789708487115c6c68631197a0cec10583710426364c61a878f1aa2090c10d8281086212a42598cb5136e10b43da49b788be2e32218c37102a215fc218878f8986320a218c4b3086213d4325864d0afa18b40f284cd03aa361a318c45700ee0a3466744cf899e18ac31885cb0a262c1c43a885510f20cdc67e4633895223844db8d8b18f226e219dc33b197a365413d828104be109c07280e90afe11242618d7f068a1e3c5618b2706ce142431984cf0ea52c9e435887310da0ebc593478f84f6130c0728d7f068a0a0412f857f0f1e1eac50a87b9070a1e523c7c2810afe33fc6cb838707121e3a6cbc7a307161e326cac4570426072c6c9cca702ba077c0924d9191c20e1445c4c87895230bc4d6433b86760a0413d825f0436109c072857f0892130c6bf83451b222b0c61983670b9214245e68633099e321c4154c33986621ca6c8c33b04f636341408449098603946bf8d5104863644254834504be084c06b8115015632ba6c8c33b04360a04213857f1b221e8c3c6838b0f55035e0848c1301ad364661987aa9b1f075425b81ee86770cec65ec0e50c7d0cee22b81cb186a363c19d82a519790cee224829f0676115c18883250701363e22b8321064e0c426c6c5011aa1061e24e83ed030d246648c8932932b084c10481df172910c64ca895b08622f4a6c5c9a5068e26626c4c36d13312b0e561885b110a0e144394ac39b122b0c1c588529b13215c1c4886c92330e2c48c4d87871622c26c2c8c9071222d267dc45719f62fd26c1c13f172936066b781249aff12b459c4005837e07b40024d7d866a0cdc4284d7b875e21ea6bcc3e308a135de25d8c089aeb0cd42314d73886e1d0a6b8cd6f04112e561098d6f004203940c34b379ae22e541e28b369ae30f041df8b349adf077c0f08020982f12a460b4ccf999e0c5a6b6c81313fe25126b5c6390bb62f526b4c2eb0731359e25684dd03be0fb42504d6585d62a1a6b1c3e313da282a6b0c477043611441cd8d0782f2341a09bc43b026d357e28a8aba9abb02fc0de4d5b83a607926acc45f17112aae55584f49aaf0bac5ed8d4b089e05e410d847b025603645ea49299252330445f4cf9841633e41034d5585d62f9c1d4863902f2140c5e681250436352a6a9c1e1094133f6216846299af0b2418048c7918e071466b8cfc94d3115c5344d51895a115c54c4d4f884e11921ccc6390bb60ea428183af0c920e6406c847b08ee11546378d2382f2348a6a6c8d108a6352c2278179043611ec09580d9073d352e227847509e9352627481249a8f02c46254a4981622b1a0cec4a9074e0ea4606809b03d206740338a4894a30e2c21b8a5099b312dc66c4d458756350e2ce823e9a830714233499f931e34f44cf4b3989ba00840ef8b38956b204c4d98153086612cc55a4d3f84a60bd269ec3af1941269e49f880d134e235c2d2c1c502a616925ecc2890b812ad66108bd90c5611f455a4d3b82a633b269cc4a90e350fee0a983fa9a6f017406a4d35901e33cc46c4d3391b208844a04d31875e28da697c1531a3534b60a9873a830f061c6004c5f8946317a695c4a30bf534a60a987349a47086c09543fb874e303429d81e91a460fea68fc4a3074e303468f8a4a9a4f02ac0824d25808a0a4a62fccd9074e11e462f4d2384be02ac0b747cf90c601b43e74d2194fe26da68fc0ab056534760948a768eeb309406c87749a3712a46764be584422f9268cca7f1882282a68bc4a9075534560a98d1384421692529ca7f188232822feca8d14a617f2688c1530e61343e12d83789a1b2fe45464b1b87be129c58d87da9533137454c4d018bb613646804d0b868e2852542ca8517b934261c38cfe8a2304a428840fd81fa0c12683c0d9025534160a98cd49a07120c243841a9a0329fc43c8c97110117a60bc85e898cb005c0b84687840e0dc414686868a6714cc6324cff8966336267ecaab198133ee10980e90536)))) (q (q (ReplayFast.packedGroup 6 0xd0c1f246bf91aa330449e43e588be0f9448d8927066a10bc5de43e599821f641f288b28d7b0e641d782eb194224b451b88c28d2f1b143c78d630c8a202a34ac1a10c6210c413d8d6f08ae18c46c1821304660492218c63108ae10c4105436f8732133c1d782eb124a28dc45d40d7834202cc08d857f01ae12a4201850b0756192c25f83e90c0a0dbc267893f1982235a302c0d9095210142958213030e25441b881d319c5157e1f4821308ae18c41b882331b25061e27382ec81af15fc254855f0756101420186190c9614ac285899f04261a540c380d901ad157e2bf84570c620a3406c86050abd1a56267897d127e2034322c3351a81181614085cb997a082a2afc3ab08061864325850b133e133c4d5893f12c620341f2c42f03310dbe4c789351a6223321b6c261093e0c2e19282468343046c0d08441084e02cc25483ab0c32118c19a8337122e06643f84261846608220d0c6310236354426984411a6d06660e28464830f235c69e88e88167046c0fa80b281af07541a481e68167098406b84a9042606641d584030c72192c28584d9030e18ec1d684f309f211d410d80b2830f084c4948d570abd00c60c380310341066e3fe8d57100d066613080d70952046c4098981128a0eac20283a70c96148c2e681c50616066431d83ad146e237a0ccc813128a07142bf89970426061c25489a3068e0db40bc81990336054403381cd04be2954089436d89520f94095430b884e1104235833312d1098608d84a901ae0eac325826119f60eb4650828d087613cc25d88dc84c3035c14686310236035c254821308ae0eac30c85cb074e173420285230c9635440c3843b0b26072c130825f04f60d1c1b689950156086c0898a0b0616250c1b788108b9715fc4008933051a07146a7433b884e186a146c457042633e4146833a88731cdc0e2878081af046c0fa80e901b212a42bf821301ae0eac20186390c96142c26c84390b9612a41d5864b0abe12a4201850b0756192c1a38bd51251172e4c58d5712e910e6254894511be08846b640d781d212a408d8d5104aa0eac32580d70872157e49c8cc111a110e6254821308ae100c28584050a460eac32586190c62036429a82e9087222a425d843109ea0dc410d8d92887333041f387da86df07141b740d78952100c28583ab0c320364130853505d2035a1f3c1c508620dba06bc457084e11042698463065e035c18a436f88ae119c232832f084e0c541b8806702a2067a130c8071272071421d84d303a2117c5b642558afe1e8a121c6190c2e05945e684f309f211d44f6411b80f61d4c2bf807b18ba0eac3258255005501ee121802b0c760eb4130836f095207e41d5864b07860eac3258619118a1a543f18697066a307427c84670236071c03d43c3897613ca1b7c4a911c20d9e25d856886c70eac32584f88697071419a8a1284c3098401543498156043a136c3ad17e909862548639179a09562e5863a8343270412a8246816704ac0bc8450805700ac3a4802b0166222c121886905d622142bf8c5d06cd04e61f481388167090c015857f18ba048c059417b99c221c2059c213013b220c430806b880618e42858bcd09b2355a018c95119f2077c0f082768057090c0158031013a25fc25489a50afe2644109806b11b207540598361182d02ce25d8639179a26bc5338bdd135a0f6c21e84c30542108459084f509e6086c1d68645024901ae4d782a711b209841a2806b07d210f426182a11ace2f22035c2a7135e203c10984a911b209841a5834908f6075431c84d9179a100c2848507190e26b411582290abe328422881df03c20eb40bd827700d60d8c60b406b8d7e1af41b780b306ee06841e1806b060d098625d81d509520ea428984030a121afc35e83f3142a0da45338bdd04da098405783e706ee181419a843908c514ce299843881bb075460b409d81ba1f0c1a384a90c722f34201850b0d8615fc31c84d90806142c109898317a60bac5f080d91a420eb404e46c399061b0a06ec57f172900c601887ad1a1203723c7c55f12791b162af897a81bb15fc3d040318486037468480308c2b05440e6437987d2073209cc2a1163902760c3843d0542130c210837916421852018c7b70f3612a4201850b068e2f5407b81f90a8a12a4201850b17aa018417583a7181a18e426c8585179a084c07b81f9096635340ea81f303ca305c026813900620272322c49f06f117ee15083810b970eb455d455f985e0f8c4f643e5843635b21b3c2130731037606e84a9024718e45e684b30c8903762bf84a912ea100c31c850b179a13641b3409d97c2152c5ea812307ca027406e43678afe265c1098d568057090c015857f1586157c2e5886910b621cc43e888b068e0bac1b345cb8056090c2bf855f158631742fd85cb1402208a2e5cc5d0d8a172c500881c8b970d1c1328367160e0bac2848a2310510f1e1a3826506620d9c58382eb0b9635ec1e346c59402207a2fdc02b0afe2b0c62e8c91178e20822afcac310c2215c412888510da157c43a402b848600aa1b3c26506620d9c18084f10b9d157e13284b70abd00ae2bf82130bf600ac2548d09080a18e429584d90d8a259446c89af101e25fc1c282650662075450a8a8108f607940ca84508d8b12a431c8bcd0806142c36186c5070a31e2362cc8312e51b0e46284bb0c8b) (q (ReplayFast.packedGroup 6 0xbc6074882b042630040bc82f10ce22fd243dc2a105c50a36146815310f9143e1d7850f099d19c61d68866833b03a425d81d5042606746378179075a19c2433c3c318821142432c0c310c321cc40281531a36233a42fcc9506712176252887d17ee34d242cc88b129e169447548578bb6281a409c4a5075618e466a861909b211940c886bc9013333435e47fd940a0d940f546a79602305a0cdca570c2d030e061802b0f66030c0cd88131106054c68d88de8337215c35384a50186084c0cd8809100e1ff41758a929013170412f84a5042618e41d48bcd0bb6136426f8a0502a621d46ab88608337129431c8bcd0bb613640cd84a507520e9c26f8c0d101221645d1873502a621d242cc86119e622fa404c80910d9215e0fa80c30e6e030c3c085e902a61d2a2f4c4a50bd22a4a03bc077022920264008cf31191030e0fa80c28f3302ac60b452381b2043a1a5c43f0aa1030e01586a70186148c3cc834b101235943de4809875e218c25483ab0c9628dc46047ff90a605e43e6c9e708a10d2e404897910ee12a41a5479984262524495893b1ad212a4424473585d633ba291c4a501861a9c10987ff0e6a0ebc3e68857094a101431c85230a56176c3cc8153178605e46ad8853875e0494600821b01b231bc405c47707351e661d783ab0c9628dc41447358d4e030c3ff8735094a0e6419a87988fff1ffc10987cd0f0d1ffe2528927127e21143f581530752137c5028ba304be170449840c3818600ac10986a70afe1ffc40583af10a6221c25483ab0c9628dc4724853875e067c43784a90756192c51b88ca901721dc25483ab0c96330446947ff927621241d784a90756192c1e188aa833f0ebc25383ab0ffe192c4f340c3894a030c40583af033e214c42bc3ab0c9628dc3f048539016204610987cd894a0eac31c864b0bb61364406419f90160ebc06184a5042607141d584050c72192c291852b0bb6136451b880d0afe1ea426780d91052054c5e1819f02f2019c3e6480d875e0f7c27c8d6109e5202e353873501861a9c405887b02a6346c46b480b894a2a4c2f481530e91030e353877f0e620ebc10980c30f0e12941ef87ff875e0eac31c864b0bb6136427c84cf08a2090e10d8d068187030c426893502a616e42e0892104be10d41fe40c3894a130425582130efa16e41a685c10fca02ec06182791ade2ce412187ff107e247c2148d048fff10d465145e985d2071425284050a46067c03383a909be281412f85e907311f361098c010226074c537478f82a60672362cc1b19e11b0e63586bd87be1142353c0e909820d54123869786460dfa2c0c58114851a560a98645955e290a30fc1c5178a027411d4605886a1e322f4c32f0625172e4798ca48b4309a421a83470bf9157e1d483df145114ce4f281e6886314d44e2844e87cf054c53643e58afe200a180c2eb06010f1e45b87f91a7621621b7c2691a150db6175826b160e30542e780d90a0617a4600428d894e2fe45d1411b844230ba015c02b042603a431d836d03ea046a0d0cbd10999027628985a080d707143be4031894630aa015c031013a220c035828d013a00ac03584410062219c19a8a75006215fc43884a70fa20e64426409d8062027443a806b051a0274015857f00d600c4220886b10be129c19a8a750f960e64422409d80d60a340d0857f0062084c43684a70139068603581a1051b0a0431884570056084c22085cb19f10686018857f186a129c1a383af0c722f845e683c3103d01ae035802a80f70364267406b806215fc03584270876068427e8d51186a01ec430888310ea215c17583331a02185c231407b851a35ec433885900f621ea146c749075e0a341b788650972276a146cd6510a10686035843b084e00c42bf828d108e21b43e684a703410a360e8845f051a210c3e48853066e0714544846a851b074422f828d10aa21141e387ca851b0ebc14643c7870a07145b9428d88be0a341c28bbf063e0cdc5dd428d894e1f1c41f81a1942e0662035c0310afe07d403586310342211c43687cd10ea129c14686390756101406c85db0c32148c29a82e907cd06860fa806b0c62084c218827b006215fc0d087c910e2214c4358843066e07141d78d6f0486119a0d0c1f500d600c425381a10f962154422833707310686253828d075e036464b406b80d600c40d088608763176c1cd41a18afe01ac018885d00d600c442f84a700d607d40188841075e18e45e68a37103d01ae0fa80310afe084c0d0888310da21d4253806a834306843e5886b10aa2114253833107330eac30c8d40834330cc1b781a110b10dbe1c283c683430bac253839880f709941988385183e2c1a018c07b03ea00c20c3cd770fad035e286861e816701040894031823615fc10981a1016603a414682610926061c01840b3834202cc08d857f01ae0f9420683e9097e157c254863909b20eac3258619098a0fcc1b786050c6a1a5415386450fd6229c49386a709760f0c19a84f50762118c2338229038e14ca34ac63909b20eac32586190c8a1fac48d892712e20e1419b8a81142a119c23d819308a1191666087d90c8a22f2302c7ff118e24c21b7c4a90806142c1d5864b042618141b743e581ae0684059811b0d2a12a431c84d90756192c30c82130d7a1a5c24e81df03c20f942a884e70d7f09dc10543e58d7e) (ReplayFast.packedGroup 6 0x342c201825f04d2142428583690156043c08a80d9073614d41d682e90762139c18883410ff60f1c26685a0876313bc18783d686d7250440788d91a661692146c84f11161f4c3cc887c830f00ac10984dd1986117401584fb09260f9c1768427030e0a340fa819d07f61602146c4fb0fa220a430f81f51099061e01584fb09260bb421383e70426137466181d3089a06741ec83d501b20cbc18783ad022a02ac14681870d2a0daa0c3c3b1030d0a363ed8749068e173c14647db9aee20823e5ccf50fa919163fa8c4d0bea330231dc42709f6181432281530e65181642188210c3e1f221fdc3fb127e235c11089a68b0324d44018871119a071468a43fb868e0f1a1d8c15303ca18142c0436d903a187c41f428d87f61f1a061c4a50056030c1d883e70c760a344c489af04d6243c583428d81860ec431d802b07ce084c146836d0f3d0a36407828d12fd18ee06183b1005626844bb83e7132212941098d5487cf0ed431d43b18056084c26e845d1985030e01583b101860f9c3ed89a1135e1f2c1a0836f86de25ca3edc0c307ce00ac3ed87cb06821e3e3c7834707f61e523edc4a50056201443987cb0682257c21a8d048f97048c015478f82460cbc1a08965189a10d4136c5f71949048e27f83d881871294015826d0f56030c4d78347074e18e468585cd0bb609a41b4897301560d04091834701b20e6c1d683d281871cec13687ab0056030c3c78799868e13323c7c26d10b9030e2528941109e16841a380c30682341450a82a1084e097c17145a1928216844914671897617ae11085ea8b9310d440943b183ea17221b5c36b068e0ec21b5c7cb0fea34a41b545cf868e173a315c4a51a191726338802b098217243c783410c560d141e3c4a5142a09a41e3478f805617f627d83d88b9319c4136802b09f61304176842709ba084c661819d07aa0f641d6830f04c2045406c80ab0c560d143c783b18bfa0da413485c907621fd23c7c0ab084e173e2fe836904d2173c2e484df0bb6290c1cd815310a919c633887a88c3f07141108aad0c3e1dd61d68bec8ce300ac27d84c105da109c39984a51a0a1d1a315c31d06fd17ae0e28aaa899b17a450a83f5102507a625f81e8889b00ac27d821309ba330c088830f07b10fee13484350bf907a627d843f05d9067627d8a5c82f7145466041238426043a061c94f129a10a4409402b833a05ec01581231366030c4da81e9093e074c249887f11b6305c05583fb0566264a1fdc4a307120d844b38a6702fe26c20f4c17b0056048c06189b503d221fc46d8349869a347a0f4c19d02f600ac09189b3018626d4251821313260e244b3887f07560ea432585031ac626c426182a111b6128c1d5862b0b0e0e9c0ea8c21182e109c1b0854b07b610840b38b2119ee363a0cec17b0056048c06180311369048e0bd80c30056048c4de819d070e15fc4cd419d805605ec09180c3006226f2091c57f005619c40e9819d094605ec1a4812303d20fec1d7834708990d26015867103a606740bd821301d213341c3886f0692305a266c19d0c760eb425984cd01d2084c3148bcd09ee086c608444d8966128c26685eb0c5618a40b28623179a11343e646718afe0f9c0ce84a302f600ac3388123870e048c4c6467183d20ebc259821307f60d1c3ba43fb90de336446541e991a6336443b419d805605ec06188890952067424f88e703d226a41d78366833b05ec061802b111212a410983e713520ebc1d583a90c72192c28185db0ffd05ee3c7817b1106030c4dc802b156905ee0bd849f0c4a1e641fd819d0f1e1ff433888010fb6201c25b834716351ff63cc83fb0f1e19c40bd849f01d2091c174870d075a06741ef878f0fb612dc54546718ce234bc46447998e961e3e0bd849f0c4a20440ce83fb070e21c44668d2f10050fee2af819c87e30e1c3a343ef8f320aca1f2c4a507f505ee2bf817a833f130c25083ef07e105ee0bd87b707ca067c0bd87a30e6e19c62528153074e303429d87fc87cb067c67f819c833f1d2c0bdc213033e19c40bd878f070e20441d783e5096612940a98c6f074e100c10d8c0d0a1608240f280d908ff11fc1cd4775899a18ac31485dd179a1dd41cd417b833e1294408857f02f520464088670901b12cc61346718afe0f9c0cf86710f1f157c0cf4671870e1e822afc4a5185509b610980e904c1067e2bf819d833a030c01589b5133a26f410983e7033e26a20cec0c3033a205444281531a3623820cec0c310ca1294109819d0fa6205c1ef855f093e1f8c0f4880f068e152c136455f8186084c1f3880f068e0ebc2af80d9099e177c3f1854b83aa12ec2a5455f84121f8c10d81d50976286461143e7877618ea0cec865033a074c24f84a507ce030c2528213111620ac1ef84bb03d221f41a3854b04db177c306864d101907a61dd870c833b219406184a5042606740f489af075e0eac31c864b0bb6133c06c820911d6086c61141e987be030c252821304da054c2028639075214ac2ed84df05e205e442988d903aa12ec54281e885e312942af426d8186084c415887d075e09b406c84cf0a1619441e1426d875e0f7c600817910cd0676252821301d2082410d826d111623ac0a9819c84db084c0748c0102f2082410d84a507be0bc41d5878f1872192c23c82e904da13da178c21301d230041788c070221))) (q (ReplayFast.packedGroup 6 0x2dc4f1491788b600aa48ac4af09dd23fe2538c9687cb116c1f247d992de25b22b9c11905621f6400585728fb30ac408c87d905310aa615485b091bb319402e48ab85aa00ea454c1a708b9226644c8ae5056a2e9a44cc2a9055e2bc2438c8711156089447b48718442087c44c43b190e2088410f889a87370e541cd821f11ba08841d8439b87360e1c454822511e923ce49b871f0162213a3d9ca350f65239e01e80c491cb011406248df870e1eca2b9c5730fb2003c14c48dd843e088444b45818442160246dc7411a221e0a01dc03b00b9058e14a801f02c5236600b801f0529235e0588ce5182d23561a68cd291a70cd41e648d18162305a466c28313a1232e04b808290c3218451b48c985061702463c4a51525230e22d8be2883b05c420e453383ae14ca45fcbcd198122f60948d4481f703ec096468788ae1a1a45cc457041522de18c831504be0ba44e448b580fa06c20f3c1db015a079a3f9c21f0fe61682458c9df11622b02459c0b10d9d22c615a8ab0915f09ac3a248ad88fa079202ac08d00a9229e2d685d48393025c0e4472192b602c439045a78b5a169a452c30d13e1222e1ee8a2a8fa702443e94489969a1e520bfc483091205fa101c1d702fa080a444c4bb044a191a443c4f50bea290a402c80514fd1fa60e087e88a4f03b4123420d85d60bd45d241d9830a08320dac45906e1023e0ec81e68093012404781b50a4d0f86276811084c7007c00b82131b0100d601a807e82af1f94022818280e708940ee81fc8023065c00880070ac21494203807302ae0f841318a2a9107115c103487f885212e4604487191f2089445642718052093417e827110cb021402a480b9016140c2278d4b08de1452405c64f075211b427a44f3875e2f342ed880b09e521865548a7690bb129c1d548598f761efc21487c090a71efc69687528f7710cc21687ba909b0c6c1ec416d836e05b2414c4a31abd205e0ee81fe810704d40c8808283c7007c00e81e2902b00e40b0815d1027116410545b785c2304c1a1831b062d168e04a85a2828b05140b841f3856216da025c04b009a07ca0b1c04702c50c2e24d830b0535204650c84f6901f127c249837c900f10b4522480585f2118a1acc35906fd200e50585f513b120062518c568fd30f7c26f85030fd20fe23ffcca9089d0bb627d82ec8ffb12ec5128c228707093401983828ff7093c14c45bd858a0bf42de45ab878204742d547f38fe616722e5c3370b95163e2c781fe8fe7163464447ed8162292a3f5c1dd043a07ba3f4c6bd02a205e40d543a180f20e82044c45b18c101ce04480728fc713ec1ea46c588b21b123f0c4a919951f6e27f89ca8fb3012c55f47d3858200a402a47d1894e271a3e5c0b119150a4602282908f93303c64545338a6616823e2ccb712ba0e2c4cb42ad85762b941568af68f330ca41be478f87d609f410543e7842e04521dbc3e7076d1cd617a800c8d8b0fb40ac83708d2b00840728d708c8b05f45ed463b83ae0a32315c4c31919187e27481148c1f2d9c5328b40851b087c0ff40e781ce0a32302c5e909dd17fe023820a811700bc04545e9993a04422e7c253004115de2bb8903071224222bbc3870aed0f9e6c2838b07cd17262548c5c8b4b12ec44a45a1843e08f2156c2ad15d50f9e45888b5070e22e21cac39507cd160610f888e889b113465c87568aef0e2c47f455f926e087c48544cd8fee0e1c3f9445d808215da226c221044a1daa0d0c4b303410fee27984f90972245410f894c87cf23ec11288ae86a7087c27b8c99040102ee1a9802101760aca1f2c07906290f5e254860e876f364446743b1870e224a12bc257124624dc1c2894684af24641c483871239078e0f18256873723c411288a4872b088410f889e86df25041d7894686db14f4326436b83ae075444b43698d8a3302146c35d0535067610f873e830f206c112882c830300ac0c084ff067a0f620c0c181094a316a0c0c4a50302061c3f7817b0fc5061e0c383df005606741b7828d06d207541a683e486d3172445c419d830e0f7c252802b07ce21840ce815306d60d1c1d3854b0bd222ba0cec84f02f620aa0c0c57f06d200ac27d84a503021fb43f084bb04420f1c6374181805613ec1f384c105da0674213836d072a0e6c1a38181076e074c1d843b787be12941db87ca87630f7c25287c50f8e313425d8c488737177c285853b0ca22a3c3f48cc10fa90e563f586450fb10db63e487d703aa18ea1b4c57f005613ec06184c105da067421383b106da0da41ca815314110db601584fb09820bb4213819d06da054c52185ff0a5607ac1b2862a830300ac27d818101b20e6c1e3c3ad07a90db6252836d076f09a468643b1884e00ac27d85810c0a18ec0ea85c911610e56490861f116d0dbe13f834107b2139c188832507a5030e2bf80c286d321343e8861f1051061e475894f0442061a146c7d30b92216a0c3c859102d060610982608187157c06181870916074c252802b04261374146845d09de13fc1b78369072a0dac1a38d0b04d6262446283df03010e56434888b0fa61cd443e436f8056127c1db870c851b074c01583e7051a13fc1b48a5d072a0dbc4d7439580560f9c27f8a5d0f1d0da625289a1119e26441ef8181094a0eac549864b072a0f0a146c02b07ce122c252821309ba2184146836b068e) (q (ReplayFast.packedGroup 6 0x1afa185c30b0ab10ec644687ed10590dee06d847e86d702c4485433189d2272a185cc5903590a361a68be883fb2a9451d40df86f60854108821901be0d540c7828d0962130c185833106d607f41fb83b107de0fee68f86fe8763128c5358c3f10020ec42c0842b119221c21fbc4a300620e2c0c1825f07ee067461f43f78df61bc42e988c90df107f61b5818f042a084410c80df051a0c2c19884a309620d541fb882d103629ac1128c6f107e060c1d681fc87ef0d541fb839b9a3e22321b5c18f042a084410c80df06160cc41b5818f042a084410c80df051a0c2c19884c309bd0dae1aa83f71a3e225a198c393072a0cc44428913128e23841b585d7075a18dc3f280d90156163a198c395045e0cc41cd83fb17de075c35343fb987e157a1cdc6fd187e213a198c4a90dfa213c0948a3e86170a3425880df042a084410c818f07f61724198830b0ac20e6c28245618e3e157e38a88950e1114162828387006114163fe871886170eac31c859d18e6157c1cd8c6f075a18dc06c830b191200c41c388f08663172428283310abf30fc1cdc395073600c2198c6fd06620e1c3794505909e00c41c3884287f7084406f828d09860fec44284df910220dc403882487f708441b5821907931e8c46886dc851b0d54146829b075a037c10a821104320e4c0c784df07920fec282855f0ac220ac1f7889e8ac30eb42b0455f8e2a1bf42eb87088a0b0eb41c988851226175c47043fb97de213c1fbc4a9074e3034663890687930d5414d80df042a08640c785c9074e30341e483f717dd0f2610a821101be0eb42e483c90abe0d8a1e4c215042208641aa80df075a063c1e485050b920eac32583850aca241452383fa8acb17242b245058b920e9c6068999110a244c3e5872a879317241e485050acb087c1b145058b920e9c27bcc0d07ed137e25984a306aa0a3414d83ad0ad10a361e6828d075a20a2239c067038206a2146c21104320f3407683ad01b2037c10a818f120e0a321e4c91317de1c5441e812907910a362e483ab074e18e4201864b181a31cc282828d12262fbc38a883d1a8e242a146c3f7043e326c14643f791e6322c42743cd86aa0df2198c0310df90c2e185889f072a3222185c9fd17de347438a40ff843a205a06fc0df01f313041aa83b506f9037e10882190bc6085406f873f042a084410c85e301be1b4407c84a90432084434b84050a5e08544788909025229dc44940f989d2037c25480f911de23d41d485130aa2109c6ba40f98d2e037c36880b11a7212a4202840311a214ac28481d506d607ac46b85651896054412f826b01b20c2c66840df89d21a5c06f80f90de61bbc42e864b19821baa07cc0f901fe129c42e859d0b4204a4444882481ff21b410f81290b4215c42ce859b08da11cc2c68bcd09ee24b414640f99082211c42184a70752137c07c883f13a60d2c2a888491096109c1fb40f990ba17b4253826506620e143e883cd01fe2a0206fc69703ae12a41c980df11a218e42028c1718e614bc07c877c81bf075c2548639080a305c2c28c730a5e1b4c2d0863b01be169436740f98b4203e431d481f825216821e4c4a907911f2625384a910851c0e25384a90e8d0c2e276830b03951906094815582aa1902329c7c900dd175e10e81dd0ca628da2b2c8a31176207c381856511210dee2eb83b506f515960588564925b0eb466f488389820dfa1bdc35506f51a5e1aa84c10fca1a5c293480d843e20322b2c1290a6507f610a84e907020b4c16a888301a906ee40b81fd035a15940dd40c18172030401040fb822e03ea48fc4b9125915ce04a857291ab12bc46a404980c601220c0c3f30301030e1f980c290cb13fc1ea4025804a21920abc34d02ad123624684951902117a1fdcabb07f51a5610986948c6712a4319489984b2343a2f4c4e50bd1152e254854a848b128c254887c8287010c0a140fb810e03ea120c241048a13ba080c10111320ae415882ab15c50406080891f058a0af4574491f973e0b2c570410182022e82430c2e105be2ae231ec02b08b62a622b0c12910c10a16060828502dd106e1f4832d0835145628a8ca0880f02ac2914317863618f2179c45b0c5d076e1a68bac82ab324c2d04101923e2ec2056c43f06e501be0588100805b115c179827b062d0046099804d032e00b402f856100221494203837700de05540ed80ad182d24c6261837e925b0f8c209426d84da2a32495c19b08c524a61a783b506f6175a1fbc3dd07ed190e253864285270d343f28183008a0a4c128837e8ffb12a41d58c6d19fe16741e0823c87f312a41d4840509be14ac45683f887df075c1f746538ffa192c329857d0b1a14bc4948c8a912b12ec11081d509520eac2028c6f182e161c2ce852d075e2254494c5a101be0a32441c55103ed1e4608c812c8f170a04441447f984a192c0ffc58d0bba11fc0ff42678f16099c3ce419380ce064c30742958036007c4db86870529099e133878b04ca1e423c5c78b04cd17d62fa8a8c914f0f0414c88a70719249e088803d021d044e021803f0225172e21a85ca8e371c6c6144925814a03ba03ec03d00f91f664dd87d887ef09ac1fb49218432043a48fc89905822baa48ec2eb13d20e7213fc27f0379246e22c81ca8d3f124434f410d8432039460081a5021905f612f82e9074101ce0be80729233) (ReplayFast.packedGroup 6 0x152460685db099e1f2c488414982aa05a43f280ab042202bc03381e3029206820b4c0af00ce037c3d881a10b42078a0aac1e30252019c06f80af034208444c88561121502be0f181a1042210ac0ff81a9015e05543b781a103c607fc0d485a1015d055609483f709522fdc0588a4b0ea902be0d4821909d2055421581a1015e1b6436781d5068e1b5437089d3097a298c36f40af8352078c0ff82190422055421581a10da2195436c86e10d9e075c10e8385042a12f40fe85870b3a1fac0f880af047608f40b48af8842b345c0d041a981be086436d842b01be1e840ff81e30252037c10881a10ee21f2c2be859d035208f20ffc0df0662086410881e303421eb421587730dba1e8c083c0db020e1f2a0f1c331042a1e040f180df042a1dfa0f1c21500ce078c0ff8937069a05544a681a109520dac4a584290e1e222a1b5c21500ce05540f181ff126e25340d084a91192248c2178a6083ff08540f1842b0ef9078e1a38215043206840aa821109d2078c1c281ff06de0dac369436f91f223b44e9888d11ee075425e8a6286d7036c1fb87cb0782215c2bd41ff86be019c19880df043208540c78bef0e3e036c1b78a0709ee177a0f1c215042208640d081e30bc607f20f1c70b0b1e0ec45198a3a8343055419880df0432084410a84e9034210ac0f18843108a212c423882d03fe0d1c40d81dd097a298c42489d3107e0cdc1c2836b1992281a1b5c3af1089078e108833101be0dac39e874b0e921cfc09480db03c50e2e25283aa86d7086436641ff908a1bbc06d882c83430cc406f821900ce084410a81a1107a1bf443e80db109e221409481ff0bda0f2c19b833510b621a42dc88ff10e507fe41e86fd10fa036c4278885025214e42ee84df140e02ac3f2887283430cc403380df10fa0ebc442415580ce0cc406f81a106d6221443e83af00ce0684108836b107a055406f887d01b608544278331110a04a41c581ff13e50e2e41e821f109d0dae10a80670342063c1b58bef02aa037c4a080db0662251c25484f30c710526288889e81ff292c0a480fe86d70dac198806701be06840aa82110eee322c2bd857d18e6167431d80db103e26921b5c33100ce086406f81a102aa084405580b1044a04a4580836b0a661fca112c7e5133106860aa8331044a0e2c51080ab01621f943d1821502aa0684112838b0b42075c60b80ab01621f943be438b842208543b5833104221dcc274822502aa06841a58211025212a43b68337075e3072112c211044a1cfa1bdc43b0aa1089610a833102aa06843a080db0e9604a439e81e3843a162c07f41a181be08543bf81550662037c10881a10f5a12a43b88c3f035308743af41a189d220d443a8551104610ec10e8877094a30fa0aac21906621b7410c86cd02aa086403386e482ab13a410882190696154421d86d103ae1b5436f85cb182e2c0436c406782aa019c0eb81a1182d041e2bd8c730c75019e198806704221dca033c21100ce06840aa8c5f070e1dba033c21102aa0854033834d0735019e1a68211043205541fd81550342317c09484a300ce07046a24067871604a42518c3f069a060c12f87e5042205540d082151a72041c03381a90986160446488711a3e174c44d41a98172084427584e503c6050c0608a0d035105560d084a30662037c108821509d613942648155106e20b441a8129044a20cc1a687e50172060c12f837b071620bc4648275107203042e983ab080a20ec2ce851f098608fc0838143141a11ca1bdc12906f6189c40c437b84422062112c129070e17bc486415586621d2c26480df0432085426281a1044a2114094815506f60eb4282437b869a208c10e8627047a0e2c2cf837d10aa18b4261869f10f212d443b41558992037c10a8225108a04a4198859b02a9089610a81a1099216341d7812906f6089440d437b86f613222c6c4a30e35132619882190dee13241c583870de21bcc2e088c90df2097c1a685d3148e1bea264c21901be1bd419886f704221bb410a84c88b0b30c42db44c98b4a1bba0d0cb010662037c10c858d042a13240d085850b3721d41c3886a8b0b1d2c1c388430de6087c2c2837a83430854198858d0992166c0d088468b37163426480df043208542cd88450c821bd22cdc21501be13242c68b010b36086431b86ef01b631fc26746378b4a13222cdc86b0b4a210a2c6c58d043208542cd85e381621b4a2cdc0ab0fca08543be858d8bc602c405587e50c6e132406f80ab0fca178c25180b10b1a166a31bc3310f4517c621e8abc8bc7178c05587e5043217c41c386d88be30cc410c86dc8bc713240d0c21f0341175e1f4891a8b4b0ebc40645a1825215822cdc8bd06ea10141eb81c102a2147c0bc81a900ce17c2264c0ab0fca08442d0859b0946132463a8838899308442d082190dda0cc441b859b042a163c25183a713ee18b419a8337099220c44178a691075168610882190b4202c436845a184221dba2cdc21104320cc405587e50ede0e1c38880b1106d163e055870b105a02c43f288f08b1b036c3d0458590da0ebc43545658976191a1b5c83d06d61c522b0c0db0fe506ee3f581bb03e1157e3a980b10f5514ce06d8991016221f2282c21f0a6608f42ce859b0a722f3461284df90fa30a437e447f88662da2215c34d09821e6444143f781b602c432943ef8d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x128c3b0875b0d9e041c3ae83350ace15dc1d6834519b5060e219841e828f0a0c0c1876480db06841e388d6802b06ec018806d0502109c45c83ed0f16115c0a38015037600c4036834108ed01b60dd806d031723240184183894610140ea852b03060792036c1bb0062109c03681390b1901b6216814703760cbc01884a3084e04e403684030752101466c80dd0a0e144c2958cf103161c9c39486e906ca119c0cb830683171fb43d3406d884e00c40dd8139062e10b40a3832f0e0e01b44744139864204e2036c4b309460ea428984030a12141c31c84d9179a0ef42168427157613d42338635024e06e40c887d70d1e22ec0e3806d06060bac0c541918342234446b815108fa097c228837903221f7a18bc321037600c421381390b0106ee01884950b7206ea13fc27f01b906ee24a814708660cbc251863908062f3428381bb0ea2209c431857b07860c0c1d682eb062e21da0ddc495028e10cc19784a3069a170468f825f0375095e21984a30c722f34216803104ae17ec471433f8dc201cc3b24147828e0cfc0184495886613144f086df0f4a01cc3b141478062109c0a38459086e162c2c0414780621314190814710b109fe055827e891710cc46f87a4883f1e943d986de828f0a842618427163a340c20f849b092a051a23bca690b0110de3628171051d0e6e245839a87f70d1c51e4015802a05721b5c355148d0d2626182a107f50a3e2618a7084af075460b86df01621e9211ec34d148d05be31c864b09b2358a018c03102dd01ce0ea88d08063109c03985cb00621b1422c878f071101ce0398437006213142b084a3069a0dac11e84c70faa27fc4504073806215fc03984ff006213342e084a3086e18e45e68031084e13142b0847704be095c2c787751575095e1a4803080e7128c202852b099a095c21b8427006213142b0847700e613dc3f887f91aca1fda12bc15119e235ca039c437084e00c4262856108ee128c31c8c7307d20de455e825f051e09f427184e504ae01ca272c72312aa15ac541407380e6240c47e8d6509d5133621b8758898f128c31c8d1f179a330441f449988b624521b5c3e909860d340ab85c104fa0daa23bc3e90b410e6625784e4871303043f242579ade23520ddc7dd0e0a2a0c46040318b960fa401884271ae610dc0da8151094633b43ac4031806210dc3c64031871210dc01884c703761f1c41f85eb103906ee01885cb071210dc23b840d0946109c1d583a7080a161c3258c0d0a5a06ec12b81d519e2305c0a880ab06f22af408ac4ed01fe117408a425789461f544508abb07320eb419783d2837713141db8257005606ec24c4477894613343e3883f08ee2072266c4270946100c2f1850902a20de412f88d70e2e1b9c3808477844227fa1f3c3e70c650f1e0a883c687cf054423b43c784be0de21c4c0310712172c21383c70eb2166c6b98ce906f22af4273825f042e0e242518405074e14ac29685cd187a02ac08780d907ce17b426643e787b211741f345ed898a1f14015820309310f1e01885cb084e35cc1c484a3078e05442f1c1a1080a26fc38043c787120e1c2518379157a097c2738405074e0eac29585cd0c9630f439083c7157511de1bc825f08ed177e1aa819e8ba70bac67545cb898a08ea2dbc9ff0e59169613d88b88b430a2445c418382a2060a2cfc4ff1815167621687a68b37303425183a68b1b10b43a74183839a126c0c14527885a149c3da43ef88b20fba2c0c42d0b1a1ed20b7c4370f25005600a828f02de16022c7c7c710a22a0c378416f884e1e3c256820b09361254247816e8b170a0c2c5458d8e9e1b8451a87a68b17109c4e84581884e081c1b8828f0c7d15ee3e786f88aef02c43214527870e1e9a0d7cb3b064a0d3c29340418082045201fc1ab007e06ba0b7c14302dd0d5e1ab819e8ad725a419a89548ac308ec400454d866a2a0a0edc3ad03b514ce10c851180f20442282c4a5145513ae480888f09d620ba27bc7c70fea13ae1a78d1e89cb0d340cf44df89be139417d82f9161d13965bb82ff1621137e5898b8505fa2de20d8c219036113260e781aa897b0bac4634477942a11dc69544b588b6275a24cc577120906c622d80790361087628987e908c906ee0ee821d096e06ea244c2eb13910276576809d0331035e06b8d7483c72fcc386818503c511fe13c818288e7092c13743fb884610821fbc21900f2116c0d943cb8432116466140cf818a033a1d8c11d025902ce02280b2873712742498499093e051c210436f866e0cd447e436b895a13746b38c8e86bb0fb409e837086b700dc02e433189d2043a11ec5810ef108ee23f8488844b0644581421580ce06ca0b0c03902c201720ffc05f00ca2bf20fec211024905860b9816102e600e40fe41e386ba0d6c010416183c604f401c816107d220520fec13d18a1078e16f81e283e31cec0e2878883c70b540d4c13d02e62f2c523403f807e05820d0c4a9149105a6220855a82ab1304222414997fa06b2083c7610ed20e1c3ae40ff89ce0f6206fcab7149e1fea057c56b141501be03c845b199d019e057821900ce1b94198806701be02bc0f181a1042201bc489810701fe02ac11240ff934a036c07f88e0820f041c4d2406f80ce037c05787b100de036c03380af04221dda037c1a10292078c094806701be02bc108806f0a9a) (q (ReplayFast.packedGroup 6 0x11402e40bf869a189412780bf04de2d4c2dc82a716b22d5c1af807d160a0adc5a882df15a216d418b841716aa0e341df832516b50b4e59481ad163d0ade154802f05fe0f22137c5b9054e2d5c1af82db05a62b445a88d5d00521f4c191807d0a322d5426f840904dd02fe1538b59049e0d7c05f85b900fa2c1415b82e3082e14740128ad105aa1702171c293071d0ade2ad834d16ba0b8c1418a4710b10206189808118d1093e18d82b7054e0c745a98b5906be2d541a0824f114e2cca15bc343056e0d5e18e8b5284df093413742b78b820c245aa8b3316b20d7c1ab82b716ba176406a4357849e229c1a0c31f16b50cf60d68b28862f0ae4177c24f15660092147c2a916a508fe17f885f011507ee04f8b1e83772d541c9838305dd06e61928b54800f001c02a419f86562d7a0bec4a50c71052e1ef8079116e0cbc0be40a786c21b1422089b68063087c221402d895a086403c83f10062052c0cf84e113c6086428880a500f212b40dc815904f600b41d08a95040a029a0dcc3f70062073a0cfc4e113c6086428880a5095a1244249848f011206e40dd891b09a20a040cf84488373278c10c8511014a01e40ac802d01ea278c10c8511014a05640dc84d103f600c419e850083f700c40a5c1cf14f500c60188413080201ba018c413095a01e410c84590362278c28880a507b618fc0e5828104f617a401084b5030a052c224803101e907b6094852f0a3e08fc1ab8cb083bb0bac40540f3895218e42028c7301e504862538ce681e714ac1c340f189760ebc60440cb89ea193c28986c3110e0c5c49540c98952289c23e8c16818f0a3c3b140a39942261a00cc1d703ba1cf2001c0a30032017426e801d003e031c064845f091a08d420a800d0242173c00140c98032017450f400381e60aac00140c7803e05c2051c01900ba007c1a080a300d2287a051c4dd003a007c0658235031a028c0788c2d018e07ec44781ed01910d060b8848d143d0a8e1518340826f12fc09b433d830a18c419e81f283df12ec0f7836d18450c6621d89d482db107c3c1415982b60564010413389ce0c62008c133002205b215dc43b03690ab615d831d0559110e254880b075618e43258c7309f20e5c31d443d845e0032050c4ad014110de2548ac684db1294136442d8dc61b4436d86cb0dae28e4367441f838a1ce2209c1b91232104a20dc9b706c1104e362802102b606ea1b0c45907da05640e54307937a0d8453f419789e2144c183819708d1101e1f18a2687e3115c302426d894e12a4437417d84da05f43ff43e7942a11ec282435d894a0d720cdc5f509e906660cd819887b7085c03b43c98b4e11ca1e3c18504c502f607280b7021d01de05e8076874b007c63d43879916101c64443838a6216221a8c35108fd064617b8190808302f402040ed81da241a1bcc43d06f10dae22c81b28327130c0c94361930a26a417589bc86bb09ac44540d781ae234a1abc1c119b90d3e2528582868b0f74209433f894a222a18bc8cb08c90b36149845f072a110c3ec8b9c85932f0419f42c38652203a15fc4b912550a8e151839a85770b3415f82cf05860b2457142ad855a0aec5628316868318ac1ab8020859b0afc16682c5057a2bd2166cae705962eaa163c33706661e6a15fc2cd058e0afc1608af6858f2bc41638bb8867f255c19a896a859b2ebc5d382cd15c9058e2008162862f0aec1d2429597062d7c2078b8c85270054400428f896e005426588bf0c5109fe05f82110182077c0c289251801095e13b891a847b09ac244420d830a36020ffc43d086d07ce55c85cf07c9060e0428182838f02540f941bb8d0e06e61f585a4835f01840ff41a1894a0e9a0c9c4dd191d06461c9820c831713041494183805e16f2086c1e10219051e0e08192822b005c14a410780ca0e0a07ec4c1113103b607681ae8063136c2ef4015885a04543b280150062109c07e8146802b10b408a8765002a109c0a38115098a1d7439e810707cd051e08a84330ec5045608a80158afe005208ac115028e122c08a843309460eac3258abb19820eb44328782828f04542628cd913c104560c58031028e29a42138115095a128c31c84d90306280c14782a1086e0e6c0158171002e006c1ae813d09c60de40cf825f06aa06841c387a90f2e06443d041a18f361cdc3db87730c8a1eb20a3c427006210b408a858d028e068208ac031022a109c07e4115802a00c408a88c90b3904562c681d5096e109c2518cd9080a037429580ab06c233c45ee815107b606d41b881150399068625b85271a5504e627384e9035503f609c84c30542106c1e9406d80d61cca00ac06d0b1a01b4366803100da13144f08a690ea2005425184270e8a10dc43d836b0e5a097c2e9874880db060c018806d08660054251842703421d8c3de86df01ba347c13f8639080602ac1a2834f0f3a176c28381bd0f5e097c17580fd17a9068607f88cc80db01b42ce842d067d01b612b803103060054251806d080a14ac678815101fe17c2036c2570946109c367875d121e01b20c1c183034216320c1c183085a00c421381a1028e1eec0d0c031047a060a0c8c2eb0aa5060e0c1819103060fc43a5419194061cf20c1c581032200c45348182832316040c180150062109c0c881d519b221ec21b825f0792128c1c386d90e6615343cb4191898a) (ReplayFast.packedGroup 6 0x563168015099502561d783628123084c05e408d87d20aea023c04702c5016e26e83e9095a1164362805b0546064a043c08d010e1de2046c7590e86022e254817a8007136c0018734810f07d43ca801510021e52042c4a9074e0484606825f0c2a07aa040c3e3148101f64638a3105f21412014c441005101c6058812080b717fc1b8405987d6072a02ac73d0e5e054c3b1405188b6052a027c4a709522082024c1c50e81010e02488010085012602184330f0610cc063404383a207c40af885303ee2d0a01ec5150f8100de033836a806b0a543e0402f96ca103c5d9402989820a7c1ac829f0aa2139c01481a9040e0dc4143863e80530a7c260855b0aa213a427384fd005203341c0842306fe0dc410583ef093e0d5401c8281006a0c9430f80a9194e300c117842d045e11345084029853e00961c0831f05cd003e2428536800f034458f800f16a200940528b29006e001c56880290b520162003c025007a001c5a9800f005e010c582807d0646020201ec00706ad00de0038b53001e2d445ac82bd00790096007802f00a22b4401b813a800f2d640078b510556001c1de85b1009e16ca007c00f16ae01245a98b5918622b4415c800f16ae30c4568802f114a2c1402280250a2e147462a841700aa0d7c06280a505a501565ac89f5000d013e20b82930721003e0248b5316b20ac41978007077a2c7c0918b330ae6046404a800f0aaa04bc0e1814880932d640178007077a01240278ad105aa23941af8b1f063a2d5c1e9826f071a17541da8c55124a0cf2027c03d009e2c1402a82fb010d01565ac82cb004a148424b8085000e0ef419c404f96b200bc4528b5700aa2b4404882cb00b6013a02ac04505aa0172024c02f000e0ef404c80a5163e2ca408f8043160a01f44528b57009231dc2a08497009e00ec568404f805e22945ab807d16b2001c1de809105960152024c2a705aa2b4404880ee80872c7c0528b29023e026400383bd18ee31642ac80fb166500f618e8b56805f2d64003802f160a010c5a8803d16ae2ccc0848b29022e0ef407b8095025a15642ae849718c60af4147832306720be45aa403d863a00bc582810b000e296452d8b53007a0c3c1e78380807b010c5a8824b16b2013c0178b0516660424594811700c200f407b800700fe01240d381a3167e2d2c0198135153a16bc0fd837680930ef45a78093025a15646318a9c808700bc5828b3302122ca408b80f7000e010c18e804918622b42024cb53077a023409685590816146c0248b3f0ba20ae45ac404988ba22a40d28b4f00922d2a021cb5700862d4c5998007077a03dc04a808b16b1010e02188ab15a1010e0178b05166604245948117000e0ef407b8b57012a04b42ac851b0086310a02ac2f70671010e0218b56805f001c07b83bd005e2b44599805516ae010c0428025013e14745ad840b07610156599802f15a22d6407b831d16a60ae4012851d081616ac1a0404385962d62017cb3300aa2d5c003802f16a2010c5ac80f7077a01c45a9808b85622c7c08c8791001e1552038c2d505c501560178b5105ba0b8a017c04316b22c7c01780f700aa16cc2948a9d00e22d4c17e808786462d5202ac0f7000e0ef420587911665010e0438b32800f022c18d8b5503722d440458007054e010c16b82e116a62b4401487fb1956148402a8b3280872d540dc8b51000e0a9c5ae8b59017e00f401b8043160a2b4459f83f504e102fe58f8b5503722d440458007054e02fc16c8b530ff616bc2d9852517f606b459480df01ee04245998b05005e021c56640df800e0a9c04582d916a61fec2d98bfb035a2ca40dc8b5101be0bdc17e85e71609037e00382a701be0e4c49240bf963e2d540dc8b51000e0a9c05f8ad10052060c02c851718aa06b40cf405980b22b420c1c1b916a200a400382a701ee060c582810916662ca42d480548373022c00382a705ba0b445688b53163e0c6c5aa82ef0ff62c142d988a517f6042419e408b96ae2d6415b808b16a22d5c00382a71666025406a82d505be2d4c5ae8b1f0232003c2aa812f08c208dc0a4c1cf169d003e2d68c550532003c63b40ef85ee016c19c409f812a009428c852513f206e202dc05b0b85022e5ac8b57000e0a9c0458b5b16662c7c08e8095077e05241d9839301de2ca404f81ad0b2a150407b8497038e0ce2077c0a501de03dc084823f1609052604a848109ae17142ae8339049e1e42045cb33163e2d5c5ac83c5012a001c153808b038e052459480a5074606ec077414996ae001c0288ad116b20f1415380bf035a05242a08b5309aa0b6c15083910a4e2d72045c11916ae2d6407b85a30aae14940458b0502120c2c594405180a20352127c0f7038d05260a482a8838f0bdc17f807d1609001e05f800716b22b0c05580bf000e2d6406e83b6800f071c2628b59000e2d4418f8b57057a0d6c56887d30a3a105c15b8390838f13140e3835b15a1071e5ad8b59000e2d4401482c516660f044fd8054833f31145944007833e2d4c5ac824f15a2094c17b829116ae2ccc15c81c70b86318c28d800705310a461868309160a0c5c5aa4253833e2d4c15c80bf0522094c5aa83170ff62c142d989f10212102c59980f7165216ac08b8b5b0b460c7c5ab42e38076035205fc0bf01a90ade1e28b32817f02fc1ad426f857a0b2c5a88ad1049f))) (q (ReplayFast.packedGroup 6 0x24030805f001e19cc30e866a801f00f427d8009008a018402f8d2700ad002e0e280091a86018402f8539020500260228659008a033432e84a9000203b432b400180160004004800f00de1e8c01e80610d6e019403a839d17d60eb4260837c80eb002c000874b09522f7a037c6b700c2019402f85350bca147c30e874a800300f427d800900c20194031806f0c22142c03a800117fe0024032806318a61ae2000c009001e00f427d806f0c22142c03a85070c2614b428f8503008a0344066806100c6026c354889d00021a7435782110141026e03786110a1613640308065073e11c431c406f807a13ec004806500c601bc229807580c2019435d8535073a076c35a406f80ca018c2ed806f08a605f4363406f8bca14b401e84fb09560334030806308b218d4356889d0c5e1a82007c00b008a01940318665001e178428184530ccd003e01e84fb0012011433180d100c2019429a809f0cc1002e022800f0cce0114004800b0cc5003e004806100ca003c2f985490a3e176c3248bb50d05003e00480cd0d521ab4005c065150d0026004804500ca018c005800f0cce0304037400f80c20194031800f0be6153c2a4850318e6114c44e86a0801f0334097400b8012003c005406f808a033403080630cb6227432e400f80ca018c22986130a5a003c066810a801f019403184530a06193c309852d00c222746608688801700f407c86c0801300f402280d1042201bc04d80750012036c3604009808a019403184530c261844281851f0a0e193c660868d0caa0006005800900020184032805f00c60c144e683031386314c082833304e6003c05a4075815202e403a865e8153199c35985f3045a180a03ac06500c617cc2a7851f0a0601d204dc06f019a1ab435280cd007a02e407c86aa80df0334032806300de1ab4229850313861a02037c06f097611d4236806500c61f9c349406f80de0eb401e804501a2084422d8cc3008a0194031809b0c16114a04dc6670d8217cc4ee854880df00f426083cc80af0f640de82b3114a0c6c1ea80a9035d011633b80cd00ae0114015804500c2018c037867d0cf622742c8850300ca018c229867e80df01bc032805f00c6026c34c86210ade2f3426c8d4b0d41026e037806100c608042c88503013614b4072805f00c6188435640e580ca018c03ac45508de1012037c06f044232ca037c68b043e1a22022c0fb008a01d403781af00ca017c031829d161101be02280fb064e01bc03a810880df0a7403a806100be2bfa022c0ef0a6608cc1e380e500ea03bc255863d00de2ae40f980450c3d01be07e830900dd03f648b806500be0c541908b1881df01d402f806501fa06bc07d8111075a047c18f80ef066a2c5a088c0fd00ca017c03a8b1906560e0207ec0fb064a03f2084c05f00c62c2a07dc075043203ec074811081f715fc07d802d04da2f3c03080630d420f5c3a840fb8afe01d4030805f025e045c084823115f603ec0a141098afe04bc084811780c2018c3b987a3113a129c2cc410b8d32181c340407580ea01e4030806500c60464032810b0d5e2a1c3594075822e048409a807500f20184096812f027605241188b2a829301840328063066a1a6c44e85910a06114c359413b80f204ec19a8143843e1a6a09dc06100ca2cbc1938b30826b0c6c50d412f80c2018c34c83d70d0104b60f183ad025a1a9405c86ac825b0194031812d0d661a3425d822118e104b630180b90b763214349412180ca018c35586c108a6140c348864f1981045e030806500c6045c07481210d561b043b98453145a2272090c0e900f2042208fc0610d621b0448e86b6822f01840328063022e046636086b708a61844285853504a9045e03c80ef0217042c05c86ba8217018403286490bc213c430140fd81fa0bd2084c0ef01f70184032805f00c617e42dd8c7301721a8444e86ac81df018403280630d4a1acc2298a870c261abc29680e9113a1a6a02bc0ef0432036c517805709ba0634032806314e614fc1928a7881df13ec032806301de311c4268a7281df033433580db04261f8c1d6806100c603bc33e867b0cf212ec1a940ef80be018c33686070b22026c310866e81db017c0318bd70c41037e04d862081b7158c66140d1989e28ba066c1f5007903064e785908173019402f80630bf21c4c229403d8d0a12a4032806317ce1b22006c00d07a60a34006c03d00ce2f642e0800d125234fc05c827d08b2055c3f2857f095e0eb41e7892506520a4c03382331ae20e54060836315362a5c1588a90818324144ab89650e4a25cc06d891c807b0ee401e835112521f94006834d06fa130c119827f059902e626e843c807b1f942e087e1001a34941288381075a0d3449882930079027e0338499001a29340c54035995a06ca006c5c1001a09d41a6828500ce00d4106834d148e15fc07685b90506097c2158859013d00d613a8388804b00846b781d8801b08d414f80250fca02e413a834d050a00340608d6f030a0e642118177029d00961a68a470fca02e40128275050600341a684af02aa050a012c0250ab60a7c0b98381065a0a4c01a40258fca0a7c0668024801b16e426e84db0b8234fc11a800c818f305c0eb8776818b13a408940bf878e00aa05ec4330f810296202834f0a5622b204fc7e105261f0419f863909b20c1a04cc41902e5) (q (ReplayFast.packedGroup 6 0x4b2059c093033d02960a484a90756192c31c84d9041e0294054c47d03a611e40ed40a5982e0522051c3ad023d024e3f280ab085605242548bf71496050a048caef072e2bca041c213025a070c0874053837e101c0964043801e2324012812d0086172404180d901d2055417580528107009400681130106003c0e881bb0426010c09681f704c212740f081df026a055413b89cd039a0de45b585030a26109c40281be8107084c00680250086020c1f0892700fd020e012800d005604b402180d901d20554085891c80a7053409a402589ba003401580a90179003e006802b001e010c012400f89ba02a40074025804a014c0d38041001a071c061805302a610dc05280ab06ca1f940d64053825a0bac46381c68087139c006812e808300340a5403584d60292012c0e9004a07c401a4025801a00aa007c043001b00943ed8233004a1f6c006804103fa05e400781c705e204b2020c04101d200943ed814900a60d1c03cc77d0116064a029c00f038e06840078149008208140e980e901b2071c2528c0d025a0f7c0f28d6b02a206c42a581a88083003c0e38213008204ac10481790292074c09683df08a218346068cc51241010601287db046500d60f18014804b00d40748024806b00d42998035001e071c0968041097a068a020c12d001e071c1ef84a504260ebc6b2857f035a0d1c020817910ce06a2020c3af0256300410d81d3102212ec0884035831a036402081050a020364020807908b6084c26e8053030a098c081803480a708dc06c8041075e014c1e1814280a7003c0e3812d07be0ebc0fc864b0c9e19442fb85dd0a2614343248a0705d20e841f2825f01760cbc502819317e2119c43380930105010609683af022235941e1864b0bba15fc50381ac804b078c0fd400f804a003c096802d0426052422c815505d612a41d38639181a13642278bdb08fa05e40f2815109910096007821309ba009452681f10a01003e00781f30049003e3ed8149025a00b400783ad0afe014c0de804105d6294c11d404183fe06fc1f184b90081014e016812d046a1f6c007857f005a0eb4096805314a606fa029c1ff02aa009c6b287a2804f045c2df86090601003e2bf87db005a052400784b1004e07fc254812d037e0f8c07880418952068c0d481ad03aa0d1c1d786230c96028a013c4c3037e117c0c8400f805a08fc20d802d0fb608fc0de8343024e06fc11b812d08b2084c07b84dd0122003c02085cf01f62af402e842701660bac5a48bb7167a2bbc08e802700a5003e0de834307d204b440984270166039c08b8171001d03ee07d859708020e6a11fc127047707fc0df4191868606f4206844901a22ef2093c7db029212a4096802d02aa03c61758081024e294a073c7a301e2064a007c2eb03222e94193800e8167068c07881a8804b03a4109823b01ce005424d825b08b200940ac80b3039508ee074811e838703640e141fb802a0c940fd423585d605520e1ca1d01d1067e0e1819e814b129405242318eca10a43b1422d81a21d92043c2af010d08a615a8086844f0b040434225858a021a106c337010d082e1658086840f0b3c0434201870a021a07ac39301e9005614d801483f7091c00a41f3877600520f8c3b5002903ae075801481d303a400a41e386aa0052040c3e30972020417583470c1a10c454f8d1882df0eac0b741db93d611420ecc435010d075e0eb81d5030104461498110838f0a4c3df40bd852602f20e1c2930abd031e14980c6837f0a4c3e040a38526028a0dec293059106ee14981f083730a4c1ca41b3852623ca0d7c29311f506b6149897683530a4c46241a7852621a20d2c293125d068e1498982833f0a4c372419585261caa0c9c293119d063614987b883170a4c3f74183852623820c0c293113d05fe14986a282f70a4c38f416385261c520abc2930eed0556149879e82970a4c39d414985261d4a0a3c2930f11050e149876882770a4c384413585261eaa097c293030235443df412d85261f0a02cc45704f60162073c0e70029049e1d787a282430ab404341138426044c2c9411f8492005205dc279017504661138014822f0994043411191d63594462410b875a2192084caa7002902ee14580ba81db019c07640f981f20052080c10105ca021a054c0a90b3d0416054863c820702a412040fd8152230a07dc0a90b8d03be054862e81db02a427740e58152128206fc43701ba015206dca7d08d503462178086800308ac1148000819b0ccc04340158ebe00540458748819709a40434015802a1dfa060c0a905e500560fa87b1096607d41228015074d01460288180817b1da43c482210976191c254875281730af404340b5885202f2054c0b5095a12ac225823b010e02a42438483054a108458e832111ba22c205ac17f015312b42558445095612b442c845f1595028610f8570813f12e41d38647071628c42b485430c32049c1a28465037e000203ec3df00f9026e25c80ca80eb35f43a5406f8c1a19344f586bc80cb0b1c043403d8c1e00f41128b0c805f00bc5de406382a60fe2030c2b9010d00060008c3a80270004009405f800215d202bc36f0ee5011605f8694807b183c0a381951685003e12c825d0849002e158808680130aac043400185260004066866e80030004334800900be018c00581290cea003c06f854e801f) (ReplayFast.packedGroup 6 0x139c609801101c20852008c10509ce017c0218585012600440af8039000a0572008c043020a139c02f8585182604cc21380930036103409380108037010c08284e700be161401d845f0035007e059810280372e2c05c8b7c802f005c05c820b15a5005e5bd822715b1002e22e803a8013002456a822516e90026004806115a5001600582c300160ca4047801700ba006c002800d017e033a006c0fb07a10016005800d07da0c8c01180f901ca078c194808f02ee043c00b805d003603d4036801f006e06240a7815108020ffc03a80050106015a002c02700620894002407586460c4201bc0a708b603b200fc06d001a002c00f8177021e0c8c00b805d003603fc03a8159014e00dc01688e701a501d607f803b09ce0fb400b8189029e1004188807f025901b6005832b011e005c02e86c50242021c08a811902a201b45cc400d802e01741f680b5025e003436284e709d20dc409f81510282023c092811900da2e5c56e82071725002e03a801700ba023c0054075826a04c446c89b708ae086c09b801700ba007c2748d8100ea04fa09bc13111b204d400b805d136e006c00b8d51019d04d600b805d01860464005c137026a082c0058ada826f2b745c78061172504d656f8229172104c600b805d020104b600b801b0c7e03ec27381cb0266054402b40d58416002c56a407581fe0352036c20d025a1d2c0548d130ec1015e03a837500ad0046136826700ca2c545b78b6100222d1a013c0271751003618c800c80830104036412f86f60032096c041087101260208048811b023400640a7814e0032095c04102d9049e09b800c824701043e4411f8796003208ec16900190466020844c82270bb400641118082236a087c041039d042e0f4800c820f0d2c006406b808201aa082c1310019040e1b9800c81ff134c00640fb89f6003207cc4c1001903de25f800c81e701043ab40f180821c72075c0410f05039e020877c81c701043bd40c980822102063c0410da5030e020822e817b010442440bb80821e1a05ac43b001902ce21f800c815b01040e840a980821e02052c0410f09028e220800c81370104398409780821daa048c551001900a6014800c8027003400982a1069610fc1cd81451a91023e02082328033010411980790031022610980e90255006600c8b23166a01040fc808f0e821d1c39e81290d9a1514595850f01d10066006808f00ce2e4c59b83ad0e8e1cf439f8019040207bc0b3802900260222002cb9316e22d8c57880051649023e041874a81131d3443f874e810f275400640838bfa003203cc73d044201be020874080cf01040ce818680bf156c006403b801a00ec0568d58807700ec1958b8880772dfc5c3806115ae002401d8b7880a7014c3a3405981f20032029c0410efa022c3ae40439832003200ac3ad075e0052020c1f5001900ce068874e806302445674027974a0e5c59640258952010c0b74013801a10fc1a4400f95b22dec0438b80801b024c0a4802502ae00c400684a9080a14ac00787a3032a1fb40c1400f8952101429583a90a060eac32580330026003c096820f0152338c013403389520eac32583a90a0618e41d7812d0026083c04a84f304861f32018c7db00250096012800d806602ac018800d0952055c31c8c730026085c08780d913fa050a019c031001a031a018c00f018e04b425480ab0c7231cc00982170296055c2918202804b067c5104013828e010409a80250292129c09684050a5a0eac3258031094e101429580b103d60ea4281851f00a6087c111817f11a201c40f3808f019211f4019844f049a041c00985470ada27bc23c861d01c615a2029c4a70c8e11e44684031825a058c10f863b0062202c27c80d905d2028a012c025001d010e0e988d080830104006800e8083052402080430286075c0dc808b0952062c507812c808706e40208149043203ca020c149035e022c0c0403f807e04f409c4027804e1f6c0124027804e010424f8043038e04b417488c6808707cc08c4041893a010402c80891add010624e81df03c2095c0de81b5084e05242548a30804f0524096800d004e01040e383df095208444e183ab0a06192c0ed84bb028501062548459157a175c2f884271462097c10681bd032a0a2403887a2804f04b40128237001a08440c781bf07c612e40138041038e010c22c84b90422109c06886c50f162a8c1438277116a03ac0bc820918ce35e2021c459095211940e081ab02f2014a020c1bf07c612e401381f900de02d429d85430136247c521846308ca01340db81c9012e15e402f8c7d045605aa013c6190c2e05945e681da804b0524049807900ce0034253863909b20eac3258149016602c460b80a90259003e05280410056024c2e48865001e0eb41b38192801f02940078025008200ac05d812d08ae219409183ad0086055419782eb004d0106052802b01760104041800f004a129c0968457042618e426c81a7068e129c6b580d905d6077469184528107024c09a40418126020c0c980a5001e009402084a9005602ec096845709ce100c1d4850b0a2603fc1ea832f075a0fec6a081a48177078c0f8801581d20052041c0a5001e00940ea80410952115c04986710efa06942018c170a1602ac04140a5829202940a184a9074e3034049808b0366292a059c13b011605ea052c0b3014a)))) (q (q (ReplayFast.packedGroup 5 0x7a009c079012609b40094017980a00540628090802b008405b810c8013043c1fb40018012005425280010027159439e40018012005400084a503b2004c1f9838b0116192c11884f902160eb43b08095002d005600a809300121c0c2b280930e06002400dcc2f0ec9005600a80370035005604981230012004e2b280f28013000400480390062004c00a4039801200dc018401380520342004c009000201e404980e703b210a408c80f3014a0754083810b11a202a4063817d01ba176c055833100f60422004c21b0002088400483f3046207640098118806f2af42738090801308840008079023200c401b8029045a00241f4808d0056001c0424001810e000201bc09301ce08843ae403181d608843b140158eca08840524001806e005401c818f0976075425483a70a7a012c04583ab0c9628c430d800109e900560498031002a09b42b280368063024c00a826d006e00c40338221017a1d44028807d019100563a58039006e12ec018808d036a117c24d8ac90c8e15a400a8066807300dc25d8031007200ac06180671542191a01cc4a9006e00c4045802b013602ec52f8096806f00dc01c80ad00aa2d1409583f90e7900e6049804f0062186c0e083f7007100de049804f006200dc01680398ec20ea42898d750eb500de0798093009e002e005861a806300c43a58761006e022c078403781261e8c039874a8063024c3818031006e00e405880dd0162024427484e7007600a41068a30807703cc20281ed01bd00e601880c701161b3a01bc09300a500c6049870300620704024875114620834396803700521d3201bc2f102f204e404840318126009e381861a80470e9403b808f0089007e04987030b6e01ba00bc1e319b50046043874a800b03fc002400f81ee1b141f4841c801707143974009884e08b407b8112800f22cc39e4005820a139c2748007028a00140bb8127021e00fa002c007028a017c0218093015a004400b801f04020024002800b007a1cda002c419088e05d418e80048017304c00780d5001500260b08099008e002200fc00700be01a45c5401781261ccc04980430f460044056805f084e083403580da8023001c00f8176800f010c02f8011003e0474003804d002e0b8401d809304da041427484e70046109c01380630062027c052403181161cbc1d4821d0ecd009e213874b0e9e01bc03c83350972066461f87450e5a218436640178022007c00b80a50e9e022c3b240178126004408e826d00be109c00b802381d6006e3a6808b0ec5005e1ee83ab14620cfc300832f04be104414b810080230b8c008801700760c74007c009001d0046171810f020a) (q (ReplayFast.packedGroup 4 0xeb400687608017024c108875d000a109c1ae875b01fa1b3c01287668013024c000800301161d743818151084e02cc05a876300aa032c03886cf00121d9c03e875a8007000c00583690126000c00582210002109c3a380130e9a200c007401381261c0c001800b0442000405a8c2f0e9d002e0378d1b0007024c0018001084e002c02080268017000c00084a7084e002c0794011818e03f40714007800e1d92001c0030e79003e1fe874f000f02cc06540038002109c00183f90ec5000e00780070002028c016811f186e000a007c0930002028c3818427000e00b40328a30800300040a8800f000e003c00081511a360044043802b0126003c3ae801104260054043800102a2004c0118763006a1d6a00ac0930022021c007800102a2007c0038015074a00743b087650eba12e400b401d8126054425d836901ce005c0544015812600040a8800f010e001c008801f08be05cc362815b005a005400e83eb07de204c03283430b2e2ef4017822d06d20292003c09300a612a42028007086d007e0498011010e003c254800102a200ac202843700a6001e2958cf1000d005e108801701d203641d78cbf099d004e02d8011801e12a40008151080a0dd42958cf10ea9003e00880930e06024c009801f0052083400c83211462003c019401f80f2) (ReplayFast.packedGroup 3 0x1bc381804917ca1cf2003c0930e06000c0008005084e001c07380f303aa12ec00481110136028c46880c70c8e04646a880e3022e03340cb89cc8013024c07984bb03aa039c000800901d623443238093018e039c00284270436046426e80bb002208f4135808902f22022004c0f3000a109c05180b508b2029400480ef0231002604984bb01ce13d4325857d0fda031c01680e3019a0afa003c0930e06000404580090016001c3b180b50035001e049875d0e06109c32384750972001c282400b81261c0c11c833a8013024c000808b0e06109c0048765097202bc04e811919761cbc0058763014628c42b4832f041a))) (q (ReplayFast.packedGroup 2 0xe0498001000e1d1c3a580030e9a028c10682010032023c03c83211735000e0498001000a001c004872d00de1c0c0018151084e003c00881c10016028439f80d701821d12008c0930e060cea007c0930e8e01bc3818201016600363a7811b0e79002e049874700de04a436683e707ee22ba004c093000e) (q (ReplayFast.packedGroup 1 0x109c39e80790976066c3a84005812600143a387030e9e003403380c10ea21d140408058801b024c25c87030c8d002e0498001000e01bc38180b50019) (ReplayFast.packedGroup 0 0x24c003874700161d3400080090e5a000c00280b30196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21037 : (runProg 6 (evenMask 217) (s21037,get4 s21037 0) p21037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h55 h56 h63 h64 h75 h76 h80 h84 h90 h91 h103 h107 h108 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u39 := (R u103 Z1977 103)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5270,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6120,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2602,Z3786⟩,⟨⟨(R Z298 u69 69),(R Z5398 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1750,Z6508,Z1750,Z1750⟩,(R (R u57 Z2948 57) u61 61),(R Z4263 u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5524,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6937 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z3315 u120 120) u127 127),(R Z4954 u91 91)⟩,⟨⟨Z1044,(R Z5734 u117 117),Z1044,Z1044⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R Z7750 u28 28) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3568,(R (R Z5120 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5317 u90 90) u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u63 Z1560 63),(R (R Z6232 u55 55) u75 75),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2663,Z3833⟩,⟨⟨(R u1 Z404 1),(R Z5431 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u107 Z1799 107),Z6593,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z2964 121),(R Z4407 u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z5594 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z7232 u75 75),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,Z3359,Z4995⟩,⟨⟨Z1103,(R Z5784 u117 117),Z1103,Z1103⟩,⟨Z2334,(R Z7799 u108 108),Z2334,Z2334⟩,Z3617,(R (R Z5149 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5341 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1634,(R Z6316 u80 80),Z1634,Z1634⟩,Z2706,Z3877⟩,⟨⟨(R u76 Z481 76),(R Z5458 u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1831,Z6682,Z1831,Z1831⟩,(R u121 (R u107 Z3047 107) 121),(R Z4659 u117 117)⟩,⟨⟨(R u65 Z845 65),Z5630,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2067,(R Z7502 u28 28),Z2067,Z2067⟩,Z3430,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨⟨Z1182,(R Z5950 u55 55),Z1182,Z1182⟩,Z2461,Z3689,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5366 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1717,Z6424,Z1717,Z1717⟩,(R u56 Z2897 56),Z4083⟩,⟨⟨Z623,(R Z5492 u91 91),Z623,Z623⟩,⟨Z1863,Z6856,Z1863,Z1863⟩,(R u126 Z3195 126),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5680,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2140,Z7607,Z2140,Z2140⟩,Z3500,(R (R (R Z5095 u20 20) u84 84) u91 91)⟩,⟨⟨(R u121 Z1280 121),(R Z6028 u55 55),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2515 57),Z3738,(R (R Z5218 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5286,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1496,(R Z6168 u55 55),Z1496,Z1496⟩,Z2611,Z3801⟩,⟨⟨(R u7 Z337 7),(R Z5406 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1755,(R Z6529 u55 55),Z1755,Z1755⟩,(R u121 Z2952 121),(R Z4315 u91 91)⟩,⟨⟨Z683,Z5544,Z683,Z683⟩,⟨Z1951,Z6976,Z1951,Z1951⟩,Z3322,(R Z4964 u91 91)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5748 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2256,(R (R Z7762 u28 28) u55 55),Z2256,Z2256⟩,Z3575,(R (R Z5125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u63 Z1571 63),Z6252,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u56 Z2667 56),Z3858⟩,⟨⟨(R u65 Z431 65),(R Z5436 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1819,(R Z6628 u55 55),Z1819,Z1819⟩,(R u62 (R u57 Z2972 57) 62),Z4439⟩,⟨⟨Z774,Z5601,Z774,Z774⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z7322 u28 28),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,Z3376,Z5016⟩,⟨⟨Z1123,Z5826,Z1123,Z1123⟩,⟨(R Z2345 u110 110),Z7809,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3633,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5346 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1656 u80 80),(R Z6340 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2717 u84 84) u120 120),Z3881⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5466 u91 91),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1835,(R Z6709 u55 55),Z1835,Z1835⟩,(R Z3092 u64 64),(R Z4715 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5639 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2091 57),Z7552,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3451,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1203 u20 20),(R Z5972 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2477 u46 46) u64 64),Z3707,(R Z5198 u90 90)⟩⟩,⟨⟨⟨Z259,(R Z5371 u90 90),Z259,Z259⟩,⟨Z1726,Z6440,Z1726,Z1726⟩,(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z635,(R (R Z5499 u91 91) u117 117),Z635,Z635⟩,⟨Z1871,Z6864,Z1871,Z1871⟩,(R u126 Z3203 126),Z4932⟩,⟨⟨Z935,(R Z5689 u117 117),Z935,Z935⟩,⟨(R Z2159 u46 46),Z7654,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3519,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩,⟨⟨(R Z1312 u28 28),Z6052,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u121 Z2535 121),Z3756,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5293,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u126 Z1535 126),(R Z6192 u75 75),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2634 u55 55),Z3808⟩,⟨⟨(R u7 Z341 7),(R Z5420 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1760,Z6573,Z1760,Z1760⟩,(R u121 Z2956 121),(R Z4343 u91 91)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5564,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1971 u110 110),(R Z6995 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3333,Z4972⟩,⟨⟨Z1077,Z5766,Z1077,Z1077⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z7778 u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3594,(R (R Z5132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5329 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6276,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,Z2674,Z3862⟩,⟨⟨Z459,(R Z5444 u91 91),Z459,Z459⟩,⟨Z1823,Z6646,Z1823,Z1823⟩,Z3018,Z4527⟩,⟨⟨Z811,Z5609,Z811,Z811⟩,⟨Z2041,(R Z7391 u55 55),Z2041,Z2041⟩,Z3385,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1127,Z5838,Z1127,Z1127⟩,⟨(R u63 Z2411 63),(R Z7823 u108 108),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3645,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5352 u90 90),Z141,Z141⟩,⟨(R u65 Z1689 65),Z6384,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z3885⟩,⟨⟨(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108),(R Z5481 u91 91),(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108)⟩,⟨Z1845,(R Z6808 u28 28),Z1845,Z1845⟩,Z3102,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z864,Z5653,Z864,Z864⟩,⟨(R u121 Z2117 121),(R Z7589 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3456,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5996,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,(R (R Z2501 u108 108) u110 110),Z3713,(R (R Z5204 u90 90) u117 117)⟩⟩,⟨⟨⟨Z269,(R (R Z5378 u90 90) u117 117),Z269,Z269⟩,⟨Z1735,Z6468,Z1735,Z1735⟩,(R u57 Z2936 57),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5511,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u103 Z1899 103),(R Z6874 u108 108),(R u103 Z1899 103),(R u103 Z1899 103)⟩,(R u63 Z3230 63),(R Z4940 u90 90)⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),Z5700,(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7723 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3531,(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R Z1364 u28 28),Z6076,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2548 121),Z3762,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5313 u90 90) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u126 Z1546 126),(R Z6212 u75 75),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2649,Z3827⟩,⟨⟨Z387,(R Z5425 u91 91),Z387,Z387⟩,⟨(R (R Z1787 u39 39) u43 43),Z6584,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,(R u121 Z2960 121),Z4371⟩,⟨⟨(R u7 Z710 7),Z5588,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1976 u110 110),(R Z7026 u55 55),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3352,Z4981⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5772,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7790 u55 55),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3613,(R (R Z5140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5334 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1614,(R Z6300 u80 80),Z1614,Z1614⟩,(R Z2690 u20 20),Z3873⟩,⟨⟨(R u76 Z470 76),(R Z5452 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1827,(R Z6660 u108 108),Z1827,Z1827⟩,(R u63 (R u57 Z3029 57) 63),Z4627⟩,⟨⟨(R u1 Z825 1),Z5625,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2052 u39 39),(R (R Z7464 u80 80) u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3422,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z5848 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R u103 Z2432 103) 107),(R Z7844 u108 108),(R u107 (R u103 Z2432 103) 107),(R u107 (R u103 Z2432 103) 107)⟩,Z3663,(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5359 u90 90) u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u65 Z1698 65),(R Z6410 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2816 126),(R Z4059 u90 90)⟩,⟨⟨Z599,(R Z5486 u91 91),Z599,Z599⟩,⟨Z1851,(R (R Z6844 u28 28) u108 108),Z1851,Z1851⟩,(R Z3121 u108 108),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z897,Z5664,Z897,Z897⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7593 u28 28) u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3471,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩,⟨⟨(R u57 Z1244 57),Z6012,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2506 u80 80) u108 108) u110 110),Z3732,(R Z5214 u91 91)⟩⟩,⟨⟨⟨Z293,(R Z5392 u90 90),Z293,Z293⟩,⟨Z1743,Z6484,Z1743,Z1743⟩,(R u57 Z2941 57),(R Z4195 u91 91)⟩,⟨⟨Z653,Z5516,Z653,Z653⟩,⟨Z1925,Z6892,Z1925,Z1925⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z4946 u90 90)⟩,⟨⟨Z1023,Z5726,Z1023,Z1023⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7743 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3547,(R (R Z5115 u20 20) u84 84)⟩,⟨⟨Z1447,(R Z6100 u55 55),Z1447,Z1447⟩,(R Z2582 u54 54),Z3778,(R Z5254 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5273 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6136,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2607,Z3787⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5399 u90 90) u117 117),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1752,Z6512,Z1752,Z1752⟩,(R u121 Z2949 121),(R Z4283 u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5525,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6949 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3318,(R Z4955 u91 91)⟩,⟨⟨Z1049,Z5736,Z1049,Z1049⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z7753 u28 28) u55 55),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3570,(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5319 u90 90) u91 91),Z35,Z35⟩,⟨(R u63 Z1562 63),(R Z6236 u80 80),(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2664,Z3835⟩,⟨⟨(R u1 Z405 1),(R Z5432 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u107 Z1805 107),(R Z6600 u55 55),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 (R u57 Z2966 57) 62),Z4413⟩,⟨⟨(R u7 Z720 7),Z5596,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z7260 u75 75),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z3372,(R Z4998 u117 117)⟩,⟨⟨Z1105,(R Z5819 u117 117),Z1105,Z1105⟩,⟨Z2336,Z7801,Z2336,Z2336⟩,Z3619,(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5342 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1639,(R Z6324 u80 80),Z1639,Z1639⟩,(R Z2713 u120 120),Z3878⟩,⟨⟨Z484,(R Z5459 u91 91),Z484,Z484⟩,⟨Z1832,(R Z6688 u55 55),Z1832,Z1832⟩,(R u121 (R u107 Z3058 107) 121),Z4665⟩,⟨⟨(R u65 Z847 65),Z5633,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7512 u28 28),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3443,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩,⟨⟨(R u56 Z1191 56),Z5960,(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2463,Z3691,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5367 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1718,Z6428,Z1718,Z1718⟩,(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),Z4091⟩,⟨⟨Z625,(R Z5494 u91 91),Z625,Z625⟩,⟨(R Z1865 u108 108),Z6858,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u126 Z3197 126),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z915 u90 90),(R Z5683 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2145,(R Z7623 u108 108),Z2145,Z2145⟩,Z3501,(R (R (R Z5096 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),Z6032,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u57 Z2518 57),Z3739,(R Z5220 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5287,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1497,(R (R Z6176 u75 75) u80 80),Z1497,Z1497⟩,Z2612,Z3803⟩,⟨⟨(R u7 Z338 7),(R (R Z5413 u90 90) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1756,(R Z6532 u55 55),Z1756,Z1756⟩,(R u121 Z2953 121),(R Z4319 u91 91)⟩,⟨⟨Z695,Z5549,Z695,Z695⟩,⟨Z1957,(R Z6981 u55 55),Z1957,Z1957⟩,Z3323,Z4966⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5761,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2259,(R (R (R Z7765 u28 28) u55 55) u108 108),Z2259,Z2259⟩,Z3589,(R (R Z5127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5325 u90 90) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u63 Z1572 63),Z6260,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2668,Z3859⟩,⟨⟨Z440,(R Z5437 u91 91),Z440,Z440⟩,⟨Z1820,Z6632,Z1820,Z1820⟩,(R u126 (R u121 Z2992 121) 126),Z4443⟩,⟨⟨(R Z779 u12 12),Z5602,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z7365,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z3380,Z5040⟩,⟨⟨Z1124,(R Z5828 u117 117),Z1124,Z1124⟩,⟨(R Z2346 u110 110),Z7810,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3641,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5347 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z1663 1),(R (R Z6348 u55 55) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2718 u84 84) u120 120),Z3882⟩,⟨⟨(R Z519 u43 43),(R Z5467 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1836,(R Z6710 u55 55),Z1836,Z1836⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5641,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2093 57),(R Z7568 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3452,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5980,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R (R Z2478 u46 46) u64 64),Z3708,(R Z5200 u90 90)⟩⟩,⟨⟨⟨Z263,(R Z5374 u90 90),Z263,Z263⟩,⟨Z1729,(R Z6448 u55 55),Z1729,Z1729⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨Z644,(R (R Z5504 u91 91) u117 117),Z644,Z644⟩,⟨Z1879,(R Z6865 u108 108),Z1879,Z1879⟩,(R u126 Z3206 126),(R (R Z4937 u90 90) u91 91)⟩,⟨⟨(R Z938 u20 20),Z5691,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2160,(R Z7689 u28 28),Z2160,Z2160⟩,Z3522,(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z6056,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u121 Z2541 121),Z3757,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5294 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u126 Z1536 126),(R (R Z6196 u28 28) u75 75),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2635 u55 55),Z3809⟩,⟨⟨(R u7 Z342 7),(R Z5421 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1761,Z6576,Z1761,Z1761⟩,(R u121 Z2957 121),(R (R Z4355 u91 91) u117 117)⟩,⟨⟨(R Z703 u110 110),Z5570,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1972 u110 110),(R Z6996 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3335,(R Z4975 u117 117)⟩,⟨⟨Z1079,Z5768,Z1079,Z1079⟩,⟨Z2295,(R Z7787 u108 108),Z2295,Z2295⟩,Z3596,(R (R Z5133 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5330 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),Z6284,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,(R u56 Z2677 56),Z3863⟩,⟨⟨Z460,(R Z5446 u91 91),Z460,Z460⟩,⟨Z1824,Z6648,Z1824,Z1824⟩,(R u63 (R u57 Z3019 57) 63),(R Z4539 u117 117)⟩,⟨⟨(R u1 Z814 1),Z5610,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u56 Z2042 56),(R (R Z7413 u28 28) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3386,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z1128,(R Z5839 u117 117),Z1128,Z1128⟩,⟨(R (R Z2423 u39 39) u43 43),(R Z7826 u55 55),(R (R Z2423 u39 39) u43 43),(R (R Z2423 u39 39) u43 43)⟩,Z3647,(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5353 u90 90),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u65 Z1692 65),(R Z6400 u55 55),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),Z3886⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),(R Z5482 u91 91),(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨Z1847,(R Z6840 u28 28),Z1847,Z1847⟩,Z3115,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z882,Z5656,Z882,Z882⟩,⟨(R u121 Z2119 121),(R Z7590 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3458,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨Z1235,Z6000,Z1235,Z1235⟩,(R (R (R Z2502 u80 80) u108 108) u110 110),Z3715,(R Z5206 u90 90)⟩⟩,⟨⟨⟨Z270,(R Z5380 u90 90),Z270,Z270⟩,⟨Z1736,Z6472,Z1736,Z1736⟩,(R u57 Z2937 57),(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R Z650 u69 69),Z5513,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1902,Z6875,Z1902,Z1902⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z4942 u90 90)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5703 u117 117),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z7729 u55 55) u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3534,(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R Z1365 u28 28),Z6080,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2560,Z3763,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5314 u90 90) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1553,(R Z6216 u75 75),Z1553,Z1553⟩,Z2660,Z3829⟩,⟨⟨(R u1 Z389 1),(R Z5426 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1788 u39 39),(R Z6585 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u121 Z2961 121),Z4379⟩,⟨⟨(R u7 Z713 7),Z5590,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z7059,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,Z3353,Z4983⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5775 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7793 u55 55) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3614,(R (R Z5141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5335 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6304 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2694,Z3874⟩,⟨⟨Z473,(R Z5454 u91 91),Z473,Z473⟩,⟨Z1828,Z6664,Z1828,Z1828⟩,(R u63 (R u57 Z3031 57) 63),(R Z4635 u117 117)⟩,⟨⟨(R u1 Z827 1),Z5626,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u103 Z2057 103),(R Z7465 u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3425,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),Z5855,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u103 Z2438 103) 107),(R (R Z7845 u55 55) u108 108),(R u107 (R u103 Z2438 103) 107),(R u107 (R u103 Z2438 103) 107)⟩,Z3671,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5361 u90 90),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u65 Z1703 65),(R Z6412 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2818 126),Z4067⟩,⟨⟨Z609,(R Z5488 u91 91),Z609,Z609⟩,⟨Z1854,Z6849,Z1854,Z1854⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z909,Z5665,Z909,Z909⟩,⟨(R u121 Z2126 121),(R Z7594 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472,(R (R (R Z5091 u20 20) u84 84) u91 91)⟩,⟨⟨(R u57 Z1245 57),(R Z6016 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2507,Z3733,(R Z5215 u91 91)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5393 u90 90) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1744,(R Z6492 u55 55),Z1744,Z1744⟩,(R u57 Z2945 57),Z4199⟩,⟨⟨Z654,Z5519,Z654,Z654⟩,⟨Z1928,Z6923,Z1928,Z1928⟩,(R u126 Z3302 126),(R Z4947 u90 90)⟩,⟨⟨Z1030,Z5727,Z1030,Z1030⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R Z7744 u28 28) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3563,(R (R Z5116 u20 20) u84 84)⟩,⟨⟨Z1461,(R Z6104 u75 75),Z1461,Z1461⟩,(R Z2585 u54 54),Z3780,Z5256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1490,Z6148,Z1490,Z1490⟩,Z2608,Z3794⟩,⟨⟨(R u7 Z335 7),(R Z5401 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1753,Z6516,Z1753,Z1753⟩,(R u121 Z2950 121),(R Z4307 u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5530,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6961 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3319,(R Z4960 u91 91)⟩,⟨⟨Z1054,Z5741,Z1054,Z1054⟩,⟨Z2253,(R Z7754 u28 28),Z2253,Z2253⟩,Z3572,(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5320 u90 90) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 Z1566 63),Z6244,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2665,Z3837⟩,⟨⟨(R u65 Z418 65),(R Z5433 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u107 (R u103 Z1808 103) 107),Z6604,(R u107 (R u103 Z1808 103) 107),(R u107 (R u103 Z1808 103) 107)⟩,(R u62 (R u57 Z2970 57) 62),Z4427⟩,⟨⟨(R u7 Z722 7),Z5598,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R (R Z7283 u75 75) u108 108),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,Z3373,Z5000⟩,⟨⟨Z1108,Z5821,Z1108,Z1108⟩,⟨(R Z2342 u110 110),Z7803,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3620,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5344 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1641,(R Z6328 u80 80),Z1641,Z1641⟩,(R (R Z2714 u84 84) u120 120),Z3879⟩,⟨⟨(R Z491 u90 90),(R Z5462 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1833,(R (R Z6700 u55 55) u108 108),Z1833,Z1833⟩,Z3071,Z4667⟩,⟨⟨(R u65 Z849 65),(R Z5634 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,Z7520,Z2083,Z2083⟩,Z3445,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩,⟨⟨(R u56 Z1197 56),(R Z5964 u75 75),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2472,Z3692,(R (R Z5193 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5368 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1723,Z6432,Z1723,Z1723⟩,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z4095⟩,⟨⟨Z631,(R (R Z5495 u91 91) u117 117),Z631,Z631⟩,⟨(R Z1866 u108 108),(R Z6859 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z3199 126),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5685,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2151,(R Z7626 u55 55),Z2151,Z2151⟩,Z3503,(R (R (R Z5097 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z6040,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u57 Z2524 57),Z3741,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5288 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1498,(R Z6184 u75 75),Z1498,Z1498⟩,Z2613,Z3805⟩,⟨⟨(R u7 Z339 7),(R Z5418 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1757,(R Z6536 u28 28),Z1757,Z1757⟩,(R u121 Z2954 121),(R Z4327 u91 91)⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5559,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1963,(R Z6982 u28 28),Z1963,Z1963⟩,Z3325,Z4968⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5762,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R Z2264 u12 12) u43 43),(R (R Z7768 u28 28) u55 55),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3591,(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5327 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1574,Z6268,Z1574,Z1574⟩,(R u56 Z2671 56),Z3860⟩,⟨⟨Z446,(R Z5438 u91 91),Z446,Z446⟩,⟨Z1821,Z6636,Z1821,Z1821⟩,(R u126 (R u121 Z2996 121) 126),(R Z4455 u117 117)⟩,⟨⟨(R Z780 u12 12),Z5603,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z7372,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,Z3382,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨Z1125,Z5830,Z1125,Z1125⟩,⟨Z2401,(R Z7812 u108 108),Z2401,Z2401⟩,Z3642,(R (R Z5165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5348 u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z1666 1),Z6368,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2738,Z3883⟩,⟨⟨(R u76 Z586 76),(R (R Z5469 u91 91) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1837,(R Z6712 u55 55),Z1837,Z1837⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),Z5645,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7572,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3454,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z5984,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,(R (R Z2480 u46 46) u64 64),Z3710,(R Z5201 u90 90)⟩⟩,⟨⟨⟨Z267,(R Z5375 u90 90),Z267,Z267⟩,⟨Z1730,Z6452,Z1730,Z1730⟩,(R u57 Z2933 57),(R (R Z4135 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5509,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1888,Z6867,Z1888,Z1888⟩,(R u126 Z3208 126),(R Z4938 u90 90)⟩,⟨⟨(R Z940 u20 20),Z5693,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2161 u46 46),(R (R Z7696 u28 28) u55 55),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3524,(R (R Z5103 u20 20) u84 84)⟩,⟨⟨Z1358,Z6060,Z1358,Z1358⟩,(R u121 Z2542 121),Z3759,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 Z1541 126),(R Z6200 u75 75),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2645,Z3823⟩,⟨⟨(R u7 Z343 7),(R Z5423 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1762,Z6580,Z1762,Z1762⟩,(R u121 Z2958 121),(R Z4361 u91 91)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5579,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1974 u110 110),Z7011,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3341,Z4977⟩,⟨⟨Z1082,Z5769,Z1082,Z1082⟩,⟨Z2306,Z7788,Z2306,Z2306⟩,Z3610,(R (R Z5136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5332 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z6288,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,(R u56 Z2678 56),Z3866⟩,⟨⟨(R Z464 u12 12),(R Z5447 u91 91),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1825,(R Z6652 u55 55),Z1825,Z1825⟩,(R u57 Z3020 57),(R Z4575 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5613 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u56 Z2044 56),(R Z7456 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3388,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z5841,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2428 107),(R Z7828 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3651,(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5355 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u65 Z1694 65),Z6404,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),(R Z5483 u91 91),(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108)⟩,⟨Z1848,(R Z6841 u28 28),Z1848,Z1848⟩,(R Z3118 u108 108),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R Z5659 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7591 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3469,(R (R (R Z5088 u20 20) u84 84) u91 91)⟩,⟨⟨(R u57 Z1239 57),Z6004,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2503 u80 80) u108 108) u110 110),Z3725,(R Z5210 u91 91)⟩⟩,⟨⟨⟨Z290,(R Z5390 u90 90),Z290,Z290⟩,⟨Z1740,Z6476,Z1740,Z1740⟩,(R u57 Z2939 57),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5514,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6876,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z4944 u90 90)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5710,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z2187 u110 110),(R Z7741 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3545,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩,⟨⟨(R u76 Z1439 76),Z6084,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2576,Z3775,Z5250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5315 u90 90) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1554,(R (R Z6220 u75 75) u108 108),Z1554,Z1554⟩,Z2661,Z3830⟩,⟨⟨(R u1 Z392 1),(R (R Z5427 u91 91) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1791 u39 39) u43 43),(R Z6588 u108 108),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,(R u121 Z2962 121),Z4391⟩,⟨⟨(R u7 Z714 7),Z5591,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z7073 u80 80),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,Z3355,Z4984⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5777,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7796 u55 55),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3615,(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5338 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6308 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2695,Z3875⟩,⟨⟨(R u76 Z477 76),(R Z5456 u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1829,(R Z6672 u55 55),Z1829,Z1829⟩,(R u57 Z3033 57),Z4641⟩,⟨⟨(R u65 Z840 65),Z5627,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2058 103),(R Z7474 u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3427,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91)⟩,⟨⟨(R u7 Z1143 7),(R Z5858 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2454,(R Z7848 u55 55),Z2454,Z2454⟩,Z3675,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5363 u90 90),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u65 Z1704 65),Z6416,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2821 u117 117) u120 120),Z4071⟩,⟨⟨Z620,(R Z5489 u91 91),Z620,Z620⟩,⟨Z1857,Z6851,Z1857,Z1857⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5668 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R Z7595 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3475,(R (R (R Z5092 u20 20) u84 84) u91 91)⟩,⟨⟨(R u57 Z1248 57),Z6020,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2509 57),Z3735,(R Z5216 u91 91)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5395 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1746,(R Z6493 u28 28),Z1746,Z1746⟩,(R u57 Z2946 57),Z4203⟩,⟨⟨Z657,Z5521,Z657,Z657⟩,⟨Z1931,Z6926,Z1931,Z1931⟩,(R u126 Z3303 126),(R Z4950 u90 90)⟩,⟨⟨Z1032,(R Z5728 u117 117),Z1032,Z1032⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R Z7747 u28 28) u55 55),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3564,(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),Z6108,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2586 u54 54),Z3782,Z5261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5285,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1495,Z6152,Z1495,Z1495⟩,Z2610,Z3795⟩,⟨⟨(R u7 Z336 7),(R (R Z5404 u90 90) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1754,Z6524,Z1754,Z1754⟩,(R u121 Z2951 121),(R Z4313 u91 91)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5534,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6972 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3321,(R Z4961 u91 91)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5745,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2254,(R (R Z7759 u28 28) u108 108),Z2254,Z2254⟩,Z3574,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5321 u90 90) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u63 Z1568 63),Z6248,(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2666,Z3854⟩,⟨⟨(R u65 Z430 65),(R Z5435 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1818,Z6608,Z1818,Z1818⟩,(R u62 (R u57 Z2971 57) 62),Z4437⟩,⟨⟨(R u7 Z725 7),Z5600,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z7298 u80 80),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,Z3375,Z5007⟩,⟨⟨Z1114,(R Z5824 u117 117),Z1114,Z1114⟩,⟨(R Z2344 u110 110),(R Z7808 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3632,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5345 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1655 u80 80),(R Z6332 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2715 u84 84) u120 120),Z3880⟩,⟨⟨(R Z514 u12 12),(R Z5465 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1834,(R Z6708 u55 55),Z1834,Z1834⟩,Z3079,(R Z4679 u117 117)⟩,⟨⟨(R u65 Z851 65),Z5636,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2089 57),Z7541,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3446,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩,⟨⟨(R u56 Z1198 56),Z5968,(R u56 Z1198 56),(R u56 Z1198 56)⟩,(R (R Z2475 u46 46) u64 64),Z3696,(R Z5196 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5369 u90 90) u117 117),Z247,Z247⟩,⟨Z1724,(R Z6436 u108 108),Z1724,Z1724⟩,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R Z4107 u117 117)⟩,⟨⟨Z632,(R Z5497 u91 91),Z632,Z632⟩,⟨(R Z1869 u108 108),Z6861,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z3201 126),Z4925⟩,⟨⟨Z917,Z5687,Z917,Z917⟩,⟨(R Z2157 u46 46),(R Z7633 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3505,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z6044 u80 80),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u57 Z2525 57),Z3754,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5290,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u126 Z1530 126),(R Z6188 u75 75),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2623,Z3806⟩,⟨⟨(R u7 Z340 7),(R Z5419 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1758,(R Z6548 u28 28),Z1758,Z1758⟩,(R u121 Z2955 121),(R Z4329 u91 91)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5562 u117 117),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1966,(R Z6993 u28 28),Z1966,Z1966⟩,Z3331,Z4971⟩,⟨⟨Z1076,(R Z5764 u117 117),Z1076,Z1076⟩,⟨(R (R Z2266 u12 12) u43 43),Z7777,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3593,(R (R Z5131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5328 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z6272,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,(R u56 Z2672 56),Z3861⟩,⟨⟨Z450,(R Z5441 u91 91),Z450,Z450⟩,⟨Z1822,Z6644,Z1822,Z1822⟩,(R u126 (R u121 Z2997 121) 126),Z4523⟩,⟨⟨(R Z783 u12 12),Z5606,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2030,Z7383,Z2030,Z2030⟩,Z3384,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩,⟨⟨Z1126,(R Z5833 u117 117),Z1126,Z1126⟩,⟨(R u63 Z2404 63),(R Z7813 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3644,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5350 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z1672 1),Z6380,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z3884⟩,⟨⟨(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),(R Z5471 u91 91),(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108)⟩,⟨Z1838,Z6774,Z1838,Z1838⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4906 u20 20) u84 84) u91 91)⟩,⟨⟨Z859,(R Z5648 u117 117),Z859,Z859⟩,⟨(R u121 Z2115 121),(R Z7578 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3455,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),Z5988,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,Z2488,Z3712,(R Z5202 u90 90)⟩⟩,⟨⟨⟨Z268,(R Z5376 u90 90),Z268,Z268⟩,⟨Z1734,Z6460,Z1734,Z1734⟩,(R u57 Z2935 57),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5510,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1893 u39 39),Z6869,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 (R Z3210 u110 110) 126),(R Z4939 u90 90)⟩,⟨⟨Z943,Z5696,Z943,Z943⟩,⟨(R Z2162 u46 46),Z7707,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3527,(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R Z1363 u28 28),Z6068,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2547 121),Z3760,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5308 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u126 Z1542 126),(R Z6204 u75 75),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2646,Z3826⟩,⟨⟨(R u7 Z344 7),(R Z5424 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1765,Z6581,Z1765,Z1765⟩,(R u121 Z2959 121),(R Z4363 u91 91)⟩,⟨⟨(R u7 Z707 7),Z5587,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1975 u110 110),Z7022,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3351,Z4979⟩,⟨⟨Z1088,(R Z5770 u117 117),Z1088,Z1088⟩,⟨Z2310,Z7789,Z2310,Z2310⟩,Z3611,(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5333 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1606,(R Z6292 u55 55),Z1606,Z1606⟩,(R u56 Z2683 56),Z3868⟩,⟨⟨(R u76 Z467 76),(R (R Z5450 u91 91) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1826,Z6656,Z1826,Z1826⟩,(R u57 Z3022 57),Z4623⟩,⟨⟨(R u1 Z823 1),Z5615,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u56 Z2047 56),(R Z7458 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3420,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z5845,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u103 Z2429 103),Z7834,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3661,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5356 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z1695 65),Z6408,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2815 126),Z4055⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R (R Z5484 u91 91) u117 117),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1850,(R Z6843 u28 28),Z1850,Z1850⟩,(R Z3120 u108 108),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z5661,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7592 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3470,(R (R (R Z5089 u20 20) u84 84) u91 91)⟩,⟨⟨(R u57 Z1242 57),Z6008,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2504 u80 80) u110 110),Z3729,(R Z5212 u91 91)⟩⟩,⟨⟨⟨Z291,(R Z5391 u90 90),Z291,Z291⟩,⟨Z1741,(R Z6480 u108 108),Z1741,Z1741⟩,(R u57 Z2940 57),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z652,Z5515,Z652,Z652⟩,⟨Z1924,(R Z6879 u108 108),Z1924,Z1924⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4945 u90 90)⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z5715,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7742 u28 28),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3546,(R (R Z5113 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6092,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R Z2581 u54 54),Z3776,Z5251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5316 u90 90) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u63 Z1557 63),(R Z6224 u75 75),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2662,Z3831⟩,⟨⟨(R u1 Z398 1),(R Z5429 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u107 (R u103 Z1796 103) 107),Z6592,(R u107 (R u103 Z1796 103) 107),(R u107 (R u103 Z1796 103) 107)⟩,(R u121 Z2963 121),Z4393⟩,⟨⟨(R u7 Z716 7),Z5593,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R (R Z7217 u28 28) u75 75),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,Z3357,Z4989⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5779 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7798,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3616,(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5340 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6313 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2700,Z3876⟩,⟨⟨(R u76 Z479 76),(R Z5457 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1830,Z6680,Z1830,Z1830⟩,(R u121 Z3046 121),Z4643⟩,⟨⟨(R u65 Z843 65),(R Z5628 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2061 103),(R Z7491 u28 28),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3428,(R (R (R Z5074 u20 20) u84 84) u90 90)⟩,⟨⟨(R u7 Z1146 7),Z5926,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2459,(R (R Z7850 u55 55) u108 108),Z2459,Z2459⟩,Z3677,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5365 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1712,Z6420,Z1712,Z1712⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z4079⟩,⟨⟨Z621,(R (R Z5490 u91 91) u117 117),Z621,Z621⟩,⟨Z1860,(R Z6852 u108 108),Z1860,Z1860⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5670,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2136,(R (R Z7596 u28 28) u55 55),Z2136,Z2136⟩,Z3489,(R (R (R Z5094 u20 20) u84 84) u91 91)⟩,⟨⟨(R u121 Z1279 121),Z6022,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2512 57),Z3737,(R Z5217 u91 91)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5397 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1749,Z6500,Z1749,Z1749⟩,(R u57 Z2947 57),(R Z4239 u117 117)⟩,⟨⟨Z663,Z5522,Z663,Z663⟩,⟨Z1937,(R Z6931 u55 55),Z1937,Z1937⟩,(R u126 Z3306 126),(R Z4952 u91 91)⟩,⟨⟨Z1038,Z5730,Z1038,Z1038⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z7749 u28 28),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3566,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z6112 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2599,Z3783,Z5269⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21037 ok21037)
