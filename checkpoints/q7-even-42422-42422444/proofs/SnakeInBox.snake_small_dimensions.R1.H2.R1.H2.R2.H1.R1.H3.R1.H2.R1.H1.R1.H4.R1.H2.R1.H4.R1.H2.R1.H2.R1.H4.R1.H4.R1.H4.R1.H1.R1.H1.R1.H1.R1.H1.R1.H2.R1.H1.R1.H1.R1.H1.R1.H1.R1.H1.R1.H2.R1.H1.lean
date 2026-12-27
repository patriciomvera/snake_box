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
private def s36072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 7231790286609372577804) (lf 90117)) (node (lf 6644129827) (lf 105563585773596) (lf 118761215803430) (lf 6644129827)) (node (lf 119860459298954) (lf 1117015860944044084) (lf 119860459298954) (lf 119860459298954)) (node (lf 2007267) (lf 1130496975025029142) (lf 2007267) (lf 2007267))) (node (node (lf 9740205138888510980100) (lf 12482723851) (lf 118757188124692) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 136350985551916) (lf 936857587298123844) (lf 130304007577771)) (node (lf 136354476007576) (lf 864793390150582330) (lf 136354476007576) (lf 136354476007576)) (node (lf 210014640652382) (lf 134702523793446) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1812111379) (lf 123151745204235) (lf 972870988067061782) (lf 1812111379)) (node (lf 34638307581975) (lf 14630469716) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 126450683002964) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 1130514570432561222) (lf 3277089) (lf 3277089))) (node (node (lf 828746454143238280) (lf 136348502523990) (lf 882796790993436704) (lf 828746454143238280)) (node (lf 97322144410151951708749891) (lf 8412697176895033917484) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 59930564976683) (lf 134702523547656) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342667) (lf 118756382867464) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335429) (lf 9060401163) (lf 891789696731136012) (lf 1335429)) (node (lf 125905692565667) (lf 1035913683047710748) (lf 1044936280431722544) (lf 125905692565667)) (node (lf 112713566560397) (lf 918839882200645686) (lf 112713566560397) (lf 112713566560397)) (node (lf 958517) (lf 138000118136858) (lf 958517) (lf 958517))) (node (node (lf 42334217805837) (lf 15435874315) (lf 8560027921910960783380) (lf 42334217805837)) (node (lf 4228259887) (lf 589878) (lf 1044949476316086346) (lf 4228259887)) (node (lf 1126020867820241098) (lf 918839884214009920) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293443) (lf 1130507971483648042) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 102261695397895) (lf 936856484699471894) (lf 46731190542357)) (node (lf 1414164371814629402) (lf 136354072559706) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003074085041039229092) (lf 119853881704534) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 138004682899566) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 7084252369413516525592) (lf 127555697704992) (lf 18143888236565)) (node (lf 55530505183301) (lf 5637586996) (lf 55530505183301) (lf 55530505183301)) (node (lf 892973) (lf 1130531058946473992) (lf 892973) (lf 892973)) (node (lf 3440987) (lf 6494019600652427411464) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 981868287690473483) (lf 828753600296828940) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 837755299711893532) (lf 1071975470382039088) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 5772050486) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 16845832224) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 253969) (lf 981879286095626284) (lf 936856484565254164) (lf 253969)) (node (lf 16040452263) (lf 123157785346106) (lf 16040452263) (lf 16040452263)) (node (lf 6376054863) (lf 1026926275271098432) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 1130525564072607792) (lf 3293453) (lf 3293453))) (node (node (lf 47830433718291) (lf 125353386082376) (lf 90162369658906) (lf 47830433718291)) (node (lf 4228309039) (lf 1008900880973856812) (lf 4228309039) (lf 4228309039)) (node (lf 131407277777063) (lf 1026943867457142880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 7453115184498247565320) (lf 3359035) (lf 3359035))) (node (node (lf 2214846491) (lf 126454038577176) (lf 972870989006585892) (lf 2214846491)) (node (lf 47834058006599) (lf 5637734452) (lf 47834058006599) (lf 47834058006599)) (node (lf 909359) (lf 1130512367516958732) (lf 909359) (lf 909359)) (node (lf 3539301) (lf 1071957875511640072) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221666949) (lf 85767544340491) (lf 999913475881549836) (lf 13221666949)) (node (lf 783720904639398026) (lf 1026906484061798428) (lf 118760544862278) (lf 783720904639398026)) (node (lf 14698569875) (lf 119853881704502) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 1103478676735262756) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 123154631229492) (lf 114359275831318) (lf 1187857)) (node (lf 1466419) (lf 688200) (lf 1466419) (lf 1466419)) (node (lf 141302345490641) (lf 1117004865827668044) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326231) (lf 1130512370872401982) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 125353386082388) (lf 1071961172301299738) (lf 18143619768341)) (node (lf 141300197744825) (lf 9150449846254446313516) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274597) (lf 138003608412254) (lf 7047274597) (lf 7047274597)) (node (lf 3547567) (lf 7305586267904576503816) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 864774696976515096) (lf 855785095410728998) (lf 53330676293661)) (node (lf 1477237857281687620) (lf 126450682986548) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1657385143260479536) (lf 1103489670777962516) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3359091) (lf 118761215557640) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286727) (lf 3539325) (lf 972858892767887372) (lf 286727)) (node (lf 11476983971) (lf 119857237147676) (lf 999917875672891430) (lf 11476983971)) (node (lf 59928551710789) (lf 136347495776308) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023635) (lf 1103489670912180246) (lf 2023635) (lf 2023635))) (node (node (lf 79174032212100) (lf 1105992) (lf 101165002129428) (lf 79174032212100)) (node (lf 97318390243469) (lf 589876) (lf 118761216049220) (lf 97318390243469)) (node (lf 52232909905947) (lf 981886979388637242) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018081) (lf 1130511269750145062) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570224147) (lf 864793387331960839) (lf 972874286601994262) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 868436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876069) (lf 1026940568519524436) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1130525565549002822) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850667656) (lf 119856096428122) (lf 891806189405683744) (lf 972878684850667656)) (node (lf 15235326147) (lf 8412724198492798189612) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 1130511267736879112) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375445) (lf 7453223270889304653832) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335431) (lf 10201653272) (lf 765688905285763084) (lf 1335431)) (node (lf 1026915284114751620) (lf 864776894657511452) (lf 8560145030894435418160) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 1026926274868150326) (lf 114912724033677) (lf 114912724033677)) (node (lf 991351) (lf 138001863180314) (lf 991351) (lf 991351))) (node (node (lf 95118293082253) (lf 16644104312) (lf 936839991890591764) (lf 95118293082253)) (node (lf 7449468971) (lf 14630469686) (lf 1044957173300133982) (lf 7449468971)) (node (lf 15101305037) (lf 981890277923536960) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 138002669322282) (lf 3482023) (lf 3482023))) (node (node (lf 83417800140907063963435012) (lf 918839882200645643) (lf 936857584211116054) (lf 83417800140907063963435012)) (node (lf 1126004372998078634) (lf 136354475212896) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 1117015860944044118) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 1130534363252768862) (lf 3244337) (lf 3244337))) (node (node (lf 10477894764999764770828) (lf 9150287705672744402968) (lf 118760409694240) (lf 10477894764999764770828)) (node (lf 125907840311491) (lf 126450682740788) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 1130485979237498892) (lf 15906676941) (lf 15906676941)) (node (lf 3318163) (lf 7231916385199915925512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 1116976279532273688) (lf 8560036924712169029644) (lf 4630618117)) (node (lf 126455045701766) (lf 8486421093999130017820) (lf 114361961480254) (lf 126455045701766)) (node (lf 15034097868) (lf 126450682986550) (lf 15034097868) (lf 15034097868)) (node (lf 136905775456473) (lf 108859503460384) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 647215) (lf 102258474123275) (lf 936857584076898324) (lf 647215)) (node (lf 4362477613) (lf 136351925076026) (lf 4362477613) (lf 4362477613)) (node (lf 123160269373598) (lf 7114227784) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244303) (lf 138001461477438) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 112159246434380) (lf 104457765650458) (lf 47832447049751)) (node (lf 864796144299262110) (lf 837764092583657516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 127008828350631) (lf 1117018059967381604) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506491) (lf 5534689829625983565832) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 8486276976612030644248) (lf 114361558663204) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 7114129460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960495) (lf 1103509461450686476) (lf 7449960495) (lf 7449960495)) (node (lf 3391851) (lf 7453367386077380771848) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 981870486713761803) (lf 6272568606372032331796) (lf 188423)) (node (lf 1417261) (lf 11543167020) (lf 127557308973160) (lf 1417261)) (node (lf 12544308434414017740820) (lf 1117015860944044086) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056413) (lf 1103489671851704356) (lf 2056413) (lf 2056413))) (node (node (lf 2214731785) (lf 102263909990454) (lf 114359275880470) (lf 2214731785)) (node (lf 3557187603) (lf 15435874376) (lf 3557187603) (lf 3557187603)) (node (lf 1153045214564942040) (lf 112157300277324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244315) (lf 1130525565012131902) (lf 3244315) (lf 3244315))) (node (node (lf 1261025489527685140) (lf 7114227723) (lf 999907975236206618) (lf 1261025489527685140)) (node (lf 140750441922744) (lf 8412634126500250615852) (lf 140750441922744) (lf 140750441922744)) (node (lf 8121032805) (lf 1130484879457419272) (lf 8121032805) (lf 8121032805)) (node (lf 3227975) (lf 74768938385416) (lf 3227975) (lf 3227975))) (node (node (lf 87046200935750735069642768) (lf 83569997938712) (lf 114361558679590) (lf 87046200935750735069642768)) (node (lf 58829174317131) (lf 123151745466420) (lf 58829174317131) (lf 58829174317131)) (node (lf 974965) (lf 1130514567077117972) (lf 974965) (lf 974965)) (node (lf 3252619) (lf 1044953869933412360) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 675616911664529420) (lf 548875)) (node (lf 15235113123) (lf 10469851164) (lf 7453340383171314171946) (lf 15235113123)) (node (lf 12249124496039062568972) (lf 102260219002934) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056371) (lf 1130514567211335702) (lf 2056371) (lf 2056371))) (node (node (lf 221195) (lf 13691347020) (lf 909808493555613716) (lf 221195)) (node (lf 792728653582860428) (lf 14630469684) (lf 1044953873959944260) (lf 792728653582860428)) (node (lf 1558297154224275482) (lf 8486484160886587736122) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 138002669289510) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 102260219002891) (lf 114361558548502) (lf 12013707411)) (node (lf 16644571321) (lf 15301640278) (lf 16644571321) (lf 16644571321)) (node (lf 107598678076773038304280644) (lf 123152416637012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 138002669584458) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 1035951068658057312) (lf 114361020842016) (lf 50031738724379)) (node (lf 14161633475) (lf 1026915280154820652) (lf 14161633475) (lf 14161633475)) (node (lf 13355929156955920744490) (lf 1130514566271811592) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3490133) (lf 6494001586253917896712) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 83572212269080) (lf 891789696731185164) (lf 1597579)) (node (lf 1368103) (lf 1008892084880850972) (lf 8560172052492199690288) (lf 1368103)) (node (lf 130305886822541) (lf 123151745351734) (lf 130305886822541) (lf 130305886822541)) (node (lf 974951) (lf 16846028826) (lf 974951) (lf 974951))) (node (node (lf 112710479093893) (lf 94561624227851) (lf 936845489448812564) (lf 112710479093893)) (node (lf 11879702699) (lf 868406) (lf 1071978771601277022) (lf 11879702699)) (node (lf 53332690034775) (lf 8265123235300205346880) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 1130507971886301232) (lf 3227913) (lf 3227913))) (node (node (lf 702645114753925252) (lf 981890277923356683) (lf 936859783234404374) (lf 702645114753925252)) (node (lf 1564735) (lf 15435907174) (lf 1564735) (lf 1564735)) (node (lf 56631493189671) (lf 136347495776342) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391797) (lf 5460866824533992112136) (lf 3391797) (lf 3391797))) (node (node (lf 1279039888305586188) (lf 102264782405656) (lf 114362497417248) (lf 1279039888305586188)) (node (lf 1026932878448541828) (lf 918839882200645684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 747674511809495052) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 972874285662470152) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 774704907143184412) (lf 8560081960708442816524) (lf 9463472261)) (node (lf 58827831894059) (lf 1116978477548601372) (lf 1071961177267748926) (lf 58827831894059)) (node (lf 15034097808) (lf 123151745466422) (lf 15034097808) (lf 15034097808)) (node (lf 141303956054201) (lf 16443375648) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302673) (lf 112159514787892) (lf 936859783100186644) (lf 1302673)) (node (lf 106114751783085) (lf 12885606464) (lf 106114751783085) (lf 106114751783085)) (node (lf 23623114846) (lf 1117018059967332424) (lf 23623114846) (lf 23623114846)) (node (lf 3195157) (lf 138002266783818) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 1008918473160097803) (lf 101166210138138) (lf 84023517546408279781031942)) (node (lf 105565935485086) (lf 1035922479140749356) (lf 105565935485086) (lf 105565935485086)) (node (lf 135805189808295) (lf 16845283360) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309887) (lf 7231790284410349322248) (lf 3309887) (lf 3309887))) (node (node (lf 6375596055) (lf 83569997676568) (lf 972886382169604132) (lf 6375596055)) (node (lf 13356253318) (lf 1008918473160097844) (lf 13356253318) (lf 13356253318)) (node (lf 16040902830) (lf 137998641659924) (lf 16040902830) (lf 16040902830)) (node (lf 3539307) (lf 8560172030501967134728) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 11543085063) (lf 972859992816402452) (lf 1237127)) (node (lf 59926403964965) (lf 112161729380396) (lf 1044957171689521246) (lf 59926403964965)) (node (lf 52232641372183) (lf 136347495776310) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 134704134389796) (lf 2007277) (lf 2007277))) (node (node (lf 11879456909) (lf 9060384822) (lf 936838892513165334) (lf 11879456909)) (node (lf 12550824099) (lf 13690912844) (lf 12550824099) (lf 12550824099)) (node (lf 1859683) (lf 9150566957436944203852) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 1103490773510832196) (lf 3375389) (lf 3375389))) (node (node (lf 119307280507029) (lf 119856096297046) (lf 747687700647411744) (lf 119307280507029)) (node (lf 4765294659) (lf 1035922479140995116) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093924) (lf 134699301470216) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408201) (lf 114358336307208) (lf 3408201) (lf 3408201))) (node (node (lf 87046201075363972785569808) (lf 83569997955096) (lf 1071957877524906022) (lf 87046201075363972785569808)) (node (lf 58829979607107) (lf 136347495612468) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 1130525562193559572) (lf 974931) (lf 974931)) (node (lf 3449251) (lf 666609712409772044) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943604235) (lf 747674506507796492) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 85765531271196) (lf 891813893100847152) (lf 55528894275589)) (node (lf 130306155323595) (lf 1035930175722176566) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224480056518695862450) (lf 1130534358420930582) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1400971) (lf 15033491552) (lf 1044916484389994516) (lf 1400971)) (node (lf 1062946280693858444) (lf 868404) (lf 999917877820375110) (lf 1062946280693858444)) (node (lf 122610245066955) (lf 8043699256020504772672) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 1130534359494672422) (lf 3227907) (lf 3227907))) (node (node (lf 945853788350218387) (lf 981886979388424203) (lf 1071957876451164182) (lf 945853788350218387)) (node (lf 34638576115739) (lf 123159932829786) (lf 34638576115739) (lf 34638576115739)) (node (lf 128108474425541) (lf 126450951569492) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244331) (lf 16443441360) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044043) (lf 108863999754272) (lf 85232590831888008332066826)) (node (lf 42336097181763) (lf 102258474139700) (lf 42336097181763) (lf 42336097181763)) (node (lf 7315742797) (lf 138003205914632) (lf 7315742797) (lf 7315742797)) (node (lf 3424599) (lf 7453232278088559411208) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 83568521052171) (lf 1071933684510359564) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 7084387479601361141788) (lf 118761215885360) (lf 10846928735012479320070)) (node (lf 8707854109071898083468) (lf 1026932871938015286) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798647) (lf 137999715434528) (lf 7986798647) (lf 7986798647))) (node (node (lf 7526974222789667537028) (lf 94567328809004) (lf 114361558532116) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 112162668904506) (lf 11745452199) (lf 11745452199)) (node (lf 6510338079) (lf 9150566950839874437184) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 1130514568956166192) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 112159246352456) (lf 1044949472826425366) (lf 85771907383428)) (node (lf 4362592311) (lf 918828887084269612) (lf 4362592311) (lf 4362592311)) (node (lf 108203214782563847118798886) (lf 1026940568922259546) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 6493884492663606050824) (lf 3522869) (lf 3522869))) (node (node (lf 14765236364) (lf 10201251864) (lf 14497218592) (lf 14765236364)) (node (lf 1630279) (lf 1008911876090232884) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 138001058463756) (lf 7449960495) (lf 7449960495)) (node (lf 3391845) (lf 114361558433800) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 837755296490422283) (lf 8191210129628363997196) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8486484144393913319452) (lf 999906881764573252) (lf 90068884532267569981440010)) (node (lf 5704933443) (lf 136347495612470) (lf 5704933443) (lf 5704933443)) (node (lf 9445854497302812229816) (lf 134705744511008) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302663) (lf 5771788299) (lf 1044953870738718740) (lf 1302663)) (node (lf 97318457409680) (lf 126456722931776) (lf 97318457409680) (lf 97318457409680)) (node (lf 123710025212121) (lf 981896874993287244) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 138003608961118) (lf 3211543) (lf 3211543))) (node (node (lf 83573018345606) (lf 9060401236) (lf 114361020842010) (lf 83573018345606)) (node (lf 175926223028272) (lf 8043618180232095678508) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076843046387410583718) (lf 138000521404464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440961) (lf 8191020976244990836744) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 1008889885857595416) (lf 999917875538673700) (lf 14966841503)) (node (lf 57729259987013) (lf 1117004865827602484) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976881) (lf 1103478675661520916) (lf 7449976881) (lf 7449976881)) (node (lf 3441009) (lf 8191246156226359771144) (lf 3441009) (lf 3441009)))) (node (node (node (lf 40133852209157) (lf 425995) (lf 765693303332225044) (lf 40133852209157)) (node (lf 11068532859376786292748) (lf 123156845821996) (lf 118761216000062) (lf 11068532859376786292748)) (node (lf 136904298930329) (lf 864793388808405050) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986864223) (lf 1130534359360454692) (lf 7986864223) (lf 7986864223))) (node (node (lf 14027202705) (lf 5771804683) (lf 7231871356900223533078) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 126457528238156) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6913024067) (lf 9150611993433217990732) (lf 6913024067) (lf 6913024067)) (node (lf 3522845) (lf 1130525565414785092) (lf 3522845) (lf 3522845))) (node (node (lf 101715094446217) (lf 125353386082390) (lf 118758261948448) (lf 101715094446217)) (node (lf 5570617411) (lf 1035922479141011500) (lf 5570617411) (lf 5570617411)) (node (lf 16644907238) (lf 1130494775062216712) (lf 16644907238) (lf 16644907238)) (node (lf 3195211) (lf 882780298318970888) (lf 3195211) (lf 3195211))) (node (node (lf 3422855203) (lf 8486511163792654336024) (lf 8560172046994641551398) (lf 3422855203)) (node (lf 99740291233317385788735498) (lf 119853881704500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 137998775828502) (lf 679987) (lf 679987)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 7305577262904345001996) (lf 155653)) (node (lf 11208532131) (lf 10469572636) (lf 999913477626380326) (lf 11208532131)) (node (lf 981896882577490058) (lf 1035953265466703924) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007219) (lf 1130500273559961622) (lf 2007219) (lf 2007219))) (node (node (lf 9740205143287027277830) (lf 12483387450) (lf 999880487445151764) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 442420) (lf 972886384317087812) (lf 95119232770189)) (node (lf 136354476007576) (lf 9150449853951027707962) (lf 136354476007576) (lf 136354476007576)) (node (lf 210014640652350) (lf 138001058676774) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5570207763) (lf 126452897726518) (lf 828759098526138390) (lf 5570207763)) (node (lf 65425170161687) (lf 15033172052) (lf 65425170161687) (lf 65425170161687)) (node (lf 15369789603) (lf 7114244180) (lf 15369789603) (lf 15369789603)) (node (lf 3178789) (lf 134704134668358) (lf 3178789) (lf 3178789))) (node (node (lf 972861642219094152) (lf 1008926169741606923) (lf 891803990382395424) (lf 972861642219094152)) (node (lf 13356277955) (lf 8486484153190006341676) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801099) (lf 138001058430984) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375437) (lf 999873890375434248) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597573) (lf 702645113813434392) (lf 909804095509053452) (lf 1597573)) (node (lf 125905692565637) (lf 85769020932124) (lf 1071957878195994672) (lf 125905692565637)) (node (lf 130305886871693) (lf 105558753935414) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 138000520839194) (lf 2040053) (lf 2040053))) (node (node (lf 80999653353768227677749252) (lf 15436177510) (lf 828753600833699860) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 13690830902) (lf 122060287901790) (lf 7449485359)) (node (lf 15101305051) (lf 981890277923520576) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 1130511270018580522) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 102261695397899) (lf 972885281718435862) (lf 46732801155093)) (node (lf 1414164371814563866) (lf 125359358771296) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003056068993060733092) (lf 1117012562409111638) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 134705745428584) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236557) (lf 8043483061248158040088) (lf 130854232637472) (lf 18143888236557)) (node (lf 55531042054213) (lf 5771804724) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693645) (lf 1130534357481406472) (lf 7315693645) (lf 7315693645)) (node (lf 3473755) (lf 7305676339897124077576) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 981868290979348504) (lf 7231871351402665394188) (lf 4630585349)) (node (lf 127005338427555) (lf 864776895999770652) (lf 8781650074967428808752) (lf 127005338427555)) (node (lf 7449731143) (lf 119852807913526) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 138001460477984) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385041) (lf 1008900880973791243) (lf 972885281584218132) (lf 385041)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (node (lf 123710025195679) (lf 1035933474525855808) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326221) (lf 1103509463866605616) (lf 3326221) (lf 3326221))) (node (node (lf 30238650343447) (lf 112159246417996) (lf 91262015504410) (lf 30238650343447)) (node (lf 96111964126363120197550110) (lf 1026915279751774252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805324288199) (lf 9150612004428334268512) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391803) (lf 936825697433911304) (lf 3391803) (lf 3391803))) (node (node (lf 2214846487) (lf 10201415704) (lf 828759099465662500) (lf 2214846487)) (node (lf 56630151028807) (lf 119852807815220) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960551) (lf 1130514566540247052) (lf 7449960551) (lf 7449960551)) (node (lf 3359079) (lf 7305766411889671651336) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221798021) (lf 85771235786780) (lf 1044949472155336716) (lf 13221798021)) (node (lf 837765199746654346) (lf 1035913683316555804) (lf 999907981276201030) (lf 837765199746654346)) (node (lf 119860928987282) (lf 1117012562409111606) (lf 119860928987282) (lf 119860928987282)) (node (lf 25502318700) (lf 1130500274499485732) (lf 25502318700) (lf 25502318700))) (node (node (lf 1140957193) (lf 125351036878859) (lf 101165136347158) (lf 1140957193)) (node (lf 3691421747) (lf 704584) (lf 3691421747) (lf 3691421747)) (node (lf 123709890961617) (lf 981896874993303628) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408153) (lf 1130514569895690302) (lf 3408153) (lf 3408153))) (node (node (lf 13745439023113) (lf 125351037141003) (lf 114362363183130) (lf 13745439023113)) (node (lf 141300197695665) (lf 94565114118188) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273498697) (lf 138004682154094) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359043) (lf 936831194992132104) (lf 3359043) (lf 3359043))) (node (node (lf 35736342700049) (lf 8043699234030272217112) (lf 882806693175001126) (lf 35736342700049)) (node (lf 1477237857281687560) (lf 7114227764) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 202317522370608) (lf 1130511268542185492) (lf 202317522370608) (lf 202317522370608)) (node (lf 3391859) (lf 999913475613114376) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548871) (lf 3359103) (lf 8191020978444014092300) (lf 548871)) (node (lf 12013854883) (lf 123155772080156) (lf 1044953871946678310) (lf 12013854883)) (node (lf 42336231399437) (lf 864793387331960886) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 1130511268676403222) (lf 2023603) (lf 2023603))) (node (node (lf 83572078723204) (lf 1138760) (lf 855765297221861396) (lf 83572078723204)) (node (lf 130304007577765) (lf 13690830900) (lf 999913479639646276) (lf 130304007577765)) (node (lf 52232909840411) (lf 1026922976333430842) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 1130512369261789222) (lf 17249018049) (lf 17249018049))) (node (node (lf 3422773267) (lf 864793387331960843) (lf 855785094336987158) (lf 3422773267)) (node (lf 11437512780695877238806) (lf 16643981396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 57731139264581) (lf 1035947767908483156) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162407) (lf 1103509465343000646) (lf 3162407) (lf 3162407))) (node (node (lf 972878684850651272) (lf 1117012562409111559) (lf 101166881308704) (lf 972878684850651272)) (node (lf 13624729795) (lf 8486511174787770613804) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164705535475786) (lf 1103490769484300296) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391829) (lf 972867688592605192) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597575) (lf 10200743947) (lf 792710503452639244) (lf 1597575)) (node (lf 125355399856260) (lf 85767544553500) (lf 936856486444302384) (lf 125355399856260)) (node (lf 121510062301325) (lf 1035933474257109046) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147495) (lf 134703462531098) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479126669) (lf 16643981323) (lf 972868788909555732) (lf 112710479126669)) (node (lf 4228243495) (lf 15033172022) (lf 1071978771064406110) (lf 4228243495)) (node (lf 15101304989) (lf 1026926274868330560) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 1130525563669954602) (lf 3383707) (lf 3383707))) (node (node (lf 83418980732527781374738436) (lf 105558753935371) (lf 972886381230080022) (lf 83418980732527781374738436)) (node (lf 137451705688242) (lf 126459138850916) (lf 137451705688242) (lf 137451705688242)) (node (lf 61029942616135) (lf 125351439925334) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260721) (lf 1071984262515638376) (lf 3260721) (lf 3260721))) (node (node (lf 1279039888305635348) (lf 94568200896536) (lf 999906875724562464) (lf 1279039888305635348)) (node (lf 125907840311429) (lf 7113982004) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 137998104739852) (lf 15906676909) (lf 15906676909)) (node (lf 3375457) (lf 7305703361494888349704) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 10469212171) (lf 7231916387398939181068) (lf 2483200005)) (node (lf 126455515504774) (lf 981870486714220572) (lf 118760007991358) (lf 126455515504774)) (node (lf 123159329734800) (lf 7114227766) (lf 123159329734800) (lf 123159329734800)) (node (lf 136905775325369) (lf 134703462531104) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81605370723245044590002182) (lf 105557411659787) (lf 972886381095862292) (lf 81605370723245044590002182)) (node (lf 3288702993) (lf 12885491776) (lf 3288702993) (lf 3288702993)) (node (lf 15034212510) (lf 136347495596104) (lf 15034212510) (lf 15034212510)) (node (lf 3260687) (lf 107764488511556) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 112155958018059) (lf 108856349032474) (lf 84022336846697872777953286)) (node (lf 105565935583406) (lf 864785690750533676) (lf 105565935583406) (lf 105565935583406)) (node (lf 135805726941383) (lf 1117019159479009382) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522875) (lf 666607513789169672) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 83566508015640) (lf 936853187104063524) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 136347495497780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 1130534357749841932) (lf 7449927759) (lf 7449927759)) (node (lf 3441003) (lf 936856483759947784) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 1008892084880637963) (lf 828744804740546580) (lf 319495)) (node (lf 26941055131685) (lf 102266124582956) (lf 130855843856494) (lf 26941055131685)) (node (lf 1531287650685190164) (lf 125351439925302) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105589) (lf 1130511269615927332) (lf 2105589) (lf 2105589))) (node (node (lf 3288473609) (lf 105557411676171) (lf 118757322391574) (lf 3288473609)) (node (lf 3959873587) (lf 868424) (lf 3959873587) (lf 3959873587)) (node (lf 1153045214564942032) (lf 1117004865827684428) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277083) (lf 1044939575007182910) (lf 3277083) (lf 3277083))) (node (node (lf 1261021641035644936) (lf 136348502523988) (lf 127557308317722) (lf 1261021641035644936)) (node (lf 140750441922736) (lf 918828889097732140) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047258185) (lf 1103464381204840456) (lf 7047258185) (lf 7047258185)) (node (lf 3260743) (lf 792708304429334536) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919820312) (lf 1116976278525345816) (lf 118759605190694) (lf 87046201075363972919820312)) (node (lf 50032947060803) (lf 125351037157428) (lf 50032947060803) (lf 50032947060803)) (node (lf 958563) (lf 114359142359060) (lf 958563) (lf 958563)) (node (lf 3375481) (lf 8560289124092278980616) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 7231799293808627335180) (lf 286739)) (node (lf 1351717) (lf 136349911810076) (lf 936853187506716714) (lf 1351717)) (node (lf 1495254455082844172) (lf 102260353220662) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1859795) (lf 138003206029334) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 1106004) (lf 114359141662740) (lf 352267)) (node (lf 1062946280693907620) (lf 15033172020) (lf 118761216065606) (lf 1062946280693907620)) (node (lf 1558297154224209946) (lf 981886980462428218) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3187075) (lf 1130525563401519142) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 102263910203450) (lf 118759605059606) (lf 14161191059)) (node (lf 16644513944) (lf 15435874390) (lf 16644513944) (lf 16644513944)) (node (lf 107598678076773038304280612) (lf 1117015860944044116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 1130525565817438282) (lf 3309863) (lf 3309863))) (node (node (lf 50031738740763) (lf 123154362876000) (lf 1044931877552914464) (lf 50031738740763)) (node (lf 15235375299) (lf 9150611975841031946284) (lf 15235375299) (lf 15235375299)) (node (lf 1941613) (lf 134704134160392) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 828753600028393480) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 837753097467133963) (lf 114358604791820) (lf 1335443)) (node (lf 30239724199971) (lf 1026906483658768412) (lf 936857585955946544) (lf 30239724199971)) (node (lf 8707854109071898132676) (lf 112155823800374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974935) (lf 16846094362) (lf 974935) (lf 974935))) (node (node (lf 112711552835717) (lf 94567328563244) (lf 855785094202769428) (lf 112711552835717)) (node (lf 11879702695) (lf 16643981366) (lf 11879702695) (lf 11879702695)) (node (lf 6510338139) (lf 8412697187890150195264) (lf 6510338139) (lf 6510338139)) (node (lf 3260681) (lf 1103489672657010736) (lf 3260681) (lf 3260681))) (node (node (lf 702645114753925252) (lf 1008911876090232843) (lf 972888580253368342) (lf 702645114753925252)) (node (lf 35738356244535) (lf 136354877866086) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 8486511200076538052698) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424565) (lf 630578716367486984) (lf 3424565) (lf 3424565))) (node (node (lf 121506572181645) (lf 10201137176) (lf 118760543928352) (lf 121506572181645)) (node (lf 125357547602052) (lf 105558753935412) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960551) (lf 1130494775330652172) (lf 7449960551) (lf 7449960551)) (node (lf 3514795) (lf 855785093397463048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 85765396856843) (lf 891813890684928012) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1035913683047989276) (lf 891820490707484740) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 125351037157430) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 16846028832) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433745) (lf 9060384820) (lf 118761215655956) (lf 1433745)) (node (lf 106114751766673) (lf 119859653066816) (lf 106114751766673) (lf 106114751766673)) (node (lf 193520556818464) (lf 126450951569480) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227925) (lf 13960151157) (lf 3227925) (lf 3227925))) (node (node (lf 87421443301523) (lf 1026932874287022156) (lf 114360349671450) (lf 87421443301523)) (node (lf 105015844126878) (lf 94565113970732) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870068535266394310) (lf 137999716098084) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 7305577260705321746440) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 1116976278525083672) (lf 936859784173928484) (lf 6375858207)) (node (lf 126457193447558) (lf 1026932871938015284) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958062) (lf 1103472078591655956) (lf 1958062) (lf 1958062)) (node (lf 3285391) (lf 7453376393276635529224) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 11543085067) (lf 8191029990041315360788) (lf 1368199)) (node (lf 26941055082509) (lf 11543412780) (lf 8191237178713918963774) (lf 26941055082509)) (node (lf 12618104422856248672326) (lf 864793387868880954) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007261) (lf 134704671260708) (lf 2007261) (lf 2007261))) (node (node (lf 14026940557) (lf 5637586955) (lf 972867689532129302) (lf 14026940557)) (node (lf 12550824083) (lf 119860458373196) (lf 12550824083) (lf 12550824083)) (node (lf 6913040483) (lf 1008918473831350348) (lf 6913040483) (lf 6913040483)) (node (lf 3440925) (lf 134704134651972) (lf 3440925) (lf 3440925))) (node (node (lf 101715094462601) (lf 123154362794070) (lf 792723697592205344) (lf 101715094462601)) (node (lf 5033730115) (lf 94565114216492) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093924) (lf 137997836353544) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424585) (lf 747672307484590088) (lf 3424585) (lf 3424585))) (node (node (lf 1335331) (lf 8265123213309972791320) (lf 936856485773213734) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1008926169741606964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 1103509461987557396) (lf 974899) (lf 974899)) (node (lf 3473785) (lf 666609712812425228) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 1105931) (lf 765688905285713932) (lf 1106053)) (node (lf 10773132750418740527108) (lf 864776894657495068) (lf 114361558761520) (lf 10773132750418740527108)) (node (lf 114912724082829) (lf 102261695397942) (lf 114912724082829) (lf 114912724082829)) (node (lf 991349) (lf 16844587034) (lf 991349) (lf 991349))) (node (node (lf 1663115) (lf 15033524320) (lf 1071938082556870676) (lf 1663115)) (node (lf 1433647) (lf 16643981364) (lf 1044953874094161990) (lf 1433647)) (node (lf 9224371956933029675210) (lf 8265060184905422045248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 1103478677137915946) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 981886982677020730) (lf 972881983183503382) (lf 1220629)) (node (lf 34638576050203) (lf 125358956118106) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307766132933) (lf 136347495776340) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309867) (lf 138003609157726) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897477251082) (lf 125351439925259) (lf 13960151072) (lf 85232590957989897477251082)) (node (lf 46734143692867) (lf 105557411676212) (lf 46734143692867) (lf 46734143692867)) (node (lf 7315742765) (lf 1103503963624030216) (lf 7315742765) (lf 7315742765)) (node (lf 3490135) (lf 936839991085285384) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 83572212531224) (lf 6125057699778824273932) (lf 1089541)) (node (lf 10847144907794593103878) (lf 7527109337371195686940) (lf 1044949474571255856) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 1035940071326974006) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 137999849668640) (lf 7986667575) (lf 7986667575))) (node (node (lf 7527046280383705464964) (lf 94567060389932) (lf 999900282278887444) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 12482936890) (lf 12819226795) (lf 12819226795)) (node (lf 6376087639) (lf 8412724209487914467392) (lf 6376087639) (lf 6376087639)) (node (lf 3195149) (lf 134704134488112) (lf 3195149) (lf 3195149))) (node (node (lf 85772108734596) (lf 119852807815179) (lf 999917874599149590) (lf 85772108734596)) (node (lf 4362592303) (lf 94563637559340) (lf 4362592303) (lf 4362592303)) (node (lf 128108608643271) (lf 9150612001129799385178) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359031) (lf 828739306377019400) (lf 3359031) (lf 3359031))) (node (node (lf 120956816359564) (lf 119856968712216) (lf 127557308317728) (lf 120956816359564)) (node (lf 43435608825923) (lf 105560230330420) (lf 43435608825923) (lf 43435608825923)) (node (lf 909415) (lf 1130507969470382092) (lf 909415) (lf 909415)) (node (lf 3424613) (lf 118759604944904) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074117765) (lf 864776894657298443) (lf 936856484028383244) (lf 11074117765)) (node (lf 102816082665643) (lf 981870487788011548) (lf 1044942878038360132) (lf 102816082665643)) (node (lf 5704933395) (lf 1008926169741606966) (lf 5704933395) (lf 5704933395)) (node (lf 9187586568371679461560) (lf 138004682096672) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1433735) (lf 9328836660) (lf 8560289130689348747284) (lf 1433735)) (node (lf 864788446912544912) (lf 12885770304) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025212113) (lf 1008918473160163404) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 134705745166440) (lf 3227927) (lf 3227927))) (node (node (lf 86871620378758) (lf 5772050443) (lf 104465953177626) (lf 86871620378758)) (node (lf 175926223028256) (lf 864785692227010604) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266164902) (lf 138001460928574) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 8559955857719852957704) (lf 3473729) (lf 3473729))) (node (node (lf 122058542669974) (lf 1035911484024471576) (lf 828755801064947750) (lf 122058542669974)) (node (lf 40136939708425) (lf 119852807913524) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944113) (lf 1130500273425743892) (lf 7449944113) (lf 7449944113)) (node (lf 3457393) (lf 8560181037701221892104) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40133852274697) (lf 1138740) (lf 101165002080276) (lf 40133852274697)) (node (lf 11068532857727317475340) (lf 125355869110316) (lf 999913479236993086) (lf 11068532857727317475340)) (node (lf 16644833497) (lf 8043645209526441345082) (lf 16644833497) (lf 16644833497)) (node (lf 7986864191) (lf 1130496976098770982) (lf 7986864191) (lf 7986864191))) (node (node (lf 936845489248239752) (lf 9328836662) (lf 936839992024809494) (lf 936845489248239752)) (node (lf 1387172460461588500) (lf 13691076684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181459523) (lf 1035940071595622476) (lf 7181459523) (lf 7181459523)) (node (lf 3178785) (lf 1103509465208782916) (lf 3178785) (lf 3178785))) (node (node (lf 119307280490633) (lf 125351037157387) (lf 1044925280483049504) (lf 119307280490633)) (node (lf 6644359235) (lf 94565114232876) (lf 6644359235) (lf 6644359235)) (node (lf 16644907236) (lf 1130496974085505032) (lf 16644907236) (lf 16644907236)) (node (lf 3244363) (lf 891787497707929608) (lf 3244363) (lf 3244363))) (node (node (lf 6644080675) (lf 94568469331996) (lf 936857585284857894) (lf 6644080675)) (node (lf 120410282221763) (lf 1117012562409111604) (lf 120410282221763) (lf 120410282221763)) (node (lf 13651122103079349665842) (lf 137998775877654) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3219847) (lf 6493920523659648335884) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 7453151215494289850380) (lf 286725)) (node (lf 11476967587) (lf 10469670940) (lf 1044949473900167206) (lf 11476967587)) (node (lf 119860392116362) (lf 125351439925300) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056439) (lf 138001058545686) (lf 2056439) (lf 2056439))) (node (node (lf 684626317392527492) (lf 12885426187) (lf 1071938082556821524) (lf 684626317392527492)) (node (lf 130303739125925) (lf 12482723892) (lf 936859786321412164) (lf 130303739125925)) (node (lf 1794139) (lf 8043699252721969889338) (lf 1794139) (lf 1794139)) (node (lf 210014640521278) (lf 1130507971215212582) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1812127763) (lf 7113981963) (lf 7231916392896497319958) (lf 1812127763)) (node (lf 65424633159703) (lf 15301640276) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504007363) (lf 136347495612500) (lf 15504007363) (lf 15504007363)) (node (lf 3195173) (lf 138002669551686) (lf 3195173) (lf 3195173))) (node (node (lf 972878684850667668) (lf 1026940568519524363) (lf 114360349671456) (lf 972878684850667668)) (node (lf 13624713411) (lf 981879283881033772) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801067) (lf 1130507969201946632) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457357) (lf 1044909887320227848) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138823) (lf 702645106632753163) (lf 118756651253772) (lf 1138823)) (node (lf 94569074278532) (lf 1116978477548339228) (lf 7453340386469849055280) (lf 94569074278532)) (node (lf 121510062301381) (lf 105558888153142) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007269) (lf 16845832218) (lf 2007269) (lf 2007269))) (node (node (lf 81000833945388945089052676) (lf 868363) (lf 7231871355800711905300) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 688182) (lf 127557846040680) (lf 3154468903)) (node (lf 14832853197) (lf 105560230494272) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 1130512369530224682) (lf 3416479) (lf 3416479))) (node (node (lf 46732801187861) (lf 102263910383674) (lf 8191237156723686408214) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 126458870415456) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074083391570215076) (lf 1026943867054456918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178801) (lf 138004682965102) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 8486204919017992585240) (lf 891820483057057824) (lf 15944730714125)) (node (lf 55531042086981) (lf 119852807667764) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693613) (lf 1103463281961631756) (lf 7315693613) (lf 7315693613)) (node (lf 3490139) (lf 7453250292487068925960) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 1026904286984699928) (lf 7453232280287582666764) (lf 1409392645)) (node (lf 95668720124038) (lf 8043645193033766928412) (lf 882809992917844030) (lf 95668720124038)) (node (lf 7449862223) (lf 123151745450038) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 134703328296992) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 647185) (lf 3624304651) (lf 8191237155624174780436) (lf 647185)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034212570) (lf 1116998268758081600) (lf 15034212570) (lf 15034212570)) (node (lf 3162383) (lf 1130531061630828592) (lf 3162383) (lf 3162383))) (node (node (lf 47830836387863) (lf 112155823800331) (lf 93461307195418) (lf 47830836387863)) (node (lf 106115691405487) (lf 94565113954348) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108608413863) (lf 1035951066711900256) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440955) (lf 972854494452875272) (lf 3440955) (lf 3440955))) (node (node (lf 4228128799) (lf 136349643374616) (lf 7231916400593078714404) (lf 4228128799)) (node (lf 56630687899719) (lf 123151745351732) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 138002669076492) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424615) (lf 936853185225015304) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1105927) (lf 85770967367708) (lf 999917873928060940) (lf 1105927)) (node (lf 837764100167843978) (lf 1116978477548781596) (lf 14497218744) (lf 837764100167843978)) (node (lf 1531287650685304900) (lf 1035951066443415606) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105595) (lf 138001058660388) (lf 2105595) (lf 2105595))) (node (node (lf 2214731789) (lf 126452897726516) (lf 882787994900365334) (lf 2214731789)) (node (lf 3959857203) (lf 15033172040) (lf 3959857203) (lf 3959857203)) (node (lf 141302345441489) (lf 1008918473160179788) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162395) (lf 138002669486142) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 126452897726548) (lf 114362497417242) (lf 18143619768329)) (node (lf 106115624272048) (lf 918828887621337132) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121032807) (lf 1130480481410842632) (lf 8121032807) (lf 8121032807)) (node (lf 3162439) (lf 972859992011096072) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293657) (lf 981868287690965016) (lf 891813892429758502) (lf 53330676293657)) (node (lf 1663051) (lf 136347495596084) (lf 1663051) (lf 1663051)) (node (lf 202317522337840) (lf 1103490770289606676) (lf 202317522337840) (lf 202317522337840)) (node (lf 3424627) (lf 1044949471886901256) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 8559955859918876213260) (lf 155659)) (node (lf 15235080355) (lf 125354795368476) (lf 8560289140584953397286) (lf 15235080355)) (node (lf 1495254455082893380) (lf 102259413696566) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2056419) (lf 1103490770423824406) (lf 2056419) (lf 2056419))) (node (node (lf 83572548509830) (lf 13690830855) (lf 882786895388737556) (lf 83572548509830)) (node (lf 130304007577741) (lf 688180) (lf 1044949475913433156) (lf 130304007577741)) (node (lf 50033349713947) (lf 1035930175722389562) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 1130514568285077542) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570256915) (lf 102259413696523) (lf 882806692101259286) (lf 5570256915)) (node (lf 136902151184537) (lf 14630469718) (lf 136902151184537) (lf 136902151184537)) (node (lf 59930162520133) (lf 119853881704532) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211559) (lf 1130531063107223622) (lf 3211559) (lf 3211559))) (node (node (lf 32437539397651) (lf 1117012562409111563) (lf 882802288551657504) (lf 32437539397651)) (node (lf 14161600707) (lf 1008900881645305900) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535475754) (lf 1130512367248523272) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424597) (lf 8560027915313891016712) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 10201686040) (lf 101164465258508) (lf 1204363)) (node (lf 1026915284114751620) (lf 85767678771228) (lf 972885283463266352) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 105560230330422) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147479) (lf 138001997414426) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552868493) (lf 16644137080) (lf 8191120062033862934548) (lf 112711552868493)) (node (lf 7449468967) (lf 15301640246) (lf 1071984268622545000) (lf 7449468967)) (node (lf 14832738461) (lf 105560230510656) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 1103509463463952426) (lf 3178761) (lf 3178761))) (node (node (lf 86321931657363) (lf 105562176667712) (lf 8191246163922941165590) (lf 86321931657363)) (node (lf 137451705688234) (lf 15301689444) (lf 137451705688234) (lf 137451705688234)) (node (lf 61029942616103) (lf 1117018059967332438) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309873) (lf 1103512766159634536) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305635340) (lf 10200973336) (lf 1044942872669356064) (lf 1279039888305635340)) (node (lf 125358017388738) (lf 136347495350324) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906480301) (lf 137998104789004) (lf 15906480301) (lf 15906480301)) (node (lf 3408225) (lf 7453277314084833198088) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 10470121500) (lf 936845488911941644) (lf 4630683653)) (node (lf 1400875) (lf 1035913683047972892) (lf 999903583229689918) (lf 1400875)) (node (lf 14027423888) (lf 136347495596086) (lf 14027423888) (lf 14027423888)) (node (lf 141303956185305) (lf 138001997414432) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187979) (lf 4832264203) (lf 8191246162823429537812) (lf 1187979)) (node (lf 4362477585) (lf 112163071557696) (lf 4362477585) (lf 4362477585)) (node (lf 14967062686) (lf 1117012562409111624) (lf 14967062686) (lf 14967062686)) (node (lf 3293455) (lf 134703329247300) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 981896874993221643) (lf 14495776794) (lf 84023517438318590189256710)) (node (lf 105565935583390) (lf 94563771793452) (lf 105565935583390) (lf 105565935583390)) (node (lf 135805726941351) (lf 137998105485324) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244351) (lf 6124985639985762959368) (lf 3244351) (lf 3244351))) (node (node (lf 6375596059) (lf 1026904284635496472) (lf 936856485638996004) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 112155823800372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927727) (lf 1130485979774369812) (lf 7449927727) (lf 7449927727)) (node (lf 3457387) (lf 972885280778911752) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 85769020735495) (lf 7231799298206673846292) (lf 581639)) (node (lf 26941055131661) (lf 105564659515436) (lf 122060287705182) (lf 26941055131661)) (node (lf 52232641470487) (lf 1117018059967332406) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105581) (lf 1130512369127571492) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 9060286518) (lf 1044917583901622294) (lf 3288604689)) (node (lf 3691405347) (lf 16643981384) (lf 3691405347) (lf 3691405347)) (node (lf 1153045214564909264) (lf 8265123241897275113548) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293467) (lf 1103509464806129726) (lf 3293467) (lf 3293467))) (node (node (lf 84122774184073) (lf 119855827861590) (lf 130855843250202) (lf 84122774184073)) (node (lf 140750441873584) (lf 9150503889449974857772) (lf 140750441873584) (lf 140750441873584)) (node (lf 8121032777) (lf 1130485978969063432) (lf 8121032777) (lf 8121032777)) (node (lf 3293511) (lf 101164196773896) (lf 3293511) (lf 3293511))) (node (node (lf 87046201075363972919820304) (lf 981868287690981400) (lf 999900283486847014) (lf 87046201075363972919820304)) (node (lf 58829979623499) (lf 126450683002932) (lf 58829979623499) (lf 58829979623499)) (node (lf 958547) (lf 138002669142036) (lf 958547) (lf 958547)) (node (lf 3408249) (lf 8781695088973470040072) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 936831195260567564) (lf 548883)) (node (lf 29140078338083) (lf 8043555121041219354652) (lf 972885283060613162) (lf 29140078338083)) (node (lf 114912724082885) (lf 981886979388424246) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 1130525562327777302) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 688139) (lf 118757188173844) (lf 614411)) (node (lf 1062946280693907596) (lf 15301640244) (lf 1044949476047650886) (lf 1062946280693907596)) (node (lf 1558295504352788506) (lf 1035930175990972474) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 1103509463195516966) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 102260353220619) (lf 999900282413105174) (lf 12013723795)) (node (lf 136352328261784) (lf 868438) (lf 136352328261784) (lf 136352328261784)) (node (lf 107598678076771388835266596) (lf 125351439925332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162411) (lf 1103509465611436106) (lf 3162411) (lf 3162411))) (node (node (lf 50031738707987) (lf 123152416636939) (lf 104465953177632) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 1035922479409578028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893035) (lf 138002669043720) (lf 893035) (lf 893035)) (node (lf 3359063) (lf 7231871349203642138632) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 83571943997464) (lf 118756651302924) (lf 1597587)) (node (lf 56628540137507) (lf 1035913683047727132) (lf 972886382974910512) (lf 56628540137507)) (node (lf 8707854109071898132620) (lf 981896874993221686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974903) (lf 138003608223770) (lf 974903) (lf 974903))) (node (node (lf 112711552966797) (lf 837764092583575563) (lf 882806691967041556) (lf 112711552966797)) (node (lf 12819243183) (lf 105565599039546) (lf 12819243183) (lf 12819243183)) (node (lf 53332690001999) (lf 8486484164185122619456) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 1130511270421233712) (lf 3293449) (lf 3293449))) (node (node (lf 85772108734610) (lf 1035933476472012864) (lf 118761215672342) (lf 85772108734610)) (node (lf 35738356244527) (lf 16643981418) (lf 35738356244527) (lf 35738356244527)) (node (lf 65427854647335) (lf 1008926170412744794) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473717) (lf 630578716770140168) (lf 3473717) (lf 3473717))) (node (node (lf 10537304204) (lf 112160387203096) (lf 1044943972181000224) (lf 10537304204)) (node (lf 1026932878448541828) (lf 105558888153140) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909419) (lf 1130496974353940492) (lf 909419) (lf 909419)) (node (lf 3539297) (lf 882806691161735176) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074084997) (lf 85771235524636) (lf 114361558466572) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 85769021210652) (lf 114362364133444) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 126450683002934) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360920) (lf 16846094368) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302667) (lf 5637570571) (lf 999913476418420756) (lf 1302667)) (node (lf 864788446912544912) (lf 123158187999296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520556818464) (lf 1117019159478976584) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277077) (lf 16846028984) (lf 3277077) (lf 3277077))) (node (node (lf 711652314142883974) (lf 112157300195335) (lf 999890383049900058) (lf 711652314142883974)) (node (lf 1581121) (lf 1116987273641377836) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 137999850315814) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375425) (lf 936830095480487944) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 83568521297944) (lf 999913477492162596) (lf 12819095703)) (node (lf 15436669062) (lf 1035940071326974004) (lf 15436669062) (lf 15436669062)) (node (lf 16040902830) (lf 1130494775867523092) (lf 16040902830) (lf 16040902830)) (node (lf 3375473) (lf 936857583271591944) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 11543863340) (lf 8559964871516177481748) (lf 1630343)) (node (lf 59926672416805) (lf 11543429164) (lf 936857586895470654) (lf 59926672416805)) (node (lf 12618104422856248672278) (lf 7527136375461634375738) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1941725) (lf 1130525563267301412) (lf 1941725) (lf 1941725))) (node (node (lf 11879456905) (lf 9328820278) (lf 8560027923010472411158) (lf 11879456905)) (node (lf 1387172460461703204) (lf 123158993305676) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7181475939) (lf 9150593979034708475980) (lf 7181475939) (lf 7181475939)) (node (lf 3473693) (lf 138002669535300) (lf 3473693) (lf 3473693))) (node (node (lf 119307280507017) (lf 123151745466379) (lf 891802890870751264) (lf 119307280507017)) (node (lf 6644342851) (lf 1116987273641623596) (lf 6644342851) (lf 6644342851)) (node (lf 15638249700) (lf 1130493675550572552) (lf 15638249700) (lf 15638249700)) (node (lf 3457353) (lf 792708304429383688) (lf 3457353) (lf 3457353))) (node (node (lf 2617548835) (lf 8412697165899917639704) (lf 972885282792177702) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 1026940568519524404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 1130531059751780372) (lf 811091) (lf 811091)) (node (lf 3506553) (lf 6051198665889813790732) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 112159246352395) (lf 101164465209356) (lf 1138821)) (node (lf 10773348923200854310916) (lf 85767544537116) (lf 118759605272624) (lf 10773348923200854310916)) (node (lf 121509793849541) (lf 1116994970222805046) (lf 121509793849541) (lf 121509793849541)) (node (lf 958565) (lf 137999715434522) (lf 958565) (lf 958565))) (node (node (lf 1155085) (lf 15301927012) (lf 828752501322055700) (lf 1155085)) (node (lf 3288719403) (lf 12482723894) (lf 8781695123058330501190) (lf 3288719403)) (node (lf 1126021967399051474) (lf 8412634137495366893632) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260675) (lf 1130500274902138922) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122323) (lf 1026922976333217803) (lf 7305793441184017317910) (lf 46732801122323)) (node (lf 32439015923739) (lf 126458467762266) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474179749) (lf 1008926169741606998) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 134705745363048) (lf 3391789) (lf 3391789))) (node (node (lf 85232590957989897410068490) (lf 85772107743256) (lf 14497021984) (lf 85232590957989897410068490)) (node (lf 55531042021443) (lf 4832280628) (lf 55531042021443) (lf 55531042021443)) (node (lf 893029) (lf 1130525561388253192) (lf 893029) (lf 893029)) (node (lf 3359067) (lf 972868788104249352) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 83571944112152) (lf 6493992581253686394892) (lf 872488965)) (node (lf 10847144912192639614982) (lf 8043618171436002656284) (lf 1071971072335527984) (lf 10847144912192639614982)) (node (lf 6375989323) (lf 112157300195382) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 138000118136864) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046286980976582794) (lf 94563771711499) (lf 1071957876316946452) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 12482953274) (lf 16040452267) (lf 16040452267)) (node (lf 6376087631) (lf 8486511185782886891584) (lf 6376087631) (lf 6376087631)) (node (lf 3244301) (lf 138002669371440) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 123154362794056) (lf 1044953870872936470) (lf 1237015)) (node (lf 34638576148527) (lf 94563771777068) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608643239) (lf 1035947768177016922) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408183) (lf 7231754255613330292744) (lf 3408183) (lf 3408183))) (node (node (lf 120956816359564) (lf 123155503644696) (lf 122060286967840) (lf 120956816359564)) (node (lf 47833655337027) (lf 1116998268757737524) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449927759) (lf 1130511268005314572) (lf 7449927759) (lf 7449927759)) (node (lf 3457381) (lf 999900281473581064) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 85766739034123) (lf 972885281047347212) (lf 13221601413)) (node (lf 102815948431523) (lf 8486511165991677591580) (lf 909835988728627270) (lf 102815948431523)) (node (lf 6107619411) (lf 1026940568519524406) (lf 6107619411) (lf 6107619411)) (node (lf 9445854496202495295672) (lf 1130494776941264932) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1433759) (lf 119852807651339) (lf 82465519779862) (lf 1433759)) (node (lf 105564995960976) (lf 136352327729216) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025179345) (lf 1035940071327039564) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 138004682702958) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 9328836692) (lf 13960151066) (lf 86871553228934)) (node (lf 1441187619047604256) (lf 8043645201829859950636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870067985174806694) (lf 138002266234954) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506497) (lf 828744803935240200) (lf 3506497) (lf 3506497))) (node (node (lf 35736342732825) (lf 83569997692952) (lf 828759099599880230) (lf 35736342732825)) (node (lf 57729259986953) (lf 123151745450036) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726385) (lf 134702523645972) (lf 7315726385) (lf 7315726385)) (node (lf 3482023) (lf 936859782294880264) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9739988966106397196292) (lf 1105974) (lf 855765297221812244) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 126455380754476) (lf 999917877283504190) (lf 97318390292645)) (node (lf 15034163352) (lf 8412580091001303466042) (lf 15034163352) (lf 15034163352)) (node (lf 7986733119) (lf 1103478676869480486) (lf 7986733119) (lf 7986733119))) (node (node (lf 1204243) (lf 119852807667723) (lf 972868789043773462) (lf 1204243)) (node (lf 34638307680279) (lf 136353133035596) (lf 34638307680279) (lf 34638307680279)) (node (lf 7181459491) (lf 1117004865827848268) (lf 7181459491) (lf 7181459491)) (node (lf 3211553) (lf 1130531062973005892) (lf 3211553) (lf 3211553))) (node (node (lf 119309428007061) (lf 126452897726550) (lf 792724797103849504) (lf 119309428007061)) (node (lf 5570650179) (lf 1116987273641639980) (lf 5570650179) (lf 5570650179)) (node (lf 61030211084363) (lf 1103478674856214536) (lf 61030211084363) (lf 61030211084363)) (node (lf 3260747) (lf 909801896485847048) (lf 3260747) (lf 3260747))) (node (node (lf 2886000675) (lf 10469408796) (lf 972886382303821862) (lf 2886000675)) (node (lf 981896882577490058) (lf 1035951066443415604) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023669) (lf 1130493676490096662) (lf 2023669) (lf 2023669)) (node (lf 3375485) (lf 828743704692031500) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 936830095748923404) (lf 548869)) (node (lf 12013838499) (lf 10469687324) (lf 1071971071664439334) (lf 12013838499)) (node (lf 1679437) (lf 126450951569460) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 1130507970141470742) (lf 2023651) (lf 2023651))) (node (node (lf 684626317392527492) (lf 12886040640) (lf 765693303332274196) (lf 684626317392527492)) (node (lf 130303739125901) (lf 12885426228) (lf 972888583340376132) (lf 130303739125901)) (node (lf 52232909905995) (lf 918836585679126586) (lf 52232909905995) (lf 52232909905995)) (node (lf 210014103650366) (lf 1103489671985922086) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3422740499) (lf 136348502523958) (lf 936845489583030294) (lf 3422740499)) (node (lf 11437512784544503578662) (lf 15435874388) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007331) (lf 1008926169741606996) (lf 15504007331) (lf 15504007331)) (node (lf 3227941) (lf 134704671539270) (lf 3227941) (lf 3227941))) (node (node (lf 7969822186296669536392) (lf 119853881704459) (lf 1044926379994693664) (lf 7969822186296669536392)) (node (lf 14161584323) (lf 9150566939844758159404) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 1103489669972656136) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490125) (lf 6272631650169745866760) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204359) (lf 702645114081869848) (lf 747674506507845644) (lf 1204359)) (node (lf 125355869642914) (lf 837755296490635292) (lf 936853187909369904) (lf 125355869642914)) (node (lf 130306155323589) (lf 981890277923356726) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 138001460477978) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 1138794) (lf 7305658332095684329492) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 704566) (lf 130856380924014) (lf 4228243499)) (node (lf 14832853149) (lf 1116998268757901376) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 1130514568553513002) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122309) (lf 105562176553024) (lf 8560172038198548529174) (lf 46732801122309)) (node (lf 105015911276715) (lf 15033253984) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003074085041038983332) (lf 123152416637014) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211569) (lf 1103509466953613406) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 702645111867277336) (lf 114362363183136) (lf 18143888187405)) (node (lf 55531042021381) (lf 125351036895284) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315497005) (lf 1130484879725854732) (lf 7315497005) (lf 7315497005)) (node (lf 3539291) (lf 972870987127537672) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 1035911486239457304) (lf 8191102043237306908684) (lf 2483134469)) (node (lf 1035923583015338118) (lf 864776897476165660) (lf 891817192172601406) (lf 1035923583015338118)) (node (lf 123709085556881) (lf 125351037141046) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 138001863180320) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 385055) (lf 9328574516) (lf 8560172037099036901396) (lf 385055)) (node (lf 1450033) (lf 12483117114) (lf 1450033) (lf 1450033)) (node (lf 123160269373598) (lf 1117004865827602504) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211535) (lf 1130534360165761072) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 112159514853452) (lf 12348293146) (lf 47832447000599)) (node (lf 106115691405471) (lf 1116987273641361452) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526599) (lf 1117015860944126048) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473723) (lf 8190984947447971807240) (lf 3473723) (lf 3473723))) (node (node (lf 6375612447) (lf 8043555118842196099096) (lf 936845490522554404) (lf 6375612447)) (node (lf 56630687883331) (lf 125351037042740) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449960527) (lf 1130525561656688652) (lf 7449960527) (lf 7449960527)) (node (lf 3359083) (lf 972881982243979272) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 85767678558219) (lf 675621309711040532) (lf 73735)) (node (lf 837765199679471754) (lf 11543150636) (lf 122059750834270) (lf 837765199679471754)) (node (lf 1531287650685304852) (lf 123152416636982) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056429) (lf 1130507971080994852) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 102258474139659) (lf 891795194289324054) (lf 3288473613)) (node (lf 3557187619) (lf 15301640264) (lf 3557187619) (lf 3557187619)) (node (lf 1013431976714764496) (lf 1026932871938097228) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195163) (lf 138003206357054) (lf 3195163) (lf 3195163))) (node (node (lf 18143619751945) (lf 9060565076) (lf 118760543928346) (lf 18143619751945)) (node (lf 1153027620231119024) (lf 8265060173910305767468) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274569) (lf 1103463281693196296) (lf 7047274569) (lf 7047274569)) (node (lf 3211591) (lf 8559964864919107715080) (lf 3211591) (lf 3211591))) (node (node (lf 87045020344130017658339344) (lf 1035911484024717336) (lf 909828290939273254) (lf 87045020344130017658339344)) (node (lf 50033081294923) (lf 119852807929908) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317388120112) (lf 1130512368053829652) (lf 202317388120112) (lf 202317388120112)) (node (lf 3506547) (lf 999917873659625480) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 3408255) (lf 8781316788803793485836) (lf 286731)) (node (lf 12013887651) (lf 126454307012636) (lf 891813892698193962) (lf 12013887651)) (node (lf 1495254455082893324) (lf 918836583665713206) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2056403) (lf 1130512368188047382) (lf 2056403) (lf 2056403))) (node (node (lf 106507) (lf 13690830859) (lf 891794094777696276) (lf 106507)) (node (lf 130303739076749) (lf 704564) (lf 999917877686157380) (lf 130303739076749)) (node (lf 1558297154224275530) (lf 8265123232001670463546) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 141303889002688) (lf 134704134406182) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10134659219) (lf 918836583665713163) (lf 891813891356016662) (lf 10134659219)) (node (lf 12886417560) (lf 15033172054) (lf 12886417560) (lf 12886417560)) (node (lf 57731139018789) (lf 1117012562409111636) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 1130534361642156102) (lf 3227943) (lf 3227943))) (node (node (lf 50029725442067) (lf 1026943867054456843) (lf 891809487940616224) (lf 50029725442067)) (node (lf 15235342531) (lf 9150593961442522431532) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164705535279146) (lf 1103492968507588616) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3473749) (lf 6272640657369000624136) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335435) (lf 774702701744422923) (lf 855760899175350284) (lf 1335435)) (node (lf 125355869642884) (lf 981870486713974812) (lf 8191237171017337569328) (lf 125355869642884)) (node (lf 121509793800333) (lf 1116998268757737526) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 138002265882650) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 94567328546860) (lf 7231916391796985692180) (lf 95118293049477)) (node (lf 7449600047) (lf 15435874358) (lf 1044957173837004894) (lf 7449600047)) (node (lf 1826911) (lf 1116998268757917760) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1130534359763107882) (lf 3211529) (lf 3211529))) (node (node (lf 86321931657349) (lf 105558888153099) (lf 8560181045397803286550) (lf 86321931657349)) (node (lf 137451504287914) (lf 136354743648356) (lf 137451504287914) (lf 137451504287914)) (node (lf 57731273252903) (lf 126450951569494) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 1130534363923857512) (lf 3375413) (lf 3375413))) (node (node (lf 1279038238836817932) (lf 10200989720) (lf 909835981346619424) (lf 1279038238836817932)) (node (lf 112163408068740) (lf 864793387331960884) (lf 112163408068740) (lf 112163408068740)) (node (lf 130307430383788) (lf 1130493675819008012) (lf 130307430383788) (lf 130307430383788)) (node (lf 3440993) (lf 936845488643506184) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 774704900767711243) (lf 8191147079233580695564) (lf 4630814725)) (node (lf 58827831877675) (lf 85769021194268) (lf 1044939579503476798) (lf 58827831877675)) (node (lf 123159329734800) (lf 119852807929910) (lf 123159329734800) (lf 123159329734800)) (node (lf 141303956185273) (lf 138002265882656) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187975) (lf 112155286732811) (lf 8560181044298291658772) (lf 1187975)) (node (lf 11215908654132681342992) (lf 12885590080) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843297) (lf 1117015860944044104) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 138001998348358) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279848181766) (lf 981896878281670732) (lf 127550328406042) (lf 84023517546408279848181766)) (node (lf 864796144299262110) (lf 981879282806997036) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143297191) (lf 137998776573974) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277119) (lf 828743704423596040) (lf 3277119) (lf 3277119))) (node (node (lf 4228112407) (lf 1035911484024455192) (lf 8560172045895129923620) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 981896874993221684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958118) (lf 137998641610772) (lf 1958118) (lf 1958118)) (node (lf 3506539) (lf 8191237149027105013768) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122439) (lf 85769020735499) (lf 936831195797438484) (lf 1122439)) (node (lf 24741897609229) (lf 11543314476) (lf 130856380727406) (lf 24741897609229)) (node (lf 47834326425623) (lf 126450951569462) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105565) (lf 1130514568150859812) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 112155286749195) (lf 7231862349700968775702) (lf 9731940489)) (node (lf 3691405331) (lf 13690896460) (lf 3691405331) (lf 3691405331)) (node (lf 1153045214430691536) (lf 8486484170782192386124) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3326235) (lf 1130534361105285182) (lf 3326235) (lf 3326235))) (node (node (lf 101715094462613) (lf 119852807929867) (lf 1071978764487606298) (lf 101715094462613)) (node (lf 1597507) (lf 981879282807242796) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 137997836304392) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342663) (lf 909801896485797896) (lf 3342663) (lf 3342663))) (node (node (lf 87046201075363972919787536) (lf 1035911484024733720) (lf 1044936279760633894) (lf 87046201075363972919787536)) (node (lf 58829979639883) (lf 7114244148) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 138003206012948) (lf 974947) (lf 974947)) (node (lf 3424633) (lf 5534689831825006821388) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 972859992279531532) (lf 548899)) (node (lf 55528894341157) (lf 774704904928591900) (lf 855785096081817648) (lf 55528894341157)) (node (lf 121510062301387) (lf 1026922976333217846) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 1103509462121775126) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 1106006) (lf 999880487445200916) (lf 1155211)) (node (lf 1062944631225090188) (lf 15435874356) (lf 1071971073811923014) (lf 1062944631225090188)) (node (lf 12765570287405265141786) (lf 981890277923422272) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3219847) (lf 1130531060959739942) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 981886982408585274) (lf 1044936278686892054) (lf 14161207443)) (node (lf 1531963) (lf 16643981398) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304034852) (lf 1117018059967332436) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195179) (lf 1130534361910591562) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 1117015860944044039) (lf 107764488110112) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1116987273641803820) (lf 1613893) (lf 1613893)) (node (lf 7315742821) (lf 134704671031304) (lf 7315742821) (lf 7315742821)) (node (lf 3408215) (lf 7305658325498614562824) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597603) (lf 918817891967762443) (lf 999876089398689804) (lf 1597603)) (node (lf 56628540203047) (lf 85769020948508) (lf 936859784979234864) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 1008918473160097846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 138004682096666) (lf 7986798679) (lf 7986798679))) (node (node (lf 6346382602072256233604) (lf 864785690750451723) (lf 891813891221798932) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 12482838586) (lf 16040468655) (lf 16040468655)) (node (lf 6510338135) (lf 981890278997311552) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 1130512369932877872) (lf 3326217) (lf 3326217))) (node (node (lf 83572884127876) (lf 105560230330379) (lf 999913476552638486) (lf 83572884127876)) (node (lf 4362592315) (lf 94561624293420) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798918) (lf 9150593986731289870426) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506485) (lf 6124949611188743929864) (lf 3506485) (lf 3506485))) (node (node (lf 14765236372) (lf 10201235480) (lf 114362765885472) (lf 14765236372)) (node (lf 125358017388676) (lf 981890277923356724) (lf 125358017388676) (lf 125358017388676)) (node (lf 7449960527) (lf 1130500272888872972) (lf 7449960527) (lf 7449960527)) (node (lf 3375461) (lf 891813890416492552) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221568645) (lf 85765531074571) (lf 7453340366678639755276) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 8265123215508996046876) (lf 118760410644548) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 7114244150) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360888) (lf 138003608223776) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1433739) (lf 9328820276) (lf 1044949472692207636) (lf 1433739)) (node (lf 105564995961004) (lf 125357211287616) (lf 105564995961004) (lf 105564995961004)) (node (lf 23623114784) (lf 136347495776328) (lf 23623114784) (lf 23623114784)) (node (lf 3162391) (lf 16846094520) (lf 3162391) (lf 3162391))) (node (node (lf 711652314142883974) (lf 112157300195339) (lf 114360618139674) (lf 711652314142883974)) (node (lf 35738356162593) (lf 7084387488397454164012) (lf 35738356162593) (lf 35738356162593)) (node (lf 8781695141208057757862) (lf 138000118751274) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408193) (lf 972858892499451912) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 83568655515672) (lf 1044949473765949476) (lf 14966579351)) (node (lf 126457193447558) (lf 112157300195380) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040902830) (lf 1130496974890811412) (lf 16040902830) (lf 16040902830)) (node (lf 3408241) (lf 972886380290555912) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 1105972) (lf 747678904554307604) (lf 1122313)) (node (lf 11068532859376786292772) (lf 119858310889516) (lf 972886383914434622) (lf 11068532859376786292772)) (node (lf 12618104419007622332438) (lf 864793388674187322) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153058959936815324) (lf 1103509463061299236) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 14026940553) (lf 9060401206) (lf 828753600967917590) (lf 14026940553)) (node (lf 1387172460461703188) (lf 125358016593996) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181492323) (lf 1026932872340865100) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 134704671522884) (lf 3490077) (lf 3490077))) (node (node (lf 119309428007063) (lf 123154631229526) (lf 114360215437344) (lf 119309428007063)) (node (lf 5033746499) (lf 981879282807259180) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093924) (lf 1103473177297993736) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162443) (lf 101164196823048) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 981868288764755992) (lf 8191237165519779430438) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 1035947767908483124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 1130534358286712852) (lf 811059) (lf 811059)) (node (lf 3539321) (lf 6124985642184786214924) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 9060384779) (lf 855760899175301132) (lf 1204357)) (node (lf 10773348927598900822020) (lf 981870486713958428) (lf 999900284157935664) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 105557948629046) (lf 130305886871749) (lf 130305886871749)) (node (lf 958549) (lf 137999849668634) (lf 958549) (lf 958549))) (node (node (lf 42334217707533) (lf 15436144742) (lf 972867689397911572) (lf 42334217707533)) (node (lf 3288719399) (lf 12885426230) (lf 999913480042299466) (lf 3288719399)) (node (lf 1126021967399051466) (lf 8486421113790339317824) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3285391) (lf 138001058709546) (lf 3285391) (lf 3285391))) (node (node (lf 29139004497941) (lf 1035930177937129530) (lf 7453367393773962166294) (lf 29139004497941)) (node (lf 1414164371814629418) (lf 14630600794) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003074085041039229124) (lf 1026940568519524438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440941) (lf 134706148016238) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 702645108377616408) (lf 122058139484192) (lf 1286173)) (node (lf 46734412161093) (lf 112155286749236) (lf 46734412161093) (lf 46734412161093)) (node (lf 893005) (lf 1103509461182251016) (lf 893005) (lf 893005)) (node (lf 3391835) (lf 8560036922513145774088) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 83572212547608) (lf 936838891842076684) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 8412553052910864777244) (lf 999917876343980080) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 1117004865827602486) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 138000520839200) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980775231620) (lf 981879282806915079) (lf 7305793440084505690132) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (node (lf 6376087583) (lf 1008911876761583680) (lf 6376087583) (lf 6376087583)) (node (lf 3260685) (lf 138003206242352) (lf 3260685) (lf 3260685))) (node (node (lf 30238247673875) (lf 123151745351691) (lf 1071975468637208598) (lf 30238247673875)) (node (lf 4228341815) (lf 981879282806980652) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777095) (lf 1117012562409242714) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 7305541231908302716936) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 125354526933016) (lf 828753601907441700) (lf 1302559)) (node (lf 56629748359235) (lf 112155286896692) (lf 56629748359235) (lf 56629748359235)) (node (lf 909391) (lf 1103490769752735756) (lf 909391) (lf 909391)) (node (lf 3506533) (lf 1044936277747367944) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 918820090991050763) (lf 8560172032700990390284) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 1008892085552283676) (lf 114362498351174) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 1035947767908483126) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 1130496975964553252) (lf 2056411) (lf 2056411))) (node (node (lf 783713206245867654) (lf 119856096297012) (lf 882787994900316182) (lf 783713206245867654)) (node (lf 105564995944592) (lf 13690830920) (lf 105564995944592) (lf 105564995944592)) (node (lf 141302345490649) (lf 112157300260940) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293463) (lf 1130511271360757822) (lf 3293463) (lf 3293463))) (node (node (lf 1253401) (lf 119852807913483) (lf 891817184522125338) (lf 1253401)) (node (lf 106115691389105) (lf 864785693569187884) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 16846028917) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 7231799291609604079624) (lf 3522881) (lf 3522881))) (node (node (lf 53328528777241) (lf 8486340027006813945880) (lf 936845490656772134) (lf 53328528777241)) (node (lf 57729259970569) (lf 125351037141044) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317522370664) (lf 1130507970007253012) (lf 202317522370664) (lf 202317522370664)) (node (lf 3506545) (lf 972888579313844232) (lf 3506545) (lf 3506545)))) (node (node (node (lf 79791760533807327459983364) (lf 1138742) (lf 114359141613588) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 11543593004) (lf 1044953873557291070) (lf 97318390292621)) (node (lf 16644776088) (lf 8486367067296275890234) (lf 16644776088) (lf 16644776088)) (node (lf 7449862207) (lf 1130500274633703462) (lf 7449862207) (lf 7449862207))) (node (node (lf 1543675923) (lf 123154362794038) (lf 936842191048097814) (lf 1543675923)) (node (lf 30239992635415) (lf 704596) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504023779) (lf 119852807929940) (lf 15504023779) (lf 15504023779)) (node (lf 3244321) (lf 1130534361507938372) (lf 3244321) (lf 3244321))) (node (node (lf 119309428007049) (lf 7114244107) (lf 101166210138144) (lf 119309428007049)) (node (lf 6644392003) (lf 8265123224305089069100) (lf 6644392003) (lf 6644392003)) (node (lf 61030211084331) (lf 1130500272620437512) (lf 61030211084331) (lf 61030211084331)) (node (lf 3293515) (lf 114358336356360) (lf 3293515) (lf 3293515))) (node (node (lf 3422904355) (lf 10469425180) (lf 936859784308146214) (lf 3422904355)) (node (lf 112163810721930) (lf 123152416636980) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056437) (lf 1130494776001740822) (lf 2056437) (lf 2056437)) (node (lf 3391869) (lf 7010429357724455305228) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p36072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dbc9d1c2bf06a54dbe3be825105123b1c9d18da301d60a0c7578e9903fa01ac9b7819f1c6e016c9aa809701720a7404982690cc208341aa82cf0e4a3c84349842908361a4438a8eff1e2e094c0218373031a00629d2d37d0e154e8e3be936f1c6e016c9aa8edd00de02140bc8e5b034237da9c3c1c902954dbe72d938f01b60afc74c93871b464e8c0af806b0efa09441448ec701da4dbc1418eaf053a024c330865f041a0d540f386fb0d261b14065935f26d54e1e3be825105063abc9c782bf1d3207f406d82891d8e0a740498661041a0d549c353a38efa016c9aa8084a73f1fe4385530980de02123bec77d01aa4e8a3becdcb04a24e7472d80e5056a023c333939f1d5e0a5c3be93a301b207640ea8f291c3238dc0d193a502be05940b09308a74b01a49af936f2722032c15282451d314e8e128939d056a19849d153099bee368c02f93088efb09449ce82b50cc21df49d1d373069d1df66e582511cb638dc0d1939f1d5e199c14b82031d320a94035803701ca4dbc047865f03b207542028f291c323c5c9af810509161df29d0c7fb0dcd4e7e6e58251273a396c072936f056a023c13486610cbe09f41338e79006e011c71b81a301461ae434986e5273e0d3c0ec81d5080a3ca470c8f17020a122c0cc539f84a24dcc9cec6670cc20a5414c809905764e629cdc29927330814133539788363c823b2c7f90ec91df60cc80cb0dce1a7e3fd86c68017066437386eb0d2e1a7c363877d0196002c1f9425184a23b729cac6fb03d14e46082806927214e360f380cb26ce1bea9b1d3630346025c6e5538b86a60ad41b64251a6e23abc3308251004a01bc06780d901b6368c1a78e3706be396c9b193951d8d0946330938d04a23b1c1af834f01a20b52128d3711d5e09441358e7904da372c02d8097271a396c9c58da3272a067c9aa80b6a72b019c076936f053a024c9c781d903aa3ca470c8e3726be05949c9c10501964e4636286c70d921a4c34b869b0df61b9c36d81e9033212c40a6538f8cc20d4a9c5c05b012e19a4077938b016d4e3612893711d5e024c334866101a6035c06e829b057e0ad474c8ec703fa09ac1368e791b96016c05b819f041a0d5472d93871b464e2e042938982f206da9c3d38502be059c0b28df71c32043c0aa538581da4dbc03581e70df61bfc349869b0d8a1c2c35880cb0476020c03e85290786010c78792df1dfd4e0e36e87d30e214e060a5807d26ff1b5c9bec7f90d591b463fd86d0a6f7101c1f9537386be3b729b8c66126cb02649b853578836100243ac6a30e25094632f8a7704a207649ab8f2884a31984128820c90e3203c3e4c8010f91094676e835514fe1984535887526e63abc128887110e6197c53b822f06be396c76380ed1e424da49af83ef26ca3ca478b84c9088e10029bcc2b501e20b629bbc71301961a8c36653758cc208329b9c66126e30aec131422fa6de396a113c227004208ba9b7c1c11c6d4db60fe8238a6d713347945369859e032c39293678ff21b129b2c65f01da0b3c392872b0d261a7c362870101964d7c79484c9099e07b471b9363833e06840d18df71b964d8602c80b6a6bf197c220843d26bb3c3c9838f16a6b7198406c80db06a54d669a78e78a6af12ec53a53558cc24d4e06880d306a54d4603982bf269f080c122534d90261f6e2f086a98d521f6a2ffc6670c1a17fc02a80570a494d2e3148683258219029a4c023006e08929a3c05725b94b0e318880b8d061aae40586ab0ffb1ff4331434d81ea0b621a5c629258508361a680dd0695082e105820d0c314d160558438a68718a434253418fda1cc64008730a67f187c22a8466a67b18dc1e284728ebb1d741ad533b8d561d5299cc6350d094cde3aa873b901a1cea399c4d10f1620043d646a78e660d6c3538758a66b202c406872ea6670bdc97dc66325f61cca322c61b0c894cc60a383088fcb1f942fd532f8de61e363f8878ca65b1e243cec80d0f394cae353873f06114ca623993278f121e564068794a64b1984195832d05e20982991c6f326431fc4399531f895a4c7605581b8a63718ec98cc14708e94c5e15c8260a62b1a042ef880b101a1f52989c4d10fde1fc43d753118c6a0ce4183530f8c3e1154232530d803e00d41d74207840e0814197530b86560cbc04c820505760982984c06f01ea0212045c06f01154c1e04d838b08091976344865ca60b1fe4392432f8cc20cba981c76b0a871f4c36e453b8a76150c30c530183ae057297fc59d0c3a145c97ec6630f764bee3f88802a5f301d41e852f78d16197297ac03502714bce2548438a5e316b433b52ef8c461972976c57b0aea18f432c86650c314bae03780f501114ba60378088a5cf0adc2ea43fd81360ff2972c4e109b619da971c45101a21322970cd910916367296dc09b070a4b6a96fc07507060f4a96ec06f01ee022296dc41507f94b6633183590ffe20043ab52d7895a19da96ac3ed0b32123c969c6630f3a4b4640687fca59f0af413152cd8412097a965c59907da163a3dcc8010f7109de2d382772593198c39087dd10094b1e2548676a58b0fb424a52c38c861a0c960c7eb257f203440552bd8c3618b432245b98c3618bc32245b78b6e16e406552bb8b420b242f352b985d60ccc18f52b78962117424752b58592168413b46418c361902959c3c507c1) (ReplayFast.packedGroup 6 0x10147888f1301e6076406f469381da01aca1a869b087e110ca1c940d0d261ab4a1d8e1102ca171c4e1543b8cbe4c1ca098e0f007a059403e54398cbe3a9c9838ea4a86b024c41581651c011a6e076806b0546032c36286c90d261a6c356870f286638040b2807d138600142e1823aa86701ac15180cb0d921a6c3879432a84b0024128800b0cbe18343029425282250d472793070aba39342998b318b6a2cc2a1ac06b0546025421f80cb0d921a6c38794351c7a50de04c82bb0cc2098c13493a8a86b01ac15194338b764f7aa18c65f0802504c203803d014950be0fe8533048150b6035936d047e14cc752542b8fd21c3aa14c5b514fd509e139826d1cbd50960379425010a03dc72954258cd2014402a8053273a36b40dc8e391ba2386c0d2827313f54df6330807103aa08349aa835306aa035c15d937d01da039ca088dad00a2507e0b98084a6fb4edc038866926fa388471e941f02aa007c08780851bae06dc6bd81a102ce2672a0fce2102be05cc0b781771af6375ca0f886d28471bfca10c7e90d614df6a108e1b2846057c0b9816f1ade50346e7937d10d9508e038865f02aa007c01a810f010a10146e78d6f1c5e059c2c389c2a84301c40ad815f02e605bc0bb940d0d261ab437d941f1ae621b46e8541f83ce06846f7540d80d60a8c362870b0196172c9ef538d8cbe36449838d8c90db01aca06400984a20a8c0058661283a507ca10800900e2075470f820d06a638ec1aa80d70576070473d886d02aa057c0b9816f1af2375403381a1271921b670f8e3b03825074334865f006a043c2028dd5036e3a340d0858710da296c065848b0d8a3a4c34984c90df6133c0f654218122387aa0fc0ed1c754f4e2c38e8c8013002c6ff8251283a0a8c33080091cf6026415d826304ce4e740108029040a38ec72e81c31c3e02449b38d7901de0222004c00b1bfe01a4128941d05461984049824d1c7603b40e180cb0d8a1a4c37d820d26aa0d549e980091b6609a413580971cba016c9e680b71af2067c0b281e6a83b197c21f844328373a349838e8aa83301a406593c102a1505e2668e92a82b20343a04f0d8a5a14cc78653b581d6039c9da93571ac9504e32f809b260e10046e0841b1e09504607680eb1ae5503e0e181c91c3536be1358daea81b00fc03e540b9d1a14cc78046bb8ff61aeaa04c65f1c3e38bc29993071c594b462fd866325a21f82a03c6ab0d094d0e30d86ab26855016079940380b602daa00c09300d607f49ef82550e1a4ffe3fd8716a77f4efc38753fd80d64f7a9fdc1c10346032c05293f98d8a1fe435c53f7812e014405b53f58cc216d464a53f380e219a49f8d3ef010e05b40db53ef8cd2014402981baa77710fc2218f008d471c2c38986930d461ab43b693baa7db1a6c9f5c6c901954fa606586c50d921a4c34d86ad0ed24eee9dd8080a7cf1fa43b453e58e261ea43b653e380d601b474553e183e6099a9efc1fd04754d5e04b865f26ad4f761bb8471079d4f6e32f84cca7b3197c21f844327af3ae49838eb6a7ab161c1bb848b07f14f4e049826d01ce002234bd3071e11002e128800b0d2d4f4671693071c5d4f3e03e800302954f3602a92e8a797028c16786bb26df1fec3934a1580a602123bec09b01bd1a5e9ce9371057e01cc33486610cbe08341a9824506aa03540df81d9006e07cc10181b9080a1df434b8e3f1c4636dc7318e9d1d823ae40d1848b04de285234bc06927964dbc34b826b04da36ba9b7c06926dd4f2e33481b90cbe36d472f8e211c7a3a9c75582730346122c50a477d83aa03549b8877d1c01002e15f8073269e002a9e4c6650cc20db410653c7a782032a9ded3bd01954f163f486daa78716d456d53c18db64efe3f486c8a77b1b2c2a1814a8e5b1a8c39653bb800e0f2a004c2a30cbe0b3c9b48725001201a403686931c02383c38a930704aa4ee62c38e10a76f02440498e20a76b03ac6ca53b380b608929c9c7f90dad4dce0349392a6cf01a402080e902ca39ae03e80cb26ce1ab2005c00b158b0afc45fc07304891bae3e986ea8d2f0aa4049865f087e161c5c282550e2e1a5c36380cb01da386c2458e568efb00dc32f81d903aa10147018dfd1bf2384470a826b0b0e122c5c2400b80160942352ce6b1aea0f6c73642318cc2093c2e18ac4801700dc0108667057e025c3be82930462198432f8331041a4d541a98355017602dc0df81d903aa101c0cf84050016380c7008dfb1c2a37f46fc8e110546024c0768445091609ac45f93688017199c149806900164dbc2c386a515614dbe15480931d7239bc7278f1304d603b422293688d4b198432f858714fe2b1c58f82eb0c6a0c1c39e86a50e860c842458e7504d63b02005ce3d1d3a38847558ea701da0a8c0488105088a122c005477d8cc24eca128c6670cc209443be809726de08bc15f937305264ece1048266a76307dc049842908363bfc78b804f06e600629d5c66106be0832117c22f27554ebe15d8352a7574eac76393738cc24dcc10653ad856a4e3a9d5d36f1d3209441348667058e0a4c71b809127564ea40768e5aa757198415d877d012e099c014935526be037c0ec8f28a7530a7c035866127514dbe3be825104d2198414182891d5e3b1c049829d26de06fc0ec81d51e52386472d935f00d203b49d4d369274f0d54106536f8cc2)) (q (ReplayFast.packedGroup 6 0x36403393ab1c4a3b6404881051b72399402081f50e9a1ab43fc86910dae00640a6836f08e20f447674db99c4a02440b280e9037e035403394931b723a7c0f39391054a1c0406587d3087a110435f94311da11d3603394e2867b3b9c3a681bf02ca0cf407482ab0dbd1d3619e813d03b608f40b280e9037e03740338e1f1d0a0414a4594e728f21b6c6d9819f03421fa46ea874d26c253ac73d82a7283b0c6c1a1433d827a076c11e816501d2019ca728e1f1d0a539c6d9833d033e5074742866506d6514ca7685b51d3153b606e85d2a9d709a403394a7050639fc72e82a100820b3c03e94e9a8421ca219ed4e71b66387c11e816501d206fc06e80d50cc2079ca0d8701067a0c6c3e98e7b0e56098ca538269059e39faa73ce1f012208f40b280e9037e037406a86610346079ca0d870106361f4c73d86bf04c609a401e80a2a83b02440df80dd294e288c73d8e5d054e0c6c0fb941b034237549b0826904a6174c38b8e990ff65074a4d541b820a0244a6c8196847b19841aa823d041a506ca72c3011dcd4cee06e80d50cc207cc0fe933a9dcf04f40ed865f1dcd537e21480b89dcf131477284dd1dcd020e0338082a9b3197c37387fb0dfa51bea3781e8a8370d54330823d041a0ce4742423d86aa059407481bf00ce536411e8e1f0122522c36b86dd0ff21f4c35686cb2836032ca6f8e5d29c7010403e54df81d2034406a806700fa00ec01e8db3144602dc73f82832879528e01e94dea837506c74981d91d0a0d5ca518e7e847b06fc06880dd29c208f416e8e22847b06fca70823d02ca03a4033948b0dae1fe435694771b6e00f403e54e182ca03a414f86dea9bf068c05154dd9d5e524c73c54db8bae3b1aa6cd4d90cd206e411ec06702ca06fca6d948b0dae1fe435686dd0fa61c440b280e9037e037403386df00fa0a7c15282ad000a0104731823d294e14a42eb8eaea9b7059407481bf01ba1b7c14f82a51c46529c71054d98cd206e40cf816501d206fc0338e1f01220414a4586dd0db61f4c3f486cb0dd2065c0cc94d91d1a4d5c74854d9812206fc2458e9303b23a14982833507de032aa6bc2a7053a3ac2a6ac0dd087610fc7848f2929a7153c2eb54d18b0e3c4aa67c06700860f7c03f541b8cbe506aa66c2af1d5d1a9606a806700ee197c7379307080a39b41b7838508e21a941e454cba6ce397aa64c0dd01b24d3a9acc0dd01b24d62a63c3db07954f862948246a79f03749c0c5410bad4db606e80d50cc24db411c93e11c791b7e03386df0f521c4c11c8013000a4e0236fc0670d6a1b7c9e753bf888a4d7a11fd3bf047d531632f8661066e3052a61ce4f260e3932a60ce3d292638e2a5fd4a71b5152f632f843d088238449838e0ea97710f406554b99d620c0470154b7a78a1ba29ccd30519011a7e00c80cb0d3e1a5238dc7a90e35398e3308e631d3a02649cc54b5821e52caa58d4b11c6d524e1029492a96701c40eb8156a9630c6c75754af880a3ae2a56c2050529509e0879426a95701c40ac476f8ea61dbaa54c35f05b9529e04b866104fe098aa52c10f026d528ea0e8e9929430adc2e953f9a7f2032aa4fc05b050652761028224a9371b1c06554999d3a0c6c7585497813227a2a4ac0f105a936e60cf81a3144636e2a49c661013209f41325491a846079aa47c31b032d5236a1086bca91704140a554898636094aa2fc07328bd521e2e98ec6a8ef0374a3b54858126094aa2ec61b28b9520e15a8292a9030ac413349e98cc227a2a3fc5d31cb551f62148f1aa8f7203c3a1c8010e8551e603380e90386079c0a593c50dfd51de06882dca8eb01d41c183d0a8e7017c09b54718e361ea4360540385660b72511c09701e20a24a0149e984120ae413349a7934e27445f181211445269e4d3811f0246293a4d3c9e9024a269aa37c4cf098951b638d80190f521a82a35c2b30489190e32194698cc61fb440087fe9cab384c72a81651b31519e332817906d151963298312942b034406c8a14a8c701c40878158a8c3174c70c545f85664d3aa2ec6290c85516e0048e7ea8b3203c3cfc8010f3d1fbe3f887eea8af1b3406554418cc22b1ca20833f15611e6e3cd87b3102951063308ac70cbe2c7c58a863309761a1440788010e8651023c5c8010f15515631082e505ed51462028ee2a677099c750530586aa198499d94508e2b1c5498282cea8a71984640933b867e0cdc616474186b24cec3a054518672306aa27c2590e321fa4387944da7be512e29485cea89318cc25b8684a88f0b9417a54459dc610fc777544385d60cfc190544186420b9454c543f9c42161c71752e1a5c235ba25fc193097e38d2a1ec29d053e39eaa0dc441087a506a9b0c0d101aa4d826e8cdd1287a369c0d08daaa87b069c0d18dce9ba3374470d81a51b5950d6330830d04195096a1294298586174aa13c07103aa0552a07d40f1bf207046fd5425a8520942a06c25501961a7c38b53a98ff21c52349d3a90d2536bea138daf1b694ea6037935501194df6077808490570154045469b80de197c9838f1101ee0232349d42504a200249be86930d3610fc221938c8d370944004937d284a1a4c076869b1af6024ca19469b8cc2026415d826304d24ea40488d6e8d2703b4330869301320aec1318267273a00a401b869b286e024441581651bf11a6e32f843f088a) (ReplayFast.packedGroup 6 0x3c5a719cee903ae381a712c6c50195353e9ab8ee296af0d5c18d8b568e27535c1508ea0801303742e980088d834edc71081fd0b8916de32f843d08824f422b1c65f087a11047718159a60e3b82004c00903aa05641e9c3d3055a0abc74243d39d320aac77741598d8200240ea85b7037e037406a80670cc2056474c8e371cb63bbc794935f0122032c36287f90d5a1c0c1e98eaf04ce098c0f9820504d239e4020874d0b8a020410e815f0ac63b7479294651e5d0f4e71b8091037e019c9af80cb0d8e1fec38b86e701a2035432f831b03fa094c1349363032e066c001848b1e2e100420393fb06fb372c9ab8f2082b31b0400481d50b6e197c0ac8e931dd238d41be8eab06360f4c21f84430d2f1a5c78943d386fa3aac0fe8e35012206fc06a80670cbe032c36386c90ff61fa438b876904b2161c7899307080a3c241b783850a66531c77c437d9c6a02440df80dd01b20354033865f0cc2099c01b81f3080a3c4c21f85c50a5214cc1e98f0882b31b0400481d502b20df43898d4f03aa19fc99d4d4f888a06fc033809103aa1714299867f0a52037406c80d50cc23b847508267006e0f5a1bec00903aa19fc713415982b211140df809306fa387c71181fd1c65056622286c1037e0354033865f02b2510470f8d4f276e3884a1f80cb0b0e4c1c20286c9281238b41b783850fd238a43b494c69a9f06fc06e80d901aa019c3308267294e00dc0f98dab011e1714294853307a638b20acc4450d8200240df80dd01b2035403386610122032c36287f90d5a0df46a78e3d2982099c3a6803302be05626a7c4450d8206fc033809101960df436287f90d7200240ea867f0122037406a86611d42098ca538269294636ea389c67f1d0919e633f8ea086fb111436081bf00ce024406586c90fd21c3c3b486c70ff61de438b86c50ff21ae400481d501aa197c1be930708021014203836f0cf20e149ab87131c4a353c6e081a3286138960488e891b66010c0d180a49a9f019c395c53327bd1c4e0338e3b1c9a391c36bc533298d19e600481d50cfe3b921bec091088a197c330867f1d0a4cec6ad8ee309160c762c38c9304aa0fdc1fc831d0cf20df21bfc65f0cc20dfc72146cd8b0e324a360c00903aa16dc06e865f0cc203a407580e31c36390c72b8e5b1c7e36b472994a726ae38f41bfce4f0636161c2458c92801316dc00481bf01ba035403386611bf237fc70a80910d8252f41bf8e0104ce00dca768e19055a1b342e280eb01c652fc70146cd81b214a429983d71c1d17169bb823a86ff002406e9461001237fc15285b71c2a52f43608df90122353c0df80670cbe19842e28e110916161c6498679063a37ec07480cb0d8e1fec38b877904aa0fdc1fc837d8b4e0df41bf92d08b8b37e404881bf01aa019c32f9307080a383c1b783850a66382c1ed83cb0ed21fa436480cb01d237ea2dbc00903ae37fc0ec8e071bf603742db93050b7a51843608df901220aac07481bf00ce171438987a90d9a1ad406583ef088650ec70845c585560ce411c45b78012075c6ff86c11bf202440ec8e07055637ec07481bf01ba019c32f85b7047614a42e285d71c0638642998e0f260e384421f80cb0d8a1b1c3fc87fb0d721c5c36b8e010636161c12c45c58d8237e40488e07037e1994163836b28a653b470c85c51c651b0606e80d50cc207cc0fe82671c0116de033800903ae07647038df91bf603a404881bf01ba199438987a90d9a1b041b594530b6e5182360c1d7001237ec0748df9012237fc0ec8e07055606fc03387130f521b34065870f0fd21c6436080dd0dae38040fe831b04b2171ca3046d783ae37e40488dfb01d2037406a866104c6529c13494a31b51002600486d71c4a1cac198813d03b5398e32f843f0886530a395c72b1c35389671280091c8539562c38ea09c670ab403380eb01961b243f4870f0b7608ea712c0091b9e395c36b93751c3602440df80dd1c820d7c71f80eb28fe38fc2229437286638f26e7c1d91c851f8e40087e30bf536e619b8a9c8e570c04155813d037e019c03b872b1caa522c36e87d30e224db2613c26904a51cae32f84c509ba394a36bc0091c7516f619c94c4867b197c3308c27067e31ea11ec4bb18f1002611e833d0b7a00249d58e8280130cf411e85bd01ba39fc9e485d300111ac61c183ae8b7b07640b280e900ce36e473286d70dfe1c043f487d30d621b6c38786cb0e5601f40b281bf00ce000c0a6816501ba036403385bd1cc63b0415293df08e214a41ea8eb68b7b00f40028001007603a40df80dd00ce0a7c71980cb0476067c2de85d327091b5e6dc816501d206fc03381e7033e373c36b86dd0ff21f4c35687250d961c4403e803b0002001401e80431c4a38ce0df80d101ba035414f82cf019608ec13485bd016e174c6e54e2581a203546db8eb529be3af26e7c1bf01d205940f3819f03de39943328661041a36e41b681d901a203540338dcf020a068c712814d0e5212dc3f48dc71cea1ac402d80b900fa010ca3e8ef89b9f387471a84b71c66053407e80ff1b9e017c9c8c17d026139963308db902ca03a40df80dd01aa019c3a686ad0d621fe43f486d70dfe1ca40f781e71c4a388c14f82cf04d209ac1318e209c4b067c0ec81bf020a06840d1814d096e3b046e38df1053e0b3c13493609b7307640b280e9037e))) (q (q (ReplayFast.packedGroup 6 0x24a4b93b7037e019c0ca93d501961b74a18c1d90ed73a841548eee8dbb0024a4b81bf01aa019c32f81db04a20aa471e8e011d5611c424594611d4e1b7420287d306de0e143b583c907b63a8a9eac46f037e197c36287f90df6382c25781d9274f373c719816528dd382e36287f90df63c9418181bf0cc2076c9d58e411c164dd60b293a703cd382e79293c90012037406c80d50cbe38542458e11080a4f441c28e0a9e4b11bc9e494ed0012525c9db81bf00ce04f40ea8e331d423bbc15480cb0d8e1fec3bc8e7527aa3b8a73ac009292e4edc9e481bf00ce11bca768eef1d420aa406580dd01b2035432f840527a20e1476f418d832206346f681d929da37b412881d50012525c32f8e051cbf0aa47008eab08e217246904e059bda0754181800927564f24a4b93b7037e019c06586c90fd21b6c7208e0528c211c476c4ded833e11bc9e494ed06060024a4b93b7037e019c7508eef1c860aa40d081a30196377c6dd86c714464d843fd8e6704d21a5438b8f2488df4f24a768009292e4edc0df806727b2032c2378de28d4b0024a4b93b704a6095c0fb8e791cea161c3524de3a79253b400480dd01b2035432f943b080a4f441c28e2888df397c00494971d5211bc0049497276e4f240df806729da4f6406586c70ff61c5c373830301a2037418d81970026094c6ebc26905b136f6203840088df0024a4b93b7279206fc03394ed27b2032c36387fb0e2e1b9c06880dd01b203540cf846f1b7a37446eb831b287e0674009810104a6378c134805d016d375e71e81a11bad36f6237819f1cbe0024a4b93b7279206fc03394ed27b2032c36387fb0e2e1b9c06880d51bda0c6c9ba819d2862004c6de825304d202dc6e24ded9cbe00246afd4971d5111be72f86690cca37b426784eb03ae11bc729818f0012525c9db93c9037e019ca7693d901961b243f486db034251fc6e6845d1abd11be72f86650cd237b427581d7099e0024a4b93b729da4f649e481bf00ce032c36387fb0e2e064436487e926ea50c40c7819f0db637f4a3e846f1ca6357e72f8009292e4edc9e481bf00ce53b49ec80cb0d921fa436d86c50ff21bec0b2948b03de4c147908ea91abe15fc2c282fc9bdb197c2628deca8ff0684a308dcca8fb0024a4b93b7037e37f4a308dad1c7a51f471c4dfd9c0236a46fe947da6c2309e0fb8c26a8c3019c0b2814ca863068c71e8e3903ee09bc1294ded9cbe067c19881db286206840d18ded1b7a043c09c4dbd8012525ca7693d927924edc0df80dd01b2018402c943f1b7950c6004949729da4f6419893c9276e06fc06e80d901aa197c72d8e3d1cae50fc1bf8e47070a10129bad4c90011397e0049497276e4f240df806729da4f6406586c90fd21b6c36287f90df64dd4a1d94611d5e38f49f48e5f27c219fc7554e5f8d8a1fe435683030012525c033819f0342288c6eb8e5f00b20104a188ea328f30f6c0405461a9da4dd4a1d8009292e4edc9e481bf00ce4f6406586c70ff61c5c18d947904a609a4a3054798012037406c81f304895186181945181a2037416c543f80ce032c36487e90ed20f6c1b883cb0a52092aa1dc009292e50dea20943f1c6d0fe62c383f8a863034406a94dea8370c6496853e18012525c71081bf00ce4f829f4c009292e38f471081bf00ce36d40d1867f1d564f860eb8e0102ca522ca0d833303cd4f6615394cca6eb035432f8405006e4dd29e8c6c90fd21da41b7803700ce0f6c9f083caa79353b41dc8009292e06fc22184411cca38dc75782511e523c849ab8eef03ae372c18d8e5b1c32068c9c2c16528354c0e6e78e569d8b4eac76c43cda7563812181c009037e037403383031c464e1475881d503b2002c71f8e031d82175c9e794d302ca04142948ec51d6e0f742208471029a4c0c1e65385860603749c293d9290d4e16004949706063a741538e23063635649db81bf01ba019c32f866101961b1c3fd86e70e2e1de49c28eb7260e3ae41f894d31d8e161c649825904ae0fd433d848d277708040ff85a725a10fc6153831b002a005c0ce83f104b14e160049497276e0c0c74e82a7037e019c06586c90fd21da406a865f270a3b141ee93bb07960dbc1bb94aea7770374294852b29b54e161818e230012525c74e831b037e199c9e78ec71c7e19fc76081d71c060594a0d819f0342068c6ed8db729920a4c9b0430381ba174c181537787ba16fe03393e8860716fc004800b1c864ddc004949700161c4c2df93b7037e019c33286611cb6398c06586c91c3638f41b587e9063632043b4858706054dde2df8e5b00ce00242df800b292e1c4c72193b7037e4c1471e85871cc6032c36487e90ed20c0e73180d500ce197c2e18e4f260e1014726836f070a0f2c1ed8e4685fb0c0c17e92d0a6bf4c1c7894f258012525c75093b701aa019c32f804103ee006412a836f0b0e51422dfc009292e037406a865f0cca199c2e9800b06d63c942df83571dde3a849ba8037040610141498ee30b0e29fa2dfc00901ba174c005866506d63c94a4b87130cce19849af85bf1c6e3abc5ab829304064dd6004936d81ba036412245bf8012525c9db81bf00ce16fa9afc009292e4edc0df80671dde16fe2df93689e4b03742e982c91e4a4f0c7774f258592198455a82c901ba174c0049497278652c276ec16528f139969dd8f0f0876) (ReplayFast.packedGroup 6 0x53b472d858701d638fc06193b71c860dfc18d8e5703ae37ec08283031c72080c14493b28607019c02081f728da09620c6c00901ba197c0c683031c5a4c1ca69943a87a33864777810506360672181c3e7031a0024a4b93b7037e0374033865f0cc20f440ec81d71b9a53b4181857f260e1b6c36e86e70ff61b1c0658de9288a0c6c64993850b8e396a36ec1990336041418d8e068db70374004818d03b23734a4b93b7037e019c36e86db01950c0ea7683d103ae07641f3818d0012525c9db81bf00ce197c330819f1bbe0c0c61393071bd25114082831b192606742e386e91cb611bc3f481a307d21a646e58f21190a4ec49ac4c279c9a38147324303833e377ca7680dd001206341e881d91b9a075c1f38303292e4edc0df80d100ce197c06586c70ff61b9c38b87791c16309c9838de3020a067418d8ee69bc7381c70883f107f1309e770831b184d377ea7680dd001206341e881d91b9a075ca4b86dd1bc50f46004949707a253b406e818d1b9a0944154830327563a7a1e8d4ed00120c0c0c68df107ce525c9db81bf00ce032c6ef93ab04a239b4731865f260e0024a4b93b7037e019c06586c70ff61de41f383d107f23b421e8c0d907a139b60c68ece9cc70024a4b8e9e9bbf1b1c3fd87790e2e1b9c9db81bf0cbe377c0cd8199002a37f418d8ee11dde4c1c1fc8ee29bbf06fc06880d50cbe067c6fe8e0b1cc63b8472193070342068c7718ddf1b76161c02c83f7080e02e2731c65f0cc20c6c6138c93260e397e33f94d09c17396c7779363063609a40ce801304a537f67508ded9d56379e33f8eae8d9f1b3c0654dc38636161c245848d07e2095c12c83f51ac219ec9dd4dc19c2a122c70846a59e52122c23743e7831a00240df80dd0cbe1a940ec81d707ce37346e18de70afe4c1ca699445063637a49c28dc09bd3386421f8e108aff075c0ec818d0012525c9db81bf1c9a383c2bf816529b1379ea4b8ea529a61b726e6cdcd054e0aa477094d31ddd3736a4b8ea11d4a534c9ec4dc387ce1a940eb81d9031a0024a4b93b7037e0374033865f01961b1c3fd86e70e2e15fc98394d30db6370c0cb8013020a09649dc8e189b871a941f386db0d8a1fe437d81d9095e06fc32f831b274d1b6e36487e90db61b143fc86fb03b20024a4b8ea127c238f22bfce0f1d4a3b84082948e87cf15fca7683e71b83398c72d43e78012525c0c686dd0192063c0c8819f06064edc06880d900ce06840d183e7087e504c6f48dc31e02288c9b08e6f04d201040fb82530e321fa434c801907a30dbc1e843e7834603240c781910cc211bc9b18dcb07de0f9c13482891e42321c12b8e7927621c646aec7e90d311b76a1c843f1d5d15fe35281d703b20024a4b86dd0afe1dae9ec876a8aff1a940ec81d70dba06440cf818d06060024a4b93b7037e034406a80670cbe032c36286c70d921fe43fd87e90df61b9c38b87790db6378c61393070afe396c6e78e4f07e2161c1fa8257080e028413480bd1b5915fe0c78191033e075c0ec818d06060024a4b93b7037e019c32f81a1034637040b294612916117426284cf03de37346f3857f0b0a161c7718d5d05f9379e9828ee69b9b358c777846f260a16242c082fc9b8337346d48a231bf9309e0cf8e4d0342068c6f38dc114464d846138e6c9bc70024a4b93b7037e019c06586c90fd21b6c36287f90df60c0c7508e3d1c023abc9f48a2329951b760cf818d06060024a4b93b7037e0374a698e4d1c1e3a9477081a3054e370451193671cd91a960c68009292e4edc0df80670cc206546f886dd03b6378c12882a901961b143fc86fb0d4a37b470a93751cad37b63528009292e06340ca86dd03b6378c12882a91be24edc0df865f0916382c9838e4f1bda3842705c18d0012525c9db81bf1c9a383c6f6c16526e51a960049497276e06346f881bf00ce065436e81db1bc6094415480cb0d8e1fec38b865f033e06443528ded1e111a960c8819f0012525c9db8303031a37c40df8067032a1b740ed8de304a20aa406586c90fd21da436387fb0e2e197c2458e0b260e393c70881a1034637a46e18a2326c209a43524e0b891639347808e058346504a6f1c3030012076c9d5818d01ba534c76746dd801206346f89497032a4edc0df80670cbe07541e6831b054e032c6f186c70ff61b9c38b94ed032e004c12c86dd1e123ca498394d08dbb063436e4df181ba197c2e993bf1e1253549af4de3833e0024a4b818d032a07541e682a706364edc0df80670cbe032c36387fb0e2e53b46f18f091e5237b672b93070342068c7898df11b8e161c9b0826904ad378e1e686dd891619fc237c65f26b90f3632f8ee11dd24c1c2458ee2832b50e42458eaa831b0024a4b93b7037e019ca7693c9031a38dc7108de30552032a0c6c46f29da0024a4b865f0cc206340ca8c93079a07647508eef1cea161c77143cd8cbe0634330819519263c94a7681db0b6a09420cac18d1e4a11bc0df8195079a07646e793851c0d0f3679293c929da0024a4b93b7037e019c0ed8251079a032c15486dd020a38021e6ce0b032b3c949e494ed031e37b40ec86dd1c0906360c68f2508de4f24a768009292e4edc0df8067032a0f3406594310cbe076c72f8250879b3c9423783030012525c9db81bf0d8e1fec3738199020a0f347034195831a3c9423793c929da)) (q (ReplayFast.packedGroup 6 0x26c0488eab13d23a4c15685331b860abc77481cb0b7d370e0c68eab031e03ac73a82b11d8116fe36d865f260e16fc78446db8cbe4c1c78483db1df24b6c78d418f831a063c0748e568daf14ac64a44bf9d263ca430686050cc23c242ae84038a663252181c2b1294d063e25e818d1e523c4c21f818f1dd20abc755858706060df67498ec500150c0e25e818d1e520abc75580910cc20c0c7609433097e2b1a181c0090cc20ad4723834e855f002433093ae831f12f40c68f29087e024403381cb055e032c36387fb0dce1c5c3bc818f292e370c755418f897a0634794843f0122072c03382af01961b1c3fd87171d26063c7558587063607f412c418f831a3a4c25e8f29087e02440e58067055e032c0c78f1b0606034c226840706f90fae2c192d086fb10fc06586c70ff61de42da85bb07ea005c2e243038012321a0c7c0990d8e1fec34a86c50ff21ae40c6809100ce198415894a704c6099c6e3826903e600f46f480a307d6063c00c418d897a002436d818d08060df436b80e901c60c0c15f8e0500151b5e0c684bd0db6100c1be87190552026c9df81cd0122019c32f80cb0d8a1fe435c86d700163ac46de83028daf12f40c686db08060df400482b31bbe3b949d58ed486fb073404886d705663b3c36b82b306f91b5e77a86d706fb19fc9df82a700ce032c36287f90d723b1c04d865f06fa36f61368dbd1bd11b5e33f8de688071b6c25e84031dde1b5c07580e306060ad474446d7897a1b6c0c684031dde1c6404d865f080a0e141b7829b260e4efc0e6809100ce032c36487e90ed21b5c15a8eb71c9a14cc77346d7897a1c6403383cd1d0a1b5c76f4eef8136197c202838506de0a6c98393bf039a02440338eef01963bd6071867f06f93bbe33f86c90fd21da49df80671e1e3bfc1ed84bb0791100e36d8009080603a40758e891c0b377c7294403831a12f4201865f0db64c1c9df81cd0122381475b93bf0122073438c82a900ce032c36487e90e1e1cac7428ee7a8b63a0a75bc7191d1650cc75b4e0588061b6c0048e051bbf026c32f8dde9c0b002433083531dc9100e25e86db031a0734048831b0cfe100c071837c88073a640fe82a70cbe4c1c04d93bf00ce032c36286c70ff21fec356871704a6379c7638d5f04da0e146e584210805379e32f809b00123c846efc0f9032b377c202418d801219840ca818d292e4e8c750418d897a065438c86db01364efc0e680910cbe06346f3829b05760ac420283cd1d0a3ac41c2853301d6381476f4de7831a1b6c32f809b0cc2099c01b84048e330944777418d897a3abc73d82ad0db6026c32f8405070a06320cac6db032a0a6c38c82b11bce3b3e0758e899cc64d5c75e4de7897a197c36d9307013610141c293bf039a024403380cb0d8a1fe4356867f1abf019c7878eff008651e238cc4bd1bcd065636d809b097a4efc0e6809100ce197c73a871900e6525c0ca93d90196357c96d8ea327a21012125c073049539d604d80090cc2038407180c304ce39be01480de8e3312f419883d30db64efc0e6809100ce032c36287f90d7219fc38c4de9807a029a38cc09b0122197c3308eaf04c6099c1348037040a100c73c8407272e01040538dca8db7122c25e93bf039a024478b8de91cde3a9c38c8ee3057e0ad473686da8e33122c25e87189cdf37a425e848b1e2e0aec33f8ee29cdb03a47274de9897a122c00486611bd21c6633f8f168db73a34a198eb8897b0244033865f0db612f4736809b260e309c2028f091d560e1477c804307b63c6c9ab8dc701c6174c14d82b705823b04749826d03fa094c04094210e3139b625e86db0122019c78985d305360adc16082c3057a3b047498ee91d5603ac0fe81cb1be20fbca274df180ce37c2723c35f1db1382e004938e897b382c2e982bd05820adc14d80d709160734048865f1c8e4c1c2009357082a10141b7818d1cc6019c2e785291c9a12f47454e4d80ce11049f68e4c9cc703ac0718db69c9b019c3b4870f07960f6c9ef8e88831b122c0e6809100ce030ca1c8ea301c600f4220818c9c8f0af416082b70536019c7538eb91d1a03ac25e4e3981d611042979376897b07f42e78529097a1712705c5d3056e0a6c06b848b0cbe3c449838405070a512c705418d87b606340654e0b839a024475e8f051dea03ac2208e0587b616fa6f8d44b0b8937a61a98ee2990f198404c82670052321a5abc26d16ad321e33386610132098c13380df040a321a6f1c07f1a9f057c0ab46db8db6378c1618d4f1dd1378e00486611a9e0d4c77446db8322064c04880670db6174c14d82b705860af41818ea10ac63ac4071803d04da4fe40514ddf8056037a6e6c26b284936ae16183529a9f0c6c1f38eaa8db70c6c36d83e70329321e0798298984f198404c82bd04ce00dc32f84048dbb14a42e246db86361104245809100ce197c1f38ea71c7a030c04d840101d200f420393fb0aff0a6c2e943e7857a174a0c6c6c928420202004c0dd031a038c0048dab1c624d5c2e9943a86ff371c9ab8f1a86073ba47728dbb0916353a061ceab1b6a3aa424593571d4d00260c680eb01d238fc00493ab1c8100260c680e901c636b472993571c9e0024a4b8e3d29da396c2c3865f0cc2390c061831b06e6324c72383eb0852321a061c18d01d2038c6d68e5326ae393c00494971c7a) (q (ReplayFast.packedGroup 6 0xcfc64842af8c0a18341dc855d0cbe3a447628f20840315fc08580910402535c15785811bbe3a122c0c09100ce032c36387fb0e2e1b9c086818d0cbe198418d891b033a066c009819f04a609a4136826b1be2379a157c57f0122042c10094d71bbe3a42100c20107ce3a82100c5810afe0abc08682a107ce50e473d809100ce032c36387fb0ef206342e985cf01a6080448fc44d002e4dea2bfc1cb0382390a157c2af0afe042ca6b810d031a0244033865f0cc2032c36387fb0dce1c5c48f8e850636246c0ce819b0026067c129826904da09ac6f3cdb3280a397248fc6c90fd21c3c033944c8aff063432f8661097a3b92157c18d0122019c32f858107ce15fc75081cb0196247c36383db0ff63a8c373877925b63a242e982af01a6376e1f98989880e11322c0c10d0cc23a447548ee50556026415e82630396379a086c10b031a002432f8ebd0b022624763810d1e4a353e6a78f091d39353e15d8c86821b002c73f810d1d8d26262c083310b6239d22c0c10b0b0216fc6a745818dbe042c75881cb1ab2063404880670cbe19841be80cb0d8e1fec37389891e4a0f9c2df8e9d29321604760498982163ac40e5818d01220f9c74e9499131206740cd83db01fa0404082819f1d7e3ad46ed8e0302e239029acc31b06023052792c65f27ad3c262c38b1e9c8f098c6f3c2690122019c0c685bd26d1377e0fe8df09a9f3ac4763867f1d81262604880670216535c06586c70ff61b9c36287f90d5a09340c680090cbe1984a4c8917033a03f4001810500fe353c701491f812239eca258ef88b8f0f4c6f3822e897b0c6c55f410b831a002432f810b00e6525c15984bd123e174c9df8ddf0e3210fc33c80f901be171c4c44ddfa77e3c2248fc2b3077210ec22086791bbe528473246798cbe3c6c788891f099112f608582b30012391c08582b3001219841a984bd02160acca4b8073031a00242e993591e4a4d7c33c53599dca1c6407c8ddf26b2037a9afc65f0cc24d8233cc6791d5d3b3e33f86cc897b042c15980090cc20d4c25e476b81963c0436344bd82160acca4b818d0122002403385d30ed6032c36387fb0ef24d7c767809100ce042ca4b82b30ba61dac0658073031a002432f8661097a4d8618d891b0cfe037c07c8f20a6bf3a8477287191bbe397c77144bd8cfe12f29aec5830afa4b42723c1cb1c8d4d666b18ee29e4b525c784c18d00123bd632f84cd0d9b197c3308f091d563ca4983831b0d9a3c4a767c6c70ff61de408594970012197c003c4cd031a02447948eab000e3c4c72fc37707f1395625b8d209c830184099434f83960734774431d80120ad4330834f06be390211fc23f0195042e085815980124eb2085c18d0cbe042c18e94a1288a11bc0ac431d8216002432f831d1ab71334774431d82163b9407c8d5b1d0a0634048800900ce197c33081cd29420f4c38c80cb0d8e1fec38b877908de3b8403a93071dc6358c06f82b11d4207f418e4d638cbe026472a898888df1c64742810d8cbe183430283b91d9d042e004865f0216133432f94a1277e3ca4221843f26be3bd2085c5bf29423c940e5809100ce52841e980cb031a197c330810b07724c1c086846f0636397c649446f80ea002433f8f1b1d560fc607c8efe821b072c048806701961b1c3fd87790e2e1b9c0c6865f0cc23c8425e846f01f20c6c0fe83f107e6246c0cd8253080e02840cf8269017a372a085c3d3031a197c30686050aba3bd476286c70ff61c5c37381cb031a024432f86611e52358c25e831b03fa324c0ce8253192219f4086810b0b3614c496852f38cfe3c82792ce930cfe3a622c0cc93033a16042c4867d021a042c9684f058ece3c063fd87789dff026415880de8803026c2004ef980ce032c36287f90d5a020400285c49deb3c2433f8f0e9ddf3a1476287189dcf39ec1818db29d9f1574762c5330b6a34f275bcdbb06063a82744c1cb031a024400a8377033a0c6c1574e75a8521c62726c0cb278205320c6c5bf0319391e33081c106a6390a70ac65f080b026c2024e05a6b6037a6f3c2a3055a39fa6e2c3011b87161c60d4d5380e60acc06f4d4d9c7a0c0c6d649e99b8a0c0c75449258636161c3308ac683ff1b9c38b877903fd247e04d865f080a0e1401584010cce0acc6ef80df01e24bca36ec3571901095e15985d28403019c36e418f839602440c741ff86360a9c0e580910cc212341f8858707ea09644928257080e169c00981f7040207fc134867b032e067c05092d11a9a354c02d80be8dbf0b042e946db83e617122dfc00927b512f636487e90e1e1b143fc86ad1d5e02644f48e9906620f4c00480670cc2537415881f50e9a099c11c815f005200cc18081551c310dfe18086de86fb0a841558e7e855f0f9c753418f820a0c04a0c418d8cbe12f40c6818f260e3c24157837f000e3ba41be81c11cad0df6794837d0552110c048806703fa14cc2e2400786fe02440e5831b000d0dfe071837e800f3ca4154865f260e3c24221809b00ce032c36287f90d72001c7608f1b26ae36f46e340078cbe4c1c36d8f291e12110c154806701961b143fc86ad0d921fa43b4870f000e00241598ddf1e35001e79482a91e12110c00480670c1a18143308e930aba07f42998241123e0f2c18080071c2a01fc0af815a855f12f40c68f290cbe063c9838f090886) (ReplayFast.packedGroup 6 0x100a237c0070cc235e46b68dc51b4505660ac806f097d0c76028808884633abc6ab865f0c1a18143308ea50aba0c7460c8c5f18de07fe18c848d0cf64d720acc0070cbe19846bc8d6d1b0a4b849ac410d831a5284a1b846f27b60ee434b80f502b2197c0868ee31c860f3438c858727e608c452d81a31b7504369ed83b9286e4edc38981ff0cfe04320ffc31b27b6197c330843f0b0e2484649848b03fe395c3fd86c7019603941188dc68e270c6c9ed83b901ea197c3308e5b0d4a4fcc1188a3d0e17068c6e5446f8c0a18342ae869701ea01c433486610e163b8c7428ee10e3211bc2998587192a06449f88a628e17197c38585bf9e2e19fc2df470b80e2197c26684bf86361c2c2c3867f097d1c2e302860d0aba03d47878f29091617fc32f8661063619fc6488e990a5e3cba2ffc5750bfe022234bc0070cbe19846c28d911b460c6c2c38c9327b64b821fcc0071b290636a50818c810b05b4042423180a203d40388088831b197c2668dfc82b3056415382a51d0905660c68ea0817b122c76c4009856e0b72003c661001202f49d180bd000e00243308159275e38820acc159000e197c1fc930707ca02f4a20860d0c0a1a5c128855d281208c453e939d26ae38c236ac7d30da90fe605e80090cc24ebc05e80090cc20fe234bd42901790fe66d583f882b3056405e4581856a0d4a05ec0071c4e160400380090cbe02f43858073292e19e436f86970cbe4c1c0038e2d0e26001c00480670cbe388c6fc93b71c6e03ac22180cb0d921fa43b48e1506de0e1471483db079211c42668e348e27001c00480671c464edc71b80eb0886032c36287f90d5a385401a83851c52010c1ed8de28e17197c00380090d2e197c05e9307000e38b42c080bd06fa1c2c1f2800700ce38dc7118e1f2812110c0758e15070a38a41ed8ef90d46003c11d470b8cbe4c1c0038067184e38541c28e291c4638b470f8e2100860f6c07580810d5a1fe4385944c8b7f133478943d187a238622b1ceb91d3a161c76340bd817a001c71b80070b7e158a05ec6df0b020df400380090cbe38bc70f84cd000e0f9c71081fd012a388c07580bd1c6a16dc6f84697899a02f233cd4d70e263a722c0c0071c4e002432f84cd294216022dec67f1e2516060038e370ac719fc71a43f9800e50da1e8c5871c010c7675785331cf506361558e7a82171d9435640bd83a638d2003c0090cbe063400380e101d602f40858e631d7a025c9ab8e6d063a353c128431d85863812085c0bd000e03a418e40bd87a200240c6800701d6038c05e810b0cbe0fe46dd871926ae3c2477144bd9d0a1c6432f860d0c0a157477085331a790fe6330865f031a12f41e8c00701d603a471f800701c603a46a6410b8cbe183430286611d7a3b9479089e9063619fc64985870b863c4464893070cf2157205ed4a1000e03ac00486610cbe063405e84bd1d61001e0c68007021650a4003433d86ae31ea003c0070012197c1e885631ab508062de833c82ab0d5c19e410d8cbe1a5a05ecebd1d3a0af46434007831a001c05e810b84a2197c2da8b1e817b001c1618e0a800f0434085818d01220024033865f0afe0554a4b871301961b1c3fd86e70e2e1de41008581000e245c77287191dc24c1c7718d630b0e0fe41fb8015002e101c0cc8255033e09a41368dbb01e602f248bc7130afe024432f86610636246c0ce819b122e004c080819f04a609a4136826b123e19fc77a40078b0208042bf809100ce04340858155292e1c4c06586c70ff61de436287f90d72063432f80071dca1c6472f8ee301364d5c6de8dba800f1604100857f0122019c086810b02aa525c38980cb0d8e1fec3bc87170dce0634004865f0cc20c6c48d819d0336004c080819f04a609a4136826b122e247c33f8006923f37dc6e58e7900be377a48bc6610cbe324c2da8f208e5701cc2a283d48b030554a4b8ea107a3042c0c682af8cca16f41b5833c84031b7c0aac57f021a063404880670cbe08041e980cb0d8a1b1c36487f90ff61fa435686e70e2e1de438782af0b0205547708e850e324c1c77193df07f214a41b992df1dbd05560c683d30afe024432f86610636324c0ce801304a609b4a09815527a63a620aac57f0122063418d819d000603f4330865f122e002403393df00fa16ec0af815507a11606157857f0122019c10083d302160634004865f0b023b947708e851d4201d49838c871dc6034c1ea80cb0d8e1fec3bc8529123e17122c0c2011bb60abc2bf809100ce08041e9810d031a357c2c0872b01b614a42dd83d51e1d357e1578201031a3abc2df8ece8e57026406586c50ff21c9433085c503e616f41328269059d160604c810d0cc2391a157c57f0122019c10083d301961b243f4870f0d8e1fec38b86e70d8a1fe4356810d031a0ee415785811abe0c6c742872b0e31357e302860d0aba0634048865f0cc2324c48d819d033632440098101033e170c1298df71abe09a413680611b96377e07980b68b031814100860d077215740c6865f1dde08042c08ddb9d3216fc33f8e928b0306340858201055e181430683b90aba15fc048806707a6032c36487e90e1e00242c08c8701a6181430683b90aba063432f8ec5031a0abc1dc809100ce032c36387fb0ef21b143fc86ad0cbe357c96d8f1706ee376a2c0c3b90cbe1984757942d0a66))))) (q (q (q (ReplayFast.packedGroup 6 0x8f4a2942318cca0dac1be866104620abc71d8e3d1cb637ec180891e855f080424681cb012219841ab80ed28a60fbc1e8806901961b2c3e9874f055e161c2c1857d1aae39ec180818f181618cca0d42af83963a647578301283908c6330856329324e620aac665021a0dac0aa823084a7197c3308c7b1902122c2c38f28831b021c32f85bf021a197c0c684cd02a908f62c1857d0632302a0aac10d010e05543bc819b81de014497441558cca0dac33481b902aa396c33f8e5682ab197c3308357033605546b08dc703ff068c5228a3903fe291a0cdc65f1e52372c24581a314890636332836b0cbe05542668ec082db026433386612736098a061c0070cc2368c6bd8d730b0e0c6c36e408787ce53b408680871d4e0c6c75c865f0cca0dac7278357099a197c3308c7b047a3c4a043c16d021a0df40e58091000e197c332866106d6030c6bc8e7b1cfe38ec03780f706360d5c0768909190231ec1f7848b01963a4c36284c90ff2133c37d81ed03de06840d1815f1baa36cc02c80868187197c26680c282e71b2c06540c380d61994086836b06fa072c0488661031a01bc0cd805101860c6c11882af0916395c1ab80ed19020fbc06586cb0fa61d3ca0e876902e63b62118cec102ab122c10040c3813a19941b58e9d1c7a030c0aa417382e64df20cdc6690cce198414a81b903360c6c11882530916395c5ab8dc684a7197c3308c7b16b20d5c1368dac8463197c3308e3f1b6e3b040d1848b1479066e32f8e9d1b6a38f475581a306ae122c522418d800e197c3308d7b1afe35cc970831b067905b60b68e7b0636043473f865f0cca19841b58e3b06ae31ec245941682db04341fc837d0cbe063426680ef00d6072c0488ea9063607f411886c70ff61b9c38b825304d24fdc0b6819f0336065c0828dc084633af47298f1b01da52ea0b6c0ef00de19a49fb81b7021e05b40ab418d8cca04341b586690cbe199c21a81b9099a199c14a86690cbe199433084eb1d520c6c78d848b147a32146478c7b16b202840f08dac821b198408680d501ba0634a76943704ce00840038d6f25ba38c20c6c10d01ba03540038661080636140c684bf1d4106362018231288a1c641e9810d1d0a4cec77180071b0a06340df80d101b2161c1e681db1b9e0c7403580071b0a02446dd80e501961b1c3fd87170112095402a826f1ccd0f3606881d70799100e08680dd01aa001c330823108063644746846f1c220c0425e8ea7097f246c13344bd9e2e198418d85b5183511be201818d000e364476881730d35100e11883d3021a037406a86690cc2100c23794930606099c0dc891b0122001c32f8d791ada368c6b98d751aca01ac180843f008e068c0728a3727f60fb4517446f821a100c11880d101b211bc18e846f0cd219840dc84bd063612fc2c39305148232046e89467142912fe3308e991cb6372c70c83010346289a25ec65f0cc23abc6ab8e7b1b6a380471e8301034628bc51381ff146d100e118818d0772043406880dd01aa19840eb877927e612f4010805104ce100a25ec0d101b20222201c65f0cc237b418d84030d9a19fc51e870b1cb5100e330848b0d4a395c6e3858703462902118d4ed02190636048810d037e4f8ca508e6507a606347718e850e323b8499d83770a6608c470381050806161c7508eb72926399c02380190d2a1fec363876701964f7407293028807181474294a10e323b8429980071b0a18342ae86690cc212f464a819114c63b240db8179142908c674294a10e323b8429986050c1a1574334865f027a38cc721848b097a161c7508eb70606068c0dc8a58831b181408694a10c1a15740c68e8d1e2e502c49094a11e2e075c2de418d821a52841e986050c1a157473293e3012206fc06880dd01b203543348661031a12fc118824d29260c0c1318267037209a40f984030bfe3a2c6ff8e3b1dce39741bb81050346011c07280190e26028a2ffc3011c1e37ec6d4853301ca1712201c0070dae100c7458d790a5617fc74b44038dae100c2ff8f0c8daf197c3308c1918be064451a4403800e36346b28d730a66068c51a42318c0a18342ae866108de08c42ff84031d1639ec74b831b0b0e1b5a25fc6050c1a157400386690cbe19846d18e991c323c3c2ff83011e5e14bc60c8c5f2962064418181b91469063608694a101ba036406a86650cc2075c3bc84bf1bfa099c0c68369017a0802490ce11060216d463744038602100c18d8e0084631984118891f8636370a237c0071af60c6c237491b81ea19ee01480210111063607a818c821b198408680990562099c014891b01ea037a18cc3190cf64b4248dc3f9122f03e406f4779800e368c33f8d9c8e27357435e434f806600a40ae418d80520084a0f4159a7f2029a086c10d294250dc9ed834e821b001c32f810d294250dc0c681590e263614771871901ea161c26683cd800e36141dc80750cbe0f34044805300a24fbc6e88a5a8e27197c2df831b0cbe1984389877919260f442c383011d311de6389865f099a1da62458dc106023a4a389c31b0cbe198460a8c1b0916161c9b54159831a5284a1b81591dc61c642c384bd09164f6c77441598c0a5284306855d031a50dc0868661063605647468e111e2e502c1808c1882b30634a509437021a4f6c0ac4697944e0ce451c44038cc20c047078e1907a2) (ReplayFast.packedGroup 6 0x29e04780a684ab024c12a4199812206620cec09103390f2e03683ca8147023c05143f5812a0fd21e4c06d07910f3e03683ce848301ac120423b80d608ea0a8c06902a10536034814c829f01a40a7414b80d2052a1f9c09507e50fde04a83f6814b023c05242f98c420be217bc62105ed0bee31082fa88d7187c23544698c3e11a2233c61f08cd0bd631082f484b3024c12c44658c3e119228bc61d0a2d144630e85108a271874289408580e202123e6c7f10fc91f163f887c48f331fc43cc47738fe21dca39fc7f10e7d1eee3f887ba8f6720043f3471d90021c7234cc7e90d311c1e3f487068da71fa436947778ff23892348c7f90d211d863fc87768ebf1d843af474b8ec21d2a39cc7610e711c8e3b087228df31d8437c47b18f661ec23d2c7b30f491e463d987908f0f1ecc3c346f78f661bda3e3c7dd0f991e163ee87848eeb1f743ba47bd8fba1ef2350c80d0d410e0640683808f8720343e347a9901a1f0a384c7a90e111c063e987008d2b1fec34a47058ff61c12331c8090cc51ffe40386628fcf1ffc33147e1900a198a3b1c8030cc517ee3f385fa8d431f842fd43818ec60e0200cc6a100311a7634e80188d331a6400c46958d2a0062348c691003112f60748067097921b60828069270d12360e0848c8f0303bc02893088ef301cca3547698c42511a3a9c099262d1976311865c8ea3188c97b474f81ee114205fc097017d02ee04b80ba8a43189429043ff81360ffa124c0730491091e039824684cf0264133425f8132097a130c09904c1098e04c82628e430264966426581320992195c661065519563118654893b197c24e449f8cbe127a250c65f0941126e32f849a82bb01c40ae408d80de023205cc097017102de04b80b682af01c40ab451f8c4a147a293c6250a4d148e31285228a4b189429246578c46195a32dc6230cb519663118658865b198419643298cc20ca21eac07507a902261f280888e33001c9c6416f82de509a38bc38b25f11c5602a92ea8e2703dc9e6470f800e368a385c0071b391b9e0038d988dcb001c6c846dd800e363236dc0071b111b5e0038d7e8d9b001c6bd46cb800e35e2364c0071ae91b1e0038d728d8b001c6b646c1800e35a2352c0071ac91a6e0038d6e8bff001c6c245bf800e36822dec2c301bd16de38a82548afb16a433b456382de518a25fc15f28c512f6a48807c891b024408081a1032d11be214844c88071f7439043ef81d621b20adc07102b50f5e2d6829286fb0a840768357059d0c0e9b78716847b01d41eb422f8ca6120205ec7a90ea1022604382b5012a19841a9935526b603540df81d503b202f4a49830326e208f413480210112001c1be8d6c817b08bc05e865f163d02f61179441010e0ad433080bc845f021c9d582b51d3e161c2e9822e87a312dc5bb40bd86a607649d580bc879b1d4c3c0408580a602121bec0071ade35cc9708d751aca041402381a301ca028c0cc86b9067b1fe4372431d811e039c139804701450916039803304890c6607f816102950bf614b825381e20b7211ec661290108060038d82818701a40358dfe810f021ca4b80c3286e08047138e1b1c460d5c332836b058201cc9a78e23292e38843338e1d052609ac536423180e64d3a100c0c3010e525ca50943683ff080c065c2c1117d030e043949700e6001c33380cb018636147718eb11d421b7c38c858703fe03dc044805300aa01449f782931b5e374450b41ff9dca030e33280cb06d6021ca4b866101863ae47278ea706ae0c6c64086df0b6a3c5a061c087019619941b580c3040208f40ff831b046203dc12941ff81ee19941b5949700e63a747578e3d06ae0c7471e8d570cd2197c33081b903fe36d211ec087019619941b580c3292e0804754831b046208f4129865f04af0344266425380e6022211ecea925e60c6c7608e5706ae094a118c6690cbe199c330805300a24fbc02b8dd1086e28f452083ed1475080636f80868187525c0038d7f0dbe030a065c087000e08040658d848403021c003820101963642100c201010e032c0038da3000e525c4928d7a8403095c043410d887a10fc79440cb81ea0acca4b866728be032c14b82d8819703d4039831c810f021c70f806b1c5e02540868e2706fa388ca2086611c3607141ab80ed01960804a1b8e37013210fc9b482690b661b6c132418d81324b3a065c10d010e389c70f837d1c46386c07681c51c6a16dc0038d6f1c62032ca1b80990461032e03585d30b9e0af429486c0810f021c0868ee30122390c0e0818d288a3b247588e4301da3a14035829f01961b1c3fd87170e32001c6c2806f1dca03dc11e80891d42007411842af8c6a4b4211ec29f000e3614037866903fa161c12a826904d609b47338dbb00aa4fdc9c4937c846303dc03786670cc24f34044802100a20a64132418d9d0a0634100d4ed27b5063672181c101223ba421e83e71d6203b4035829f01961b243f4870f1d420a7c035944c82ab12349684087810e0434332836b02aa3ae478b8e4f06ae16d4a294155831a037406a8665021a0dac043866102aa075c1188263040238ec6a88e5b1bf60c04157420184d20804246837d0396024418c835701da514c1f783cd0b0615f419e8d551bfe0bf411e43cd9d320cf60359368863339fc6ac8ec729720abe11e85b5260908f6100848d0cc2)) (q (ReplayFast.packedGroup 6 0x4c9c233539988ce4e5e17b93958e721e4a9c6c097005a007409b81b4a70f025c04c9385852e450e33a81b8a1bb00740178224a023450c180906721ba069c808537d81aa00b40ae5143812e450c83b81a720314dee3f086a90bbd4dd66fe8296a6e71f1c3a347db8fb61f828a2c7e10f7a144283cc0970132406c8a281a720f1381e21d8e06a6770074017822aa65738fc2c6508b8fc240be35485e2a03f025c80f933b211606948175149a656204280fd01f229141f639c907ca6df0ddc774536b8e2a0db23fac7f50b714d9e2288434a6c700b400e8138a6c312cc248535f812e4d7625581b8a6b71f34408535981ae033416c535588ae397672e8762a69f3a4c23246438c36190a83ec7f70c81407e83e81a7203d4cee0d081a31ffd40d60d29034a62f2c1457783a115c14c2e2cd824f0ffa505418f420f841e084430c530589964c0e068844ea60303e422752f780d607d434852f5820a3932979c095087a1dda0e9c2ab03a64faa970c0e701da3cd296dc0f104fe02ea4a9c6310d05250615882d88a2b13d428a4939928224e41d1895292830e941cf8940a59f186c966d4690b7148b616492d89e5f1784794c6a90fe53c96a2c84909e43122c1f94f1b84da028ca3894849e2f161c1fa4f138dd61afc0524f11839204140cb4f0da91a028a784c7b10ffd3bd604c82bb01bd3bbe07f81051fe13ba634a86ae9c9b01a47264ee780c614741154303853a0b3c1819484817f14942d485ab017d3b960e193c7029d3b8e26887ad0f5e1e2c3f7846b08ce0f642f886409dc31634198824d06513b7e3d288150f461f1c2da858b1db317bc3404ed1851a0b7e07880ba85af0b7c06982d69d9f12b4764c0b503793b1e1b681d50b01245e1b6891709dd3b0622a8ec09d8b1ec440a4ec1a892119c3c688109d7f11e475ec4ab09d104ee3458676826b04ec00f81349d7316d43414eb78b3a1ff275ac33106d13ac615d83509d5f187c3f04eab81e6113a754c68b1d4f0c3432c4ea5871608f2751c6f9035d0ede31087e0875b0eb401183b69d431f8435485e69d3f1f4439192b49d3b03cc05d4e998caa181c2904e9785c61ce417a4e938f221ffa748c78b0f7214442fa8464892f12ec24b4e858b2a3a12746c337064538e62cf8e389d170b8c19c83089d131f843e385909d0b16d42c74e7f86620caa73dc4a7093939e63e187829ceb1e2c25b8e6d8f5a1342733c4b3092539963c887f50c89398e04880951c4e397e22b87a11cbb1e342334e5b8c52191272bc7ed0c89394e3f784670be21912727c59f081d391e28185010071390e16482789c8304940d74e3f8f8e1f82192c7fd05ca50541924e3d85ca0c9271dc20504c138e604a808f081d38d6a348644835b024404781e1035938ce3d08e318fde1912714c4f50b21389e22b84949c4b1e1437a476d80d61db49f388751c474fac007823a9c3b025421f87769c37007c1124e19895a4c7c06f80970371384625284a09b0b079c6c280a29c1f017405c4e0b80be08aa703c37707ba38161e5810b0101380e022806901ca37fc18c8e01a7261ae26ffc1a7014537f6312822a8687010c07583df010102f6150835728ae02f41a14dfb81ce102c02481589bf312ac0de4df787b648b2028c051017113b62d6843689cf13b433784e69be30ad416c4ded814636140f44de981ea015c9744de7839e0c040a54de380b204da6efc67f0bc5376e06882d89bab03e416c454b808202022a3c485098d044601a8111022608f42a3854b0c310e361c7838d0c3137469d2823a9b9f0ad41af8dc29b970e241d74d55851a35526e3c3630ced37160fa874d274a08e26e1c0f905b937060d181e69b7b01c40ea80de9b7700f403e4db7a91a02926dad33706b136ce07a8d5c9b5b007c9844daba7264e526aec0531ab936a615b82d89b4703e42264da185524faa6cec2b505b936661a380de922f0ad40ec89168b7b07642de4d95821e05726c8c1571b1b00d497c4d8983d202946c2c6bb0df9360e36986bc9aff508c0f44c8584de32126bdc2e5063d35e601b822a9aeb0bd4398875706b135ce0a685430d3935be3d2848e9adb0a3c33b4d698ca6359629485789ac70d8433b43b1806e0ec26b0c4dd08a1357e10382249abb05e49844d5b829a52dc0cc46d58daa1a726acc0290449355e350872e8fcb015498442cb85961f926aac42d017535463af86629a9f4bf428a4d4d83d2133c23d4c9583aa056a649d42100f9324607984290175323e1c183b284ab1c6c12a4c85808e07dc051947104a916de049826b03ee16da640c66318f71d7c1ad438987120e1c30c4b5980b60a3c21880ba96af09a405b4a4785860d42522c6ab0d0129060299308947b1ffc51dc7b109a128e614f80e7008e09cc48d4a15881a1e1c3ff49e9821e055a492c457073e1192436c16510d924863298578923f4f941e545b7853a16da48dc08f2795056604781588b8b01ac2e2423f80d608fa484c0e527f5203603092f490130a7c71c46a380da1a8a403c1c326cd20160499488831f0aac0c7480380da50ba400c43d27b91a4e16386928ff71984985431983860c623fcc075122d1fc60e194608fd3070ca7047e7811e37a23f2c2a528011f7600392e08fa701c4980408180ce020203ec06700f901fe033807e8a2b187428a41978122065a11cc06b0471) (q (ReplayFast.packedGroup 6 0x3782a13d10d02ca465aa11d11302ca4672a0fd25f283b0f6c92a4ee391523b8c44953d18a3a4f42a0dc03d014a452e64986bc9b07069c6c15021a042452c0d29030a043069c0d09020a82f01d403890e702c6423aa09c6290d013b9618082ab1dc9502e2d680b50871502644e847aa5eb05f4240448d83924bd219ac45708ca1e243ce94150922068424681e7066a0c7aa02c7ed0e620bd27b4d4051e6a06947b45405834e06847994d83814a360c0955401802e0014702533d88aa4cf29fdc3c5216d438e0e18776828701c403790e2827f050c09f869ea7f300ac00d851b07654fde2d58676a7e3048c235527d82ca46ca8bcc74d0d5a08dc3bb4d7585c635d244ed3e5113923de8798f8b02ca45e244ed3f1113a01c489d927d061a23da93ec89d00e64824038913b01b6036443e830106a249f291fcdc3247d3f9e0378fe6a7e70bfc6ba53f1913a49b49f2c0d90995438e4b990e31e9e01c403793c982c23d72871c07112e626460378f7692e725cc0b2816720d525ce844816321c524f6013801b026d24d60b2919e924f058c0b29096913b227432988ed81b2132c9e4489d91da192c44e49038c6a4f92476c991124e23b448149279322036426580db27e624f41a8924d126a249c31c83c512e5249e19c8926926b0ce449a499181b601d4039863d0ba6156a49ec0d909964fcc4b8863d127a25f6345836892e70364265807312e625f426887ab257e1a04299852b241924f6198893d13220f149f8897293234fc44c8493da7e224f29f9c07524c54fc631393ed94761a129f4c5bb0d014f963408a3b947620529f0c33926724f7e1ac93dd8ebe205a116c01b005216a42d6822ca7b3129c0db53d78e620bda9eac16502ce41ba3d7d3210f5d211e44f83b2908b211c44f8844a797036c06782dca72b129c33b48ffa72a515241ac847106a0f1441e48f79052225c0a3887c91e301c403791111f7205948cd48ed91da23fc47b93cb11e1227e03a807327a5227603a80731132225c444889308aa13443d687af0f161e64987933d0746227c44e93d389fe15629e8c01b005208aa9e5c455267a13443ca87aaa793499c9e3c0cf08a14f0622a93bb264e4c6a9ddc123267d4ee614f85c48d471a8c11d53b7894e06f29d9c1f527630ab411d53af8df6079a9d6c2a301ce4faa78dc20b117d1bb618d826d0dda065c00180131e351bb637686eb0e361afc402800501454e9e245819c9e370a7478d4151839204140a853a5854a09029d1c06107694e6608b815c9ab7072408281a102c2356a165c0950b0e07f416585c4a70f1f843e3858aa6fb1f1c3d1450b8c3a1cbc39c86a10fee142c320536380e201bc0c1535580e6091c01780dea677198433b51038d1a19da848c0530115421e1d1907b89ea144283cc5f10be64e6283bc4ab09d5419e2ca84b320ce17d42f8858b20d321c434050678966165476f90108f7f1e1c3df50298fc21e1420950118966123a751c5b309ee162a729c5ad016a0a526e8c33906b5231e31088c691073e4c8f183db23c91f663dd87d88613220c18480d701aa0d4c06b887f067e229c2e985b524a125de31e89718d16195a4aec76326420bd24a7cdd10101237e88191dd0602485a46bc61b1c6923463c4879508e92306090933e91730bac19f930a916713cc30e92d0915f00bc45f4863a57e1a0a42ac11b08d117ee2fd879108c9214632287ed0b421eca418d08920f6068c7fe430990aa4df418488ad1062220c43188b311820bac31788b910a222bc09282f70e721fdc32248c1916618bc45c86450fda1e2c04b81b9036a129c08d88271181210e08d884290c721fc4a780d7005e22fc1af88d110c64e1c70588f490c721349b1886291a3253c06b802f117e0d7c1b18097013218942d582970cee084c46881b510c62132468c11b26c618bc25386450fda1cc43c5876911ae209c46f486390c6407c18d88d0929f025c04c8295052216ac99d49478f7a1cd2489c2e3023e0bda47dc2e305ed23d604b81b4906320c444148e9823606ea1a5c61b067e0d2a46dcea30cc5234604b9011203d231e97d876890630c24456883126c62134431824f114d218e04c907910c6068c0d2908690c741e404b80991ff20684814485581ae035404d8353010d210e30d87ff0ec61e44729483181ae03540128097036a06e470c811b094e210ca2a87370e721e444188947104e253a418c61b1061210e30d88d111ae237c2d3935486130c349c68308907f0fb42c5483ba72a209a418c5a70cc5209e22b846686130c34413830911d2231c47a82e505ee1cdc3c8933f11f5209e413883f1062049441d483f8242047c46b4827904e21540918862861320fc016830d003a04c49be80991076244c46b82eb05ee1cbc39d895d0c76051c8338308907f2134441802d061a007409880d7005e22fc9be883f10860bac04c88db05ee1cbc4bb9067028e0c044b8819120ed419e834831b20cd236e46f88db0322051c833497785d61ceca0a8321032225c4470c63b2661210e175883110860bdc0c8872f20ce41dca0a8301064120fe186809b107e128422982eb273221ea448c7370f22119a41fc2eb005a007409884a3094a20fc47082f70e6e1e4499f8976907f0bac43d82f70e6e1e4499f883f0136025c0ef846b1fe642442058890a73718ec0a3812108ea) (ReplayFast.packedGroup 6 0x78426b437f809e01d4949807106f644d21b1c04f00de0d8c1bf8fe111da01cc0389201226a48e49528dae86ff0d8c02780cf00e20194014893d190e4f1c1bf83db07ba22ec77290712212448c89e80eb1dc643cc22690eb0082101c21481c70786405a772c04f06f60dfa45dc0cf00e601c485590fd23ea482c23888ba86ff01d403991fd00ea01c4895836300ea0dfc91a48bb917611321bfc93d00ea49f414f893d01d6013c0e893c7095e0dfc772505d8c823e2e9a082f69dcb01d493b84e91bef036c06c868d06a136be220806503a211c4410800381d60a7c3bb8e4d0d5a000c03e4c8780ea013c038926106f6444a49ec04f00ea01bc7eb807106f63d9245dc0db01b201bc014927322763b8c2148299117624f433b8c871b5e1b5a49ec55f0c9e1a344c0892d25763ca4a2e437b88e2225a1b1c04f00de0d8c7dd807524c201c4037911308e20624a11883c86c7013c1bd83632795226694183df253513861ed83dd25210dee25784e927964f1c1af837b1f0e1104039807100ca46e4900913524f203a40b2847110423b921bdd3c711d9087e03a806f1fad013e1bd8899127a013c270821f07b641746fb84ef07b6417427080071f16036c0679065089941766cb928f09b64a226fbc37b113224f40278df7043d3f9e0fe85c4928f169410b82fb128e145a6fbc3db1f1613846fb84ee9f1749cc77b4df787b6001c06d80cf00e601c403280290cee44ec89191f51bee48bc075829f2352113494381c3080e16b4216843b04c241747f39214843f24f410f88ed80ea4a4a10fc37b113224f40278f8b09c2001c03a84db1e0e087c94d83df250644ec33b4275854a4ff210fc04f127a01c403a912b2366059407488ed043e4a0c021807d00e201d489591b30386059407480db01b21acc38081ef06aa370c91a835706a249da10fc55f127a01c403a912b06f6013c8d981c302ca03a403991fd11da036c01483971dc60f848e88771008207d43a687b90e621abc35987050e0207bc1aa8dc3246a1fa410f88fb04ea086a89dc0cf1285419697882d89fcf00f493a4fdf804e006c09c4f8f84e6452c3f34f8b80ea4a62270cf8b0d1a036c7c784e1279648e27c7d23f25453e2e067807300e2019401480eb1f160f6c1ee8f8f1fbe4a3c951913b255e3b8c22691d9237a101c214804103860f0c8324fdf8d1a036c06c807109c246e489a87e906020d4493c4f8fa41213849004f8b80ea4984344868d0621013e49e804f1f0f01bc7f04d978056006c25483ae809f033c027844c8e4f1c14393404f913224f47f394391b2e013a1e1c29f03ea09cc0ac80a707861af4a15823a9b2f01bc6cb404fa876101c27084db27b6036c067807500e201bc03280291fae3d947c08f8b1f9a070c0278677245e16b42168fdf05b209847a2843b1f623e3c0728f8702b150ee9ed801b005208b46fe92e4a873226449e8fe727b6109c93992e4a7b703649ed4f8f80e601bc14f829d1f1d50de83e88fa9f0f09b41398f86a83724b416488baa4e700ac00d86250765250e213844c927b22641bd806f127a250c26e9272a7f3012493ac26d02b149ce86d8fbc9b9b3734366525981b6033c16c50c580e601bc0158e1512c302243724943927a01bc862837a927324e44a183a112c1431686d8fb8927b22641bd90c5127948be0678419089943161ed839700ea431426e922ea18b01d4013801b219a507a49ec00711320dec476802b0036431426e84d909be24f40be92550766467c3128676927b24f41bd519f8056006c1d985a9075d4316862893d02fa467a917d0db24c5431603a80270036431493190cd82fa04da862d09707ba431427184e5219947569398dcf245d4336866925921b705f449e50d9889a16a42bd50cd800e00ac00d83b3075e18942be50c581d201c4013801b2516499c89b92a902fa070c9e8813323aa067c6bf874ca12f009c00d815f026d22664768898924f0c0493a437b86f601d449390c8a10700ac00d83ae924f01d41bd90cd278e1374865437b819e0dec1ee892721b2435c6b090da924f23b444c837b07b6378403786c1124e420c86090d309b2137c9fc8676a10701c403784dd20e242540c1907382ca20a2493c07121aa41cc8629097124e50c4a0d9082a863033c226541b81d2101c214900b1eb3068ca0d437b80de3d64a1b837b113a12047ab437b80de50c47ab43798a660ab49f593e7079e00541bd837928320c1417f86410d421faaa1bc06f1eb201c40c19409286313747aa48ed819e01bc26788ed286250ce2288f54a863133ca184fcb87b23f2aa18d431113a23b4067806f08a212047f0543191da033c037943108a23ee2a18c17d11da01bc06784511fc150be27f85208a6b009c00d84ad027104fe2bd857909fe1492084c0db019e15ec2d582d8820f0a7c032949b28ae4ee434a88750a6a14c4083810904721a8409f87eb0c82212297ac091121123b6476855f25ea4c4ca2e421f83ea0a7c02080e902ca1fa403e82ff0d5a1abc17b939f0e0a087c11d84f30a2150b6155837ea5eb227445452a580e244d40b291b89dc7147470548ed9dc623b40678075254a4bd42289292a5eb227497a52a587ba3b8c476889d019e4bd422892a48ab7114486b45578ab6181c2ab4ee3819e01d4771845121913b8e44e8ee29bc300ac00d86250766)))) (q (q (ReplayFast.packedGroup 6 0x4e4c3bb87010fe207a426784b52811208e16d800d00ea06848b247f38d5a01f216dc845038601c403a81c7225a3834009800d02ce01bc36e811b278e4b9426e84db0fe6060c16d81bd10452116067884508a122a6a4683ee908b004c006816701d200fc4228c930dfd2086271882090cb006c6ac42d581b6033c6e382d4908b133c009800d02ce03a40f487f380ea003481081a1033e033c00d80b9095201d403786dd1c5620848b3421f834e087a328c09303fa1a521f1c045043f039405241078da61ba2009c06f00ea004c7ea404f834e3622009c01300de01d40388f61001a3dec0b0804f043e041c23c807500de3f6c2b688a8820f01bc03a8fdb1f6e041c424864b0ace15ac422410780ea01bc2b68fda809f01bc03a80131ef63f5c2af800d00de01d47db83e30eea1fcca2e806f00ea13747ec865309ca033c22684a900e23d840e180731f2e362c36e890706023f0c6e78fab01da208433b8f3f008a1942009c0cf08a201bc03a8fd4801b033c0098451020e01bc7dc800d020e013c117436380de3dfa117c07500de3f540f1cfcb1fc9013e0f1836302fa08bc009c10706c6004c027806f21b63d2a361c4af12f1013e00981071321004e6d78107001a0d8c027807500de004c1008d811f6e3ed41b88fb909c6219436188211e751b0e36180cf00de0394024844d080e02940d18f6c90cb01bc03a8fb700e23d74238844101b61dbc1e785290a6617547e04013820e0d8c03a806f0026436c7a9482189ca0b6c33b465181b6033c03a806f00ca00a422684070b5a10641308fd31f4610f4152815904da0b647d542db819e10b42264013809e12bc1b1800d020e0b6c009807100de24f47a88f4907b211c47ad895912f115c603780650ae21b3c97080e51e7115c614f8de086f3110425780db00de1dbc1e785290a6615c42ea8fec85b7009c00d84e309564e440f14013809e25b41b18107190e19dc272818f08e2004a0c7c07100de3d8a009c00d020e0d8c643804f12da36bc33b84e503c61a343288441038e260449686290c8a15b43f986a9031e004a0f1c06f1ea9063e30d892d1042036c067806f00ca05f441e81dd03c621941bc940b26960b6ca0d818f1ed5004e2b6861b1042013c22081c7020e0d8c0328013129205f42cf883d0bbe078c1bc496d895e01c4037802b0cbe1b1470a84710fba25b2643c06f004e006c8668d6692f319b433a8c8709d5256603780270036188c32984790d123d6c7e885bf12b204cc1d1839f095625e42be89489bc30a947d04571819e19b433a84eb089a16a42b8490980e201bc3628d6b1ebe0f647b18f6709c6139432989089b5f041c1b1807300de3e4c86d8f4c8ab701bc0398d770d962422083c36300ea01cc083855b23ca436c8534909990e19da2adc55b0086041c1b1804f00ea24246d78de1099e37ac0e38de5216e3f7c0388075221e03a40cf8d7e9bcb1394271800700ea436c6f286769bd701d484790db233137869e38daf820e0d8c03a925f21b643223f4c3010fd135fe0b28d7f00f924262ad83df020e0d8c6d7890900ea43248678653190d36be2ad8043020e003402780db019e01d403880650052507c887922f03a2113492e9199080e16b4216843d01d20984829920f054a056413682d9243124262ad83df020e0d8c03a807102fa24248979073236924261b1817d009e194c4848c87819e4362484c6750cda12bc275848091db09cc053455b80ea0034083925306c642fc0be8071223a41cc8d2437b89fe147a083c10707b60034038837b20da0594846437ba12e041a116c29f1211041e08383dd07b6013c0068363019e01d4116837b283e114403991e31d9611c40e8844100ca20f48cb847901d220846d7898106f2517479485e486f7013c1b1800d07b60f74083822d00e623b40be8de1214a431c1bd86530952156c6d790ae91db013c1b1800d07b6041c11688bb88e220f21bdd3c7218108b600380cf00e2009c00d910d1c124484836817d08a2133c25484e521ca03a40e38131033e07a437f94210cee1d3411690ee820f00341ed80cf00e2041c2269120820f0dec027400d8056006c00683ae8027033c037844d1ea900360068363004e006c8668363009e23b4009837b020d156e03786c10a6b04247724107895201bc360927300e222ec837401391da013c038801308e24f1c837401380de1b0402788ed08820034939836300e601c464383dd0ab6194c9e3906f215237ac0e88535200e10bc210843121a20ddc77290b1012a0a7c07583dd00ca000c9f5815f00f24f9c08383cf002608d4a0c4535a78e14d2772cdc7279514d6038906f080e424c29a907e8ab7033c2ad4c8780de033ca1948ed80ea23b464390c89dc70d7c9e54c87801a24f686d836291e316ec19c895291db0d8c9e384e300ea01bc36e9273117744ec0a7453582ca03a47ac437f8e720bea006c00d22760dfc037820124e60d8c9e3814f89ca19da006c06f009e01cc03880650a6a11047dc911123d20f740e8847124d24f448e488f123360104074807d0d5a1d949c9814f0fe2003400a9179079d14d603a925e86ff00ac00d83af095a1094013813921710d8e1b1802b004e006c1bf84a909560ebc09c88ba86ff0dfc1b180cf0896109429a88bb80ea01bc7ab90cb07b6430a29ac36306fe033c29a844a8787) (ReplayFast.packedGroup 6 0x69c1aa8dc3209507ee26781c301d2001c06d80cf003611bc0fc93c50a861bfc35981e903de1d340cf8355016e0b747598d6d238907e649e8de723a9079e0e180e90292004c1ee83db001a00fc0af823301fe01cc9e384dd09ca11e40f381f9127a11bc8fb41f9899e03a400380cf00e6006c9e286ff03d2067c05c80b7085a10a48fc8e871ada04fa0f3c23309ba133c0e1800d01fe004c03981e7208647dc0d38dab1279079e11984dd099e070c00680ff002601cc032802b00360ebc203841503ce0b549e8804f1b624114823903b08760ddc238893d13021b64370945d1e021a543b787ed07e607ec0fc8801090e18ac3f142d581fe4124906821f1c0224f20f3c08f012a41120a4c013001a00fc119814302be0524449889701d2079c16a807d07b601cc8f980ff01b21ab49c98761127a1fc48419203077a0f042038421098e47fc24283f285ab03a41ed8877000e019436882d5096a194c18c887d0a6a48aa18cc0070e9a0c6243ec0650da20f6c43b803f000e03fc35693930fe2420c1de843108423b9491b91c7012a4bda25ac0e907ba0f6c01f80ff00ca4a348eb807d03ea1ab43579083272610843f892a1077a025434a42d580ca1b441ed887707ba001c06784b5251a2d6491d828905a91b460e180e901fe0fbc14f86ad28424e4c9cf87f1078a0f0471144b5838603a41ed8877000e03fc032865327a214d491583ef053e1ab4a10881b27d64e4c1e087f083cf0f6c1ee84b503ce416c9e8906283cf0f741ed807303ce48149e891f283cf084c074803f03ce01f225ac0e907ba00fc07f807300ca12d443e9205018e475a25ac0e901b240fc3a686ad272624f42659060863314d48e341e7834e023c0e180e9007e03fc03286ad0d5e1acc25a93930da21c0414f82ab063204a49f981e6818f023c063489787b621dc1ee803f01fe01cc03291a7230a46ec44b9033011e038c9e89177018f07d4063874d077a3ba244bc89727a245da44bc073230a00fc003806503ea420c21884211dca46dc8c8809506ee3ba41f740c783ea023c071874d0d5a4e4c9cf92f7029a0efc063823a912700340098143046605241ee83db007e057c07f807300ca00ac00d8893234e46148dd896d27a20ebc8199177083a023c071874d03ea4dbc8db4893802608cc00680ff112624f4a04489381d200fc2a186b300f921f6329847a82930f6c0158149094612a46cb84d907fa469c9459163250a11c42458d5a829311e426783db07ba057c6498149279600fc06780730056006c8c8923b2456477c07481c307664f4428491c70e9a07d46bf86af033e069c382904d16ae08720a4c15f029121de9398ef282930d5401f800710fa224c44b88770292049425e8e51237614d48c84c9381d60f741ed803f000e057c07f807d0d5a4e4c49e8c93251a3c7495484dfa33e137a649c0eb02be00fc03e86ad07b601cc0328c9327a2206c44b91f3234e0f0414f90e2992703ac01f807d0d5a4e7c9c980ff00e635649398c929ab30f6c8f991a7239a0a7c6ac4c9381fe03ac01f807d0d5a4e4c49e800700e6467c64984df2405324e49e80071bce324c26fc4df0ced35663f881f5078a08ea649c4eb1bee49ea119c00d02364d8c119800d02c620a24c8c1a703424092119c00d0026046c038806f0466060c4c883c110792646119806f001a046c038818310323e040398f9d0286004c4c883011f8e3e1c0e1807300de3e7406780651b9e3ec414f80ed02e61c0422880db01b2133c0f7835506a1264640c81c300de01cc7ce80ff01b6033c03283190db226449de80e501da3f847a28fb108de3f341b8804d0ca23e9c643c27f05b12646039806f1f3a0a7c1558fb11dc63f1a119c06f001a05847c04143801a046c0a1806f001a01c408d81811051052e022808f01fe070c10f80e50d7a1ae49e286990eee08cc0a5446f819e11ba4bcc709043925b6015801b085e0eba4acd13b24e6036c0678dc3089a1144212910292931054226493d83a224b6238814c90cb00ac00d8415075d208e13980a287334a041ef929485b70f7c77840138026003403a82db2332208c8c7839924b20a3443280cf003602e403a8e4b00de1b7477284ab089646c2432d259051a01d4725806f0dba3b9421591b0873301d403890e701fe01cc8c1811b282e00fc032802b003640c404780e3125a24f435e80a3014a09a4203886522ea1d340fa86af0d2a0e641d791a4927b01d481880e30236505c01f8c92925b01d48104823801a01d416d801310464084006801305b601d48cc8823033e01c487380ff0236505c039918307de1ab49c98de70d6a1cb43578705273e0a7c075803f019e006c05b80b904d20b3c1ad875f125a46d41ef91b108524692496c07300ea460ca0b8e4900de01c44969175050620a48c481831ad24ff2496c26903ea0874483c59d0cc5208e03a807121ce03fc08d941700e6460c1f786ad0d5e1b4435d80eb007e019409591b1104646941cf839b014a19448189189293e45d497b8095103a106c8d7482380ea00ac00d83af080e10a4052903085b70b6c4118907002600340b3807500e601c48fd912924660fbc14f9293103612d2493c1c30979241e41182db0026003403a807300e2497c8fd912901fe4f2c1aa835f124e3b72422c6530a6912d60e180ff02ce03a403286ad0d66)) (q (ReplayFast.packedGroup 6 0x4c0f183db07ba0b540fc928d0ca621dc03991f3001a058c00380c700ca1b44240922b2516042426c80c883f708cc00981e3001a058c06383e283f3031c00681e302c6004c11983e3018e00340f181631032004c1ee83db05aa08cc07f814301b601cc03284cf09ca1374271846f01d212048fb86d103f607e2240c00d03c6058c00980c7117511be0398065235646048d681d1088211c40a480032319078e16a80c7046600340a1801303c6058423f806f0ca6137c1ec8f7883c7031c119801303c60f8e237848083c70b5406382330286004c03783e31092194c0f1883d09ba11c47e783d91fd50f8e06382330c7e11fa16ac23302860b541f1441f88ae11921f1c0c70466050c009800d083e0f8c0b1802b00360ecc2a3889f0c9611fa2a3c07300de137c2a3852f1ee5151e4b2812311c9137e0378f84896b1e2c3d684d688df22ec44e441f801a05841f1c0c70466050c009802b00360f8c325884710690f8e063847f04650cd634092c10c890b5632980c708fd08be0fa93b88297167428b40c99b8e0c52063c233001a050c00980c7045e052c064425f8d720ddc97b41e790ea08ea064c15f00e601bc032802b0036097c0f38f9b1efe032420383ae83cf097c939839702be420c20381e705a90c6678484d685ab011404780ff00e601bc03282d51ee63e447cc81c3034e039410f843b06ee360c35e86b90d7e1b4c9e28699067a1d843bb8701025224f417383f3053a0cd216ac09d00de01940648f7525c20a7c16a81d11f061374a0442d580ca011404e808f01fe01bc18c86bb1ed20292064c045011e03fc0e180e50192087a12fc15f01fe0364039806f00ca097c23790831e823cd479b8407012a10ec1bb81c305aa3ce4076829f0ae20c642388f011e8e0fcc1b1c4dd0a8d0b5693981e684bf12d4939815f01fe01cc0378fdd1f363dfc7a1843b06ee070c4b6825f1f5e0b540a686e10ede0f3c29788451fc90b5603784b508e23f8ca04896d24e6137a12fc96d038601bc7ee843b012a01cc7cd927302be03fc03280ed053e15c49de847106023f14a048df7233e19da0a5c22f0056006c1d7822f005638549398143083a107c772825e81931af435d93c50632053406483bd0295097e40d822f10ca031c0378f7f045e10842038865018e01bc7a181c3018e057c00680ff002601cc0378065034e03941f186bb06323e6c14f8fae845f031c119800d00260b54117825f278e057c1b1865101fe133c26e869506e20134a1881c300de101c20d862b018a11040278f468c5701cc03780650c563e440a58f388c57070c07f807300de03b40278f370c563d1a34ac1c300e601bc7ca8fa91f9e0a7c076847108823932328c06f1ae248bc0158e15019e0de6228814f89c6053a12fc0130466031c117836305aa057c00680ff01b601cc037806500520de47be8f991f923eb40e18371009a03b414f831927421aec34a865103ea3e947c486c304be3dbc18b81a11e211b0e13482831bfe3d022b8c1c301da39322adc2250a490de600984b50466031c117836305aa057c00686d9278e12d41b1815f00de138c26e84e508f20de40e181d11f050de63f8867706ee10ec06d806f005250c420384ed04c220041ec83791f0a1b0c7c1437980e601bc1bc855b1f3d0de61bb843b00de01940a585711e8e11c41bc480180e601bc0328f951ef2052c79e47f180de19c43128d87086e24e236cc43b01fe01cc03793c709ba20846cd8d711aee35f4315c1d108e203b414f8e4c898f188c23d44b581b603649c7808686c701bc015809506c63854372436386c60254067806f096a106c6c7882108a112d6067806f08962074410881f073e361a1b1c091011e01bc79943198db212d4a4d422f80de031c16a80131f5e08cc0a1800d06c60c6414f80ed045e194c0e1815f01fe019440d84c71a9a01bc0d08f70898f1bfc37d93c50eee12d61e0814c85ab031c119814302be004c006806f05aa0d8c11781c30ca6042492c93cb027e09a41aa82891e8601140d380e51b090c66039806f1f350b56037814905aa079e067844d08a2496427184e50b5a079a16acd9f07b2361a0f3d0c50ced052686280db019e194c6e1810908a215ec27186252205031e119814302be004c00680cf0036001c1ed814903ce031c2378e45063246346aa82d51dc90c66039846f230203fc0678318818f079c0a4801307ba0f6c006803f000e057c03980c7230e460481393d12106038c8b8840712b23e3c8be40c783ce052400983dd07b6001c119814301b6033c06384b51c8a46b43298dc3021211442718dc6896b001c939913b2106109477240c783ce05241198013001a12d406380e301d640aa063d083080e057c07f80cf018e0fbc3569393127a131c6b09036818f0f7401f80ff00ca40ac8c980c727a245ca263c0ff07de1abc35d83dd007e019406380a5034a45049e8914e896b079c0a4801307b60034119815f01fe033c8c6831987de1ab49c9893d1ac246aa0f3c1490466033c0f382d589c611420f3c14900260f741ed800d02be08cc0a180cf00ca079c3688451038603a401f815f01fe036c015801b099e137427281fb03f20ebc203804f05aa24f46f390591b9e413a16ac0e901b6033c9e285430dfe1acc0f7874d06aa0b7482893d1207907e60e180ff03f24f1437f81e903de) (q (ReplayFast.packedGroup 6 0x3db630a87fa9ed711547b4c89111f53d8e30f934e9ebb187c7ae87fe9e133c242dc4f618c3e1d8c3c68f5fa67e34c27aec79127753d669cb93ba9ea7170c5fe4f51842e1eee17182f488570e942cc861f0ffe1d8c4b687870f761044137842a9e9b129c40d437f86fe198a5b4c59716d12ce62cd859916713d2640081b89d2f3a5c3314f479e8e16942d18b6a9e8f2e442d38cf696d3166c2cc8b689e8b02843ff878708213d0e0928e2da0f238b270fc3391c3d3d060928f3f8ffe4bec17b87910bf211a279ec5990b2e33e225ac4b508d53cee10982f49e73421484d81a3201d1186230849c9e6f188471a4f3587160ffa63dcc7b102d3cce19c8c429e23115c22a8d1e9e1b13d42cb92fd0a253c2617194049de313d42cb93869dd304947314ee58c7a1572771c6330976501a76fc4b71a3d3b2e3e587bb20f53ace3168e349d0f0ac41334e5f806a10123cfc79f1cd9394601a8023026d393617182f89c97048c17b402b80561012724c6230d1219da714c5971c51391608d8ece9c7f18d419c8682903b20742f585ed0b224df424a481d8ffa3a243ce881c9c7b084410285209bc32f6c6f08be29c6718a47198d8e9c6f0e5c28f4e2f86722eaa716c6450fda1cc43c589809c574adc996933e9c4722fc2ae4e21a80a517270fc6a711f538366ff8d3e9c13397c6c74e018ade13fc6d8437b8ade0dea6ffd2d31b1d37de19887cd1bdb0b841954deb8f921f5c2ef4de78966363ca2c8de58c624fa26f0c89317b936c631e85529b5f16ec6614daba6420bea6cdd2b71a05365e25992aa9b1f115c8084d8988ae389c99684649343049409189a09b0b008c11544df89be06226a8c2d3053104ee311813a86bb35441ae4d83878a14da6c0c125267d35fe1d1930e9aef4be42ae4d71824a07846b5c4b5267d309e3108d2b18ae16746134d698e7223ea6b3c2e3024a3e2c2dc4d5b9d0a16d46acc7c710261a0a6aac3ab044614926a6c12508aa295266ad32105ed334e30d861f17c9324e2dd8952984f1d8c99088fa96b33a142ca8e3e96af1fb43204a478c3a25b243bc56b10ed264610482b904cd25b62cb896c9303119c2fc82f692db13d474448db8c3e049446d49658c5238d24acc59d1a9124e6a34945c923716742ca8c048ddb0a84376490981ca37b2476c17729552396073891a819303b406448bb8ce24dd2454c08f2759074e03581d28857165c2154899808e23b244bc3dd1f9513862708898912716d4833487d839a4e9a43bc597210d21962ca8ede909311549cd4847808a37fa24bc45d092d2016153880490070aa44014845894e127a10fc045043d14562cb8514907b1654751483586724ce2414c1d9148d208e0798d548fcf038c3f347f18122197c04a8e2f260e38b40498e21292e387c6138e370c1a18143f8472185721c82400c8010176208601183fe903f14cc264481d8bea125240dc49d0c2e0cba40cc091012638f2400c0d304c200dc1ff47f18a6615744504753a6460bda370c1af024a25a236cc09512fe4adc4c346518ca221e2368c21704f519462c986510c42025404786c38fc21e1420746518c42164c04a80930ca216a44ab8e3f1d091a8e96482788ca319443108593133638fc34ac09501263a12328c65110e616b444746518b26024c047821704f61c8c31086628c57179c163836c8a8f0acc12545398066007c115453584060922283c6150ab113960b2942c89bf056c6ca818a86fb09ac1be44c9a8021a8a240c1d9099111be0fe93a488570e9428a44178b2a167c2ce8cf687e716845b943ef932240d48a643e381f2139a116c56b04590e262dd85b519a50b562b28ae884bf03d416e423395ce08b62b68b2e84530e941d18ade81df15842b5856919a9031e82f8fd1007a031a028c0ef00a107ee102822883c718641c4818f8a0e00e20c1c32f06a5052629f823c828708243a940c781c63c3403e406583aa0d42027c5bb0d06204439f87c5060e17dc29c401b81ea0232009c2e325a1003629993b0800f01c40098007001a006c037811b030643ac0b38828803701c40378f648027001c0278013019e114403890e88027013c038806f000e1b140a18013001a01cc0c7803f07b60f740b381e30036101c0fd8065278e43ec89c90150ca614d410f88a9220d0196203807100e601940638425082e43e4893901321be447c0a4808f087608b488240c7880e01cc03880c721f644e480a90e1083a4f44047821f020244c412f90f083f7006c0fd896d0856031a0fdc0cf08a2101c1ed81e302ce03a4038806f0d8a03640398065018e43ec21884211dca44c4883809508760ddc14f83ef0d5a1d843bb83f3038e121426491368037033c015801b08960ebc06341f9895a06f20c7c06f000e01c402793c71ec503260d38822809f001c009800d0192063c1ed81e3007e138c26e84e5099e01c403786c5019e19dc410913b21ca449480980e902ce071c4c4804e83c701c49398e08831f0324038806f000e1b140a180131ad6053c89d890882131af4383821c8193001c0c78013000e031c6cb927300e201bc3628143001a046c06d80730056006c014803f07ba44e487d865321d24f5407483b327a2142487881f50e9a1abc382821d04d214d4883826b04c243fa063c071031e0f6c890400780260b540f183db03f2469c0fd82330286) (ReplayFast.packedGroup 6 0x14642ad8fea9b2b062409b455b85e604dc2ad83651bd2062469ec0711c19156e1a283471b2a386403781888a330eac0178033026e14641b2855b1bd2062228cc137095a0d1c6ca931d204d118e71e8f3683c714642bc8d3d1bfe009c23181e29a7b00cc2318d3c9f4b379c1944f7d895a06da0f1c62503c601cc03a80db0ba615727bcc4b727813cde79b8dfe9edb1a3c4744f61805e3faa015c0cf0055156e0ae80dd264900ae0158f60815716a40558037004614042ad40ab895a16a46cd80ab080a3d86228843297df06f404e902893a32fbc4e88bab1e8a117498d4f5f89ee16cc2c64f4d967e2fe45db8bf7059216cc91e4f4597f212c45f74f41896e12cc5f34f3781b60982799c56d151124e630d89389e5f169c5eb4e0d86560cb404c8de69c1302641964dff9fd6379e17882f30071377e31093329b570b245cb4d9b880a10da6cbc0f308a135be5b58b8d245a32fa481c5b5120535ae1c283fe9a9b0fb43ad4d3d8c4a198417885030c3134be1f688928f3f12c43cf92b69a4f12dc31985b50d0134562ca85a1170933262ca8fa496db33242cc859b16d933265cb85a719f932b6198858d049a0cb232dc56f0cb52dae2ca8b6a993712dc6544c27a7be1a0a38fc5b507da4b2c38f86c2963f326c71f8c3694cb147c7b6852694bf3cbca2e4a4fa5f2156250bc0dd03b24c924b3cc4305923ccc7bc48e98c4a16a47cf48919c7e0ce49ef475b8ffa1e743f087c7096640442fa85f10b22501c38fc24d1fb51c766d5871e8d8716d42c585ef0d050be644882f886bb18843b187e12642100c17c835d04f5103e201875b06b10d7604e88e8814302841ae840f12ce1b0c1c88e7b0e39259e256835d0142103c4b3849d0c2e0cac19881b702363b04613496787ca02845c8835d081e37fc3108fab0ec61ff410b93210f3a363c3dd8c608e3b02845c883e50c421ff43ce8d8f163d107630b8e7f2891103e5c8862116e6345410b841d094e3d342078f48883b0f946cd8d0c881f12b44b38b731e9a1274681824d0c2e0cac1989449263a203c77a871d068e4ad4652435d81422e445c68d41042e40aa050ca65081e0e5c31083e506ba2dac0508b8d14be3d14679435d94ca103c1cb83e50b52107420a83ab1a4e0d745278cad08c204e42d08a17024a35bc86a4a4f86ba18843b1878d072e3d8c6a6846a86bb18843308b7307e6293c66487ff0f661ec43eb8d2f1a36382431081e105920d746ef84d49a5f15b449c4d278c4234445c68a5f0b423d0265bc62f1e6d299620783850d8616a42108a64995b0fcc2d08b8509661e7c6c74a65870a101252accb71b5e365a361c3fd094e3d247a6440f9bce18841f28d3d14ca02863618b6b0c420f943b187ff26421e343c3840f024a4cfc52a80a116f5295647d8c3c881f1ffc3d88f6f14a90286050840e8d872dac5b98cdf149e02843614a659a7a349c6f38661094a16a453283f3195a16845cb813b142e04945af81e11ad62dea656c3f30b423d0c50b4a659bce349c69e84a50b523dec70686210cc21d8c3c68cad027629940928f5e995b34f46f38f7b1c1a18843d987d70ffa4afc3b1878d0b523d841bd8f7d267e32b46978b7b0b7640ee16485e29efb0494531903b1bc93d8653281251ec138362d486211a360dec3fe8d19257e3df46f24e098276329269ecde71a22297c3108b8d0b421d8c990812511f6319a693cde708020f9469383f30b42285c0928e089a4f16a469383e51ef618848218d3d1c19410e69e8d1a9f4f046c0db4d9b8ffa1e746cd4de79bce39562538f4d1e9216a42104de79f4e100469386250cc216a425686771caa0fcc6f3868b1f4b16845cb4de78d1e0dec1f285a1170a379c5ca4e5587ca39543458d1b1f4a34fa72ac3e50d1e34f61bd86210ffa4afc3ce903f1b1e34f472a8de4a07f343481a8d189f4f349c7bd83f30b423e9c5c24d278c420f9469a8b8d0b42349a81ecfd9036d078e330803905e2078a81dc4b714a935be25b8b7a9a4f35bc69350378e621e5a5b5c59f0b422daa81ac4b31bc940ce3cc87a09adf11743ff84bb1add2e462d0859d172140c63168f369aeb0b2410b8d74816f016405b502b9d2e319a76fc4b31dbd409e9748188a04b085c53c5021970e3d44631501598c60ce465c5013896620d27f6c217150134a625d84b31a513fae197832b0576098266ac61b19a93f7e305832a9fb70cc4196475385c6047c3a981ae9fb3046c47d4cd59e6e1d8c2f98cd48ebb1bdc3ae4fd381da08ba74bc6211d2d3f3e19c92d89d47170c751887112a53f2e31087b29f930ce46ba4fc788ba34127e1cea310e23e727dbc21714d93ec625693449f5f187c3d94fada5fa41ea6ffc61f170a37fc5c64fab8c3e34e46ff8d409c47182c7114fa98246119a7d3c3e51c653e9630f8e331c193e8e1d28f629f430e8c2324f9f8cc24b5a5fec79d0f862ff27cec5c30c621a027cdc4571ec5395e17187e31cad38b60918e2c9c3f078470f4e09970a38245c64f998bfa18042a94f9785c20cba5fecea317ee363c5fe4f9588e2402a7c8c24d1c513e3e9cb846a9f1719d4336847909d13e2601087789f0f12dc3404f8388aa22427bfc5970b362d0a7bec4b71a053dee3148f369ef34f7c71f4f758f623dba7b9c4b7280d3dbe25b84d08843129424e86130c2e1fec29284210371)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264c33a84679f4e119a4c9d0450a420b8479d489f80de18f444f8b6c931b188406c8b6b0f66198c407873913263db44c540d99efa16a406c44359a1a32948098c4a86c30d844c6855f0c422dac210c7b30fae156a1b0c5a9095a078c21a83611eda10849f289971abe14941d48a559bce191a4cbc4ad016206e2323c32f1d620caa21acf7d00de23a432786470c9a12b42d481e31eda357c29283a91e6e265c30b8de7278e10d24cbc4ad065e3fac15d803300ca4c748138e18931b01bc2b78621131a2dac4cb8519095e2c7a4cbc06f131a11245b5856f0abe124431087b3101e265c2e78a65132612bc19c8a54931b01bc310898d06c212bc5ac85a114fd2d662b78b1f8f66203c532ca650c6a20d46d7868094cb3794637498d892201bc2b788e90c9e26342d4855f0c423df47b68d5f0a4a0e5c1d48f370662265c3c587b3083e34524cbc80f132e2e145af901316a5265e40787d7132618d434192bb1b5d264e630903518dd26362e782d7194a2dcc68c82c90b76488a34ec1231eb11246037869d0d1623a45328b27205618843d987fd101e1f0c2da84910e3e263428c84af132d263631087fd0f861ecc407899318b60b8c31a898d0d0625c41988fde892301bc34e868b11d22c9c2da862120561ecc4078cdb186e18d44928683095e0cc428c832d19da0934248848b16b11ea63d487d494cb01bc2af869d0d1623a481586210f661f5c2ad8b2693170b8c3dd82f710ab084c08d8f2f0a411a7634e902b0c4221543d987fd101e1f0c4c58519095e16d44cbc6810d0e17bc656498ba05616d458f871f1315264e66d871f1a0d254e815806f0abe15bc3d987fd0fae203c3e189530a3212bc7ce8b2492a716d42f0899716ce1c7c5bf48558d3a40ac3108b8d197e1ecc3318763101e1c8c3c682c912a6215428c84af106a319a42acb8d197e0b246888cf320563db43108d3508ae264c126827704f2084c04e85210a4619d41cb88550375264e310832d066235ba4a9c55f1d411a760378621132616543d9880f0d3a0d84257889d1f3a2db42da856f0d0218d4632469d8b523df434e80d994ca2db41d480d901b60d4479b469d9efa01bc31089930b5216543d987d7101e3db42b78d5f0b6a14941d48f370662254c65e869d1715264e5c68993197e0b245b685a10abe15bc3d98d450fae16ec2f04b6d895a16a453283ab03c63eaa4f9ca79132f0b2456a498d861a377c09189f2892318843ff87a508ae4b1424884bb19c9262e6588e3f18b51a7616485a10bc512e63eb87d50f924afc34086870bde3b82037c06f013e2dac2dc8cd30972200460044b9813e01bc2dc8cd3094e14642578b6b0d3a12e45f149258b6a18d434048438b6a291234ec843036d16e6037809f0b722db434e862110031ecc3d684a709a212bc0dc881b1002127a3fac35126491a762dc806f16da188404f84a70ec64c8481e8c688b73027c0378b6b0b7117261cf930e8b73129c7d38cd48a33129c72a849e89fb12bc42244fba59a2eaa25cc5b50ffa4afca0944658ffa4afc3e1871e88b7048c413441185c6377a0e6c2130a45065e27f852282ab09347cb409f80de027c59c815517b22f2c5f28bfb032e30220aac09f00de2ce466981cd02aa4b345d241559672334c2088155259a2e720aac457073e055420f83ed0f221fd45d5445988ae0e7c0aa841f07da1e2c7a28e6c88232ce49668b9e842b0ac41b541cd813e01bc59c8cd328d216e45d0409f80de027a0cbc45707da05561cf8465081a1e143c7411d8c5e065a04fcc45023a18840e68b6d0ffe198c3fe87870f221ec439c87c302aa33346318d3f131626345c38cf1073e0b8c7b1846b2052134420685f508b2116c093809f087a12e417a821504de1a642c685c927d5055631087fd257e1ffc3d2904302aa41346c78cd682ab188467e8c3f0eb618d425982e302aa160c34041cd96d63dea08ecc45033e40ac08e41979cca107a08ec621062e1ffc3c387910f4a24946348cf5199e26644cb8d951a6e351c82482e3073e18d496a92d107da104428c81cd09fa13ec022811d032e1bac34e49258c421ffc3c88cb7186e30c44928c5a988b18846228b651a2625946874d1396ca18847bd8d1b1a9a33825b2cb650b4e16645b94b6599be166c5b24c458c42344c62290112599363e1f68d8e9e5f19d40db4b3996723cbc5a2504d873e3e6a825cbcd17b637865f183ed1bc1412667a8d951a6e4b146a35047804200dc1d74c97992e0e7c64c50459eda1fec2904e358cc61ce417a85f31c69410e22b9360a05740ac2cc859b16cd40ae67985a71719404666d85991a2137fe28185011bfd3eae7b685a90a3e14841d482071bfd0fce2ca83f29efb12b42d4802301620eac6cd404f8c6a013a7b6c6150a063faa79bc32b065a38f41788f36886b12b42d486250cc218642028435012e379c06c80db06a1386609b81b69b2b34dc22b8d128a3311a4689406f80de0d84231c4cb0843035450b43618b52108442241e3812e026c0669366815711547b1406f815611ec47481e31eda3df4231836100dd118e1d583a90b5238f4231832c80df0eac28c802700de01c46ca45198a32035406b8e188a330eac1d485a908c6379c19741e3815611ec1d583a911d23db47be851906c238f47ef81e29c7b0094706455b8b6a177a28cc3ab0752) (ReplayFast.packedGroup 6 0x2ce4438868684ef3b642c640a1814200ac4b38277113a265c5a98edf16be2d9c3108d2f18092d9e3d98d4d101e20d46354b5f913a339c5e986330c42501c19c8c3896a7347c76f863317ea1884a03833918b9265e6608c9d1a5e32ca215c3311bd90f461f6842a84ef00ac4b3889d01422d7c1e8861d096609dc5ad8b7b0c66501c19c8b5284ef12cc30e82c916b61ecc4078835187a2eac10b8277049a315c400cfdb28910f4601580a112ce2d7c44e861d10020f444cb4b5f913a2d9c30e8a3c969712cc30f87b31696203c76c4b5b8c3a1ecc3fe880f0f862cde25984f50b6a2cda5a5c4b30f661ff440787c3166f32b434347fb8c3a198c39192b50b0e1fea4cbcb77166e2e12400c61d0f66203c4008835189e18cc34085b518c1200630e84b7100234824b3c02b083a00ac05089971dbe259c3108b4b16b22d6ca03833918d52d6e3108edf10862d66319863518a52d2e76f8cc119562cde319884292cf2fac60286330b6a1a0440789670f65265e01589970142131459b861d095a2d64198832b065a0b841268b4b06721f843e38b6f14ca2d4a5a5c61d16ce2dbc5a58b5b16ba2d7c31a8b9096b30284262861d16b202841e89407169b18cc31a8b4c87a312cc1e84b5996b22cda5bfc83516db4cd43dd4b59842e12b40db811b16d92cde7a08b7f06620cac19682e105e2098415882bd173a38bc5ac8b36973b2cf430e8bb717762e6c5da8b9189ea249422e935a96ff2cf47a0861d280d2cf6319863517452cde27a861d167e2cdc59e8635106a16d422e880f0f921f8c0aa8b3896df085c1ae4b6d8c3a0dfa5b3c4b319352d662da82c924852d062da8b3b9ab22ce627a858c963f0f9c6bb4a6589ea27de2da858c8e3b0b249f0427b842e1c7413d46a3894e3d2424f40a18056028420ec5951721028620e84630d46185c32384630c2e0cbc0a1824d1ec2182422f86130c42129c0158a1707ce127c6bb83e501423a2427b8b2a932f165c5c846a388c6185c32384630c2e0cbc1268f61083a18842538a17093e0f944b680a0883b00ac3518c0517be3dfc30f87b3101e00ac5f5841d08c5264e09780b103751a8e01584a71236187423186090c26185c22f8f61065e0cac323824d02860aec1988a170ba606dc0dc849f1aee046c04e83e513262a1c3518ec116791a8e16486a293272f8c7518be088c7118c73d49678c3e2f7a4a9c7d90bcd240e39886e28847384421181b891a701d406f48d1842e2572206c3ed0819227e0918410883f0fb41d2841f0f1e1f1c7c8832e81570e94055489d96d23d1a42ac61d1e191c7e09193968b7306dc6f181b88ab70b0478d44d382463e3a25cc3ed1c550d8622a88d080570d840154465822e52aa22cc2c9159d10d681992b683c7058426940d98c36259204fc2c915a501be492879b263500ae04f806f0056157c2b781e30d1623a45b5904b01b22f445ff8bf307da3d4c5fe87d50bbd036621a8f4517ae2f2406c8bf8886b2dac54885b5096610d422c8bd50c624c5221acd2f177d078e015856f0abe01bc0f188e90c9a10d45ff8bb917ba2d042ca8f530c3e0b243ed443585ae173c21a8bb717f22cfc2da82c9248110d616b85cf096610d45a28bbb180e0b242dd9240886b173c2da92b125c64a9a0f1c02b0ade157c03781e317fe2f7430f895283c711245b582d70b9e3d342ad8bb1179a2f5c30f8434805701bc2dc802b17fe2ee45ee8b410b2a187c400402b8b7211947be85a9095a078c01583a900de1c7c59d8be317b6234c5d983f30b6a0b242598de70972178a38fc5b908ca01bc30f871f17f22cfc5db8d15100316d43fdc2c921151c7e259889d16d91196232806f17a211940378bcd08ca01bc5e7861f08ca16e40378b39176212cc3fe92bf106a2e7a232c06f08c918ae73a930e88cb101c59c862b17fe2f745f9861f08c918ae2038b390c56156e6f08407167211642ad8bc88c572f6c30f87ff1eea2f9a2dcc06f0d1623a459c85b9178a2f445ee8bf3073e2ffc20f878f0f121f1c95f871e8b7316e45cf8bcf17ae12cc48145b9967216e431584591bc118ae6978bc88b732f6c5e1839f17ce3d04399930e8ab70fb430f875a81b30e7c399841e80df16e406c806f0d1623a45b587fa8923349c586406f80de036434588e90922156c3108b6b1001156e34588e90ade157c5b586210f661f5c42a855b0c421d8c3c687b3101e1f5c345903f0bbe0e241cf862b1f3611ac186812313ed21562ad8afa8c571ecc3eb862a8ff7188433187391eda1fec1708ddf10aa0bd241ec05d0375146622e84b1263510d63fe87c30f661f5c21a83ed107a4aec53e4435a57629c206cc0d906c3118c28c40d986c2124421a80d909fe227c4b3498b873e3d8a4b3c62116d6262c4b385b50ffa1f0c3d9880f0fae264c5ae8c99192e40a47b185e30bea09b42c649939c7e40ec5a7496796de328c2da8966931718845b587b3101e1d6c25983ed1326249461940d9886a124406c898a8ff73db47f587fb004200dc1d78522931718845b587fd0f861ecc407898b132e18c42e184f7195a1a0a4cbcc5f196a26362da8e3e93171d6c25983ed1f3a327c41a8c3a81b30d8406c402b9efa12b42d4802b1bfe147a21ac3610922263444f8b6b0c42198c39c87b3101e13fc21a8993131631824c9c6210ec61e34331873908ae)) (q (ReplayFast.packedGroup 6 0x50e40d82e1068e050c231842b09ea2e5c6988d3f18e2331425d871c8857187421580a112da4b42231c2f30c2e00ac2558e7b0942130c04d87f501b6111e24885b882872dd468d8c4d194e050c27a89f0868f18745de8be518122fc45d684f50b6a115431983468857348c22a8582828734145ba8d1b189a343c22e8142883f111c1798964868f4d6c71f40ab8b66360a04ec09d113a111c1a3842b0156028430e84fd083e118a27ec72319d510ae1a3842b1a621154231442b865e0934195833108561a8a1a3cd1b1a0a18cc195832f066209345a0409d90860d1c04e440f8c6613d430e8be50b6a1a0428a881084f318cc27d8680813b13f46628dab172e206c01584ab06560cbc198824d03720274207827889fb206c58586d1100202842da87fb0c6613f23fdcb7d0ff632ba400c81b19722e1c69182c90c6616d45fd821710021a0c1988329049a3a7c59c47fb8ff63d8c28789668da300ac195832f0662093415d86d1098621141f28e290f8e204c75c896d8c6618d462c48439086259601586890956198472481b90b7210b423c84ee89fb12ec340880f09fa0cba468c68908f23a9a3cdc3390d56324a368cf611fd64c7c737414389ea18740a145898746331a2c1c61d18c61b44810451593a23132231cd1b1f4633f2055cd23015633c2223c02b095619842d78e4887d718743f087bd1ec6145468d427788f20c3a050c4571f8d01be22380de80570fac01580a11a822e242cd806f139a350a050c02b07d62cb4015841d07d600ac3cd861708c6028476f88d105c225944b684550c52186c3228e330fda1fac3e487e3257e16242c1827692db265c629496597be32dc62348d19702166c62e8cb717e91e6e01583eb01420cac198841d0f364d0c65b84b718a51e6e314861b1ee62faa3adc61b1d65063e282818e8e4739fc771450b8c5e142a27dc79b08e90fae1f584fb014200ac4c98b7b083a40c227ec24d0f922ce227dc0a10c3a0fac5a285a509f50fae2cb80a106bb18744b24143842e0b8c39140a180de00ac0508d431726345c6a4859b0c3e050c30b82e118da18d43d9880f06ba34ec22b875b07d62d2a1aecc6d1a9239ec257892482870284037802b1a86345c30f8d491726166c3d9880f06560cc4a248d2c814301bc40d80a1171e300410b8e9718d10286037881b028618741ae8b47172e13d4050861716aa118c5c3845712da13f2050c06f01422e1c22b84b311a125b617186350f9923461958b5506620b8c31a935b267102860378b5508c62df422984b701410d760a1835d05c2185c037881b0c3a2344037881b0c3a30245d684f50c6a118c5fd84570f9a13f63e58811166d0d760a1806f103618741ae84fd1a7e12cc3d9880f065631c4198933889fb01bc40d84fd049a0cba27ec61d0ffa1f0c532435d90361874195833109fa3024638821706b913f6197824d06560cc4253881b0c3a285c3d98b6f12da203c2f983e509fa1a1250bc32b0662129c0db811b1d822fc240dc5a50b2e2e5a1aec4a70c6a0b8c1ae9407049a12bc40d414380de050c5f249f1842e18747a882e30c6a2dfc39786a1095e114c73d414396ea085c0a18e971899273630d8eb31a49265e65b8bea932718742d282171c691d863b086b892cf169430e87b30ffa3c343eb87c30bc209ac59c45fb9d962ce2285c61d05c61a842fd850b0fd60bd4287864090c718bc72b41438b4a165c5b9406f828601bc0158b228fab218c3ea495d85ee40dc23a414380de050c5ff8c67171a085c2d282e30c3a2572438c33110e11fee2cb861d0ff63bc20a1c06f161e01bc0a184f512ce1874319845d0976264c2da868110222744555499380de2a4a4b3c4f50b2e2fcc68e8c5b0c660b8c30e92d108aa341a438c63308ba12ec7928684908700cc7f548018b2e40bc40947238c76355c3dd46d18c760b8c6ab458d816207e20cac09b0329124625383fb1326379a0a1c4a70c4600ac0a1868b2676118c2d78617068f4c7c7b0832b1fd60d1c1a28e6e885712bc2c6414388c6185c7b0832b065e0aec3fa84630c2e0cbc0a1824d06560cc47b084a70856117c309860900de165c50b8b1f0372127c04e83e51c521f4439186d11d462e2a215c59700de118c30b832b065e0cc41268be90c662d0210ac2e31c9502863d9880f0c6a4ce421592d080df02843458623005612444cb806f0c42200469c8d2b10e20852400c02b014212444cb806f16b2188c34588010c423b7c42148018b263e7c5b4406f96b23b7c3458b43180a2fd4037859b061a0da45ef83310c3e501a248c0a1005627345a9868b0c46124440088718b263e7c7a348018922187434587b30ec6203c990878d16b612cc4b38331042a340c22d887113e108563d9880f0966259c198868b1002026410a932496b731847a88b84892318742cb87b3101e2d6c2484b5388c6185c197824d06560cc405086230d16129c99d8593139a18743d9880f28922d4c5bd8c57042e0b8c1ae4b538c3a188c34584a72676164c3fe87c3065e093453249d185c618ec3e649cd814200ac4cb8f41167a1874345841d0f66501c3cb880f06621a042da8bf910e227424cbc0a10056118c30b832b065e3fac01483470c461a2c253933b0b5e4c7c77a458d8b6a1632037cbeb180a2e9c4e6845d00dd259ea24933918ad21c618683688b1b) (q (ReplayFast.packedGroup 6 0x23d4012c11b10fe221c01280d5019a035c457855f10f60b8c17b872f257e1cec71f93110b6214b42ab88a286130c2401280d5019a035c2af88af012e00b400e80991c12060c305850712e20c342eb938d0262229c451887b105a21342e1811f1e71141e30585068a1f3fd42879000996b0cfca034cb3834607a2658c0d5099532be2d4851e93ab165446b47e7a91a1f9a4e5c9cb13aa04944cf4cad824a27fa655c0eb1d75329e6a98554994b18bc83e87ba9947018c6bc83b2993f409459147bf824a281a28bc5a308261efc28b4c9d8bee0bd264dc6250c4615ea5e2c62500aa08ac10282270ce2066c38a8294972f2e5c1b5410b82162f1264cc41b01e6113264bc1f519230a7c11d4c838852383a528c5971f5928965288123144931fe0928a0a98ef16cc2ef4c6f89ea004a636c33325b112661c8849908092d5e7488b5684bb097419743b180420ec2634c5ab0a41254e4a985168157159c05547278cce0a4c364421b81d60a740fb804104d60b3c393821a9847308c3a644fb8c6613ec3424c6793a20e140434c4788aa4ca218fc33f05d60c7a0d2cc67034a311a293c5a90a4d044e089849c98cf069c6234c2b98fe0cfc615481f8886207a632c0e301011b0e15e82668d57165463287c70b161b0c2f586aa98cb204c3f085e90d051d0695c83330e81318e9ee8dd098c34be401192e898af402484081a32129311e81681a1203906960d291468acb15945978561166531165978fed15352e965d285e68acb15a42b28b2a915f22bc06f4c379f7605948894c33807a028a082c105029930c60af8156984753a41674c1b8a5e1322609c03d00fd3036068844c9813075c0ad4c078126024480d430383ee09ac18145b79ff63fd42db8ff8980b03dc0464c018b56147a5ffc68909dd2ff627f856f0a412fee10482b9117d2fe607a940297e71db41e580118022005c2e24bf18582092a5f4c12327ad218e310886297c719b41bd4b4ba6b61a1252fc5b516960dac1638a5e97bb37ac2c54bd988363aaa57dc5950b3e2bea5ebc63522924ce25eac5a319f92f462d682d6979700fc08081a101d206645b9807e9793026415c80de978b10ec1bb83c8978704040e081988ee31e2c3b84bbda3d60c049254bbb81d602025dcd2bd096e4c4a5dac6332292512250ac59f142924d688a89351f792ec69288533248d2ebe22181f5123d2eb609288fa975711542394ba787b64a325d2cf290c81058e0b181611f09032602280c8963f058458f4515816a14525d1c68d20ed2e7e2d68d549133039c44c4b9d8d123afa423c0e5108d1186253846096d316ac5b442518cbe3c3c1289307010d004e3108012817b071405e491f8a66247c0064b1f83862c7a5cdc7110d6601f4002823a972f0b4c16880de8e3f4eec172871e97270184986813297234c3438e4b8f80c20eba5c6c25b06592e2e2ca859f19f92e262599338970b02a46a84b7f80ae022a5bec0d30ba525b604b809b086d13862708fcd12da3fa25bdc6090c1604625bbc0d501ae0d4471e46ed81ce1bb25bac5270a4214041d74b73a7421aba5b7c45708d12db625784e896d3140c110852096cf12dc51e497392e63ddc9e48f4e968b1b5c5a286a486430b941904b5f951a2a241cf8a8a96b709ac1ac4b4181362d024f8c1d906550c8619b83208d931b5c04389f10d912d56265849e84c70ac41314b53849e0c7a5a5c33126952d1e031851e968b4dc4a12826d0d992d0e0198e1a96830e1401c4b3987fa14041c28524966f299484a8f5702ca41c258fc0ff029929965328f6502ce43aa532c16102c63e0250bc2bb04cd27c69b28dcc93a3385404346a78d4e0bd2244c7430fc6122419049cd8c42334a4cbc6351d151236238848c93270cdc1ad496d87b23f5a43bd24b24da19fc93746a38d4621da4b5c3371819259e19b8c1a92cb22246dc8a9e9037206c933492580ba324244ec1d70311222619c833f1569001e003888885970ab416543358c520cd2001c06b000521de641833f185d211619b868528f60c8a421cc2d0b8630aa40dd26b0cfe4922400d1a11f7e445c92792210fd247ba3fdc17b03690c9631083248feb0cdc19c8c128f6f492c90e835723391c8e7d990b302ce465238ec061026d1b4663b833f18451a8e19c833718391a0639f88108b1312ac72445838c5225b228ac4ad09d913f65b68e3e89230cdc64944878b3e198a233c0a90371118e19b8a84888f2e6c19f8bae885707641a84423868a366220fc5b52629103e25584ee87d70f6c0b543d1849a0f942c8435d81a603441a842af89760aba1a3c2b506a1027604e841d06b90abe22e931882870e942c4409d813a107c40d860305c2187401584ab0cc2050c2d786770d1a103c1f583d1068e115c7cd83a519fa30fc27a82ae87a32f646048b4707a22fea207c02b0d1a185c2558e7b0942130c04d83ff03721fd401180d301750fae40d861d1a36313468784f5055e16d430e87b31de2203c2438924868f32e45c38c63202a35d20a1c81b0c060b8430b802b095619840a1868d0cee0d1c207842308562e5c698821708aa0fac1d18cd6885700ac30e84ab09ea25b459080a10d421e24233440f80564d7c2558d0512d6346c2158d0f014212ec207442b85e6185c22384a0868f18745f28c0917e22eb427a84550c761a843db88771795) (ReplayFast.packedGroup 6 0x2f62de8fef012201a418d80bd1fe509166c69003201e110c2de8fef0392024403483f101fa00d4007872d1ff609845fd949b1ff24e8418d819d090a1014802887d099a402a08cc5bd1b1a157c08c82c1048904665bd85070aa6184c08c4807856a0aec7fd8ff904c2333a402cfff1dea3fe23a0c1c31fe50006000823e8e5b0acc12242398dd250ac0fe830104711bee007815a8cf70984299822f1fea1c4c80345bd801e20c22a8c1d31e61031606290068a93373c7fe44e5804e00b400780e101bd099e1958266891b15242a8861887e30a6c01988bf004e3fdc1bed007001e0fc21bccc311fdd054615684710a660542123ccdb1ffd07be158824683b7151c7fb400f801e401a0a4c4410292400a007c00f1e6203167fe88f52011003e0078ff700d606fc062900d03de3ffc0ec81db1fe63fc480580e901220de480181491ffa373ca3a8ffb20020a7c0218e6a8293111421e900f029240121bcc1ef1ffe3fc40488ff301d2076480581d51fde3bbc0ed800f1fee06fc06e844108e224f4001848d0a863fec15286b31ff21d341238ff483df0314806800f1fee06fc06880dd05560de47f781d71fe2402c7f9809101d213941be8ffb0b7a19ec37d81ee8cf7003c7fb806b037e4bcc3bb9005088a1104807900302930e2c0a445bd86aa370a1bec4e51fe603a40df80d106ae0df40f7c1ef099e11421bec4e506f23fbc7f980e91fe202440eb900b001e3fdc155806b037e1bec380877717361104294837d20051396062900d02be16f480443798416003c7fb83010556034406e8da71b4a3fcc07487e91b8a3fec7fa8dd520120a2c1bc424784fa3752062c0c503a703a47f940c5818a003c7fb81bf03a6400c29783dd17e60aac7ff81db048e4dfc04141d3801e3fdc06281bf0e2e401404a81d32012076c7ff84e51fde4be401a88ed1ff913961558301047e0cf629483d483b707547f981651fdd074e38b900509ca402c06281d3299e0e120e9c095001e3fdc03581bf01a21ab4359942127260cf4979870103a60a9414f8fff03aa076c7f98fef1fe21144777848b099e06743a081ee841f083c13340c5818a139424cd00b0882126480144e5801e3fdc0df81d703b23fbc2728ffe893310f424c44e589ca3fca1bec43d1d4a4012130c0ed1fe5091e0df81d503b23fbc777892d20150826075874c83b707547f982611fdd003e00788071e61003e00780dd1a22076c0078ff301d23fc40ea8fff01a2037403e86ad0d6a4ea439688bf17f607cc1018ff91fea0df44028dd71ff5076e06e804119a900a62a28246801f201c7f98fef1e6203a40b2800f201e4db41018ff5008201f435693930052076c33d4029837e00a4777814c801f3cc40078208900f034406e88bf0042318c984467ba79e4032007d00902be003c80685bda8ca3ff2007c54d02be03740078ff70416343c7f7454d888610fc80184998e2e4012007c2ad037e3fcc074800f07ba0f7c8018385a8ea4002105c1651fe5082606880dd117e2fec1018ff91fea024c1548209070a19ec798420997f63fe4154809301ba22fc1018ff50042092c0688ffd04124c240bf900884133cc40ed8807201a110c2a2900283b708240ed900f1e6203a47ff81bf01ba019c6d38da528be3fd40208bf1117e2fec03e85290a9a153c7fc94210416400c6788e070882401424c900a84c321b47f8420981ba3fec7988fff06ae0a8407482311fea308c134826b1ff2082413041db9e6203a47f885bd037e3cc404881db200614ac221937683b704f40ed80910b7a3cc46d38da526da00dc1018ff5047a1544403820b087e126480245bd81ba0aa47fc8209117d0e160ec8ff3134a402a014c2091ff2080c7fa802f005216f42a7838519ca400a2dec037005e00a411e900308e2402c80485bd03b2341c67380fa9a330a746838ffa9a2b07540ae4d1397f63fe2688c15f1a1f22fc01994aa9a070f7c67ec23d07064002120ccfd09950546120938302a10b2e21f82ca8a1f0a441358a6e870b0e146818f30870b07dc109854f20061504806852901c201041ee80811c0e1abc8028d070e0a3fec135821d0a1e0e14803841507fd341e07c90069a0b057c0b281571fdd340e07b9006802b005400b814d270608ea67ec4dd201133ce0e282a10eed33c604982a727d50fc614f82a51ff60fc47fc4ce789ba132a672c5bd1f29336e0e28ff299af3e249744cd584623fd2669c7172005333e0498fe6999b07047f84cc78bb64032662c53308864f9ca1583cb002e0032631d00902fe3ff24a7c4151ad5003e2968c6300030004007894e9063056c7fe8177201106960d2883098fb0cdc55d4c2b985630a419f8c7c98570ce419b8c16983330ac19c8337183132f603183b49973018409c4c63855a3be262bc623062a37725bbc9ad136e04944ce49a5888a201a1e4c015079109de32a82770cad25ae4d28a4d0246288247ac17f180922be19c896a915b2a1c7db8ad69147008401b83b291170184a524025911615b40124887824a377a1f7c3ef18ad21fe631883490f70f7c860402580624be4012484da67e187c749482d806200745bb45d78c3a3bc22e1c5ad25ad141e30586150aa50e662d0922c86a346540b2910a861300f447240d78abe0f741cc4025915a0c2406b80d5110e21fc283884d004a0d4419c901e8a0f)))) (q (q (ReplayFast.packedGroup 6 0x82c2de8fef0e82000c7fb800f000203840628f3100ce003473540038b7a3fbc0628f31041616f47f7800f0e8200447fd85bd1fde000407080c51e62019c3bb93eb1cd6000c356942b000a020c11d83c500e100466838000801f02447f8400d80823fd410180010013034c45f4001a00e009c00b900300ea00040048ff7053e0314798826100ce003c0068011004a037c15e8ff9012600b49f58ccf284214a41a18cfc805b003400b900300ea003c008802501be0b0c123400d802e400c19e802d200a403c00b9003001e01d400682471dea3fe42c380091fee07f40138001053e09d438693ff1e020964226840707ee064c7f8400d805a401404a80172006009c03a800100123fdc14f8261001e01cc667800d100901ce00b8071867a400a006c027000200247fb829f018a3cc41308067001a003c2e2823f000a0c041bc8e6a805b005c66940278b7a3fbc00b900300ea00040628f31001e1534807802d201610f4802877d004e3fca016c02d200d005e00b8ccd1fe5005e006800f02ba401c00080091fee0a7c0628f3104c201c42948017201e0044122844107e1005e00080091fee3fbc803829f04c2110c00b84712012358480540719fde00040048ff7053e0314798826100ce01c480785330886005c45085c5047e1ddc00281470fe501c6803800100123fdc0628f31002214bc450880907e1002680380090582403c0008cc700e21cac801407180e201cc4a7900480e7002415c8ff90582403c2c38071057e3ffc0008261058e01cc07e85b680e7080c7734071818a3cc480083db00e2002415c8ff900020b1c29a850f1fe901c600482c1201e110c15c800104c203147988529048601c480289492002010c1b883db1c0901c68078ff9058e0314798858715d60f6c8008ee71fea0a441358a7e801301cc007877d200a401c039800f1792037c7fc802500220022000c001200d00268078587114d00067fd800f0002403406d80711fee002422881191b462f446d38ffd1c920c42038c2b30a8a4d52004c00101b636946d381d30022403c00780751dfe3fe415481191b46101c00481fd05b20ad40388fff0832109c8029001087e161c1b983f50ef61dfca15871b08de0cfc12c40db801200046d38da52006401c008900f01b6113408c81db0472101c22180c51e620ac47fc80710832109c80290010b0e0f6c1fa8f050795076e1bb8371200a252480041d3889a046422881cf8b5a440a06dc0db200e400c0628f31039e40144a4900107b6400c0009007039e40144a4900106e200440ed900e839f031479881d3039d076e221891f175e07f47fa81ef1ff1073e04a8001200e004480782ad2006110c0628f3100ce152416e82d7056209a41238ff928ae161c0fe825481b7500c7fb40719b4e36946e38ffc801301c47fb852901b60024807853320063a948038da325be0b5c08c84ec81b701c47fb85290002403406d8da9201e14cc80192df0aea3a948038da3023216a421b40db800201c47fb82d101b6401a0a8c21d0e121ad206dc529001e0044807853320061fe4018823c80e314a42a34001800214a40ed8001004a003c296852f201e400c15b88d280033ff4000807101b652a2038c0c51e6201cc7fb807103a63fbc006800f1ffe073c120942c8003054480780250abe0314798800f06c612647fb8557055a3bfc06f8ff90aa20ad413a8fff273e1ab41c2808302be1bec7f781cf060215340004385818a3cc41ef8384893300940078d5286c7076c0a8900f018a3cc400782ad1dfe3fe42a88275273e1ab41b19003088609121b1c0c51e62340c0628f310102010c67e424587ba13220a8c02502a109066828ff280af015c98441498a7e1742008c01101ee3cc41208ffb201a3ff41228ff7053e3fcc130800d001e0d8c294853f20064024329857b029213241ed90010a3a3fd40fa823b273e1ab4682874c829305241f8c02d20150d8e8068ffd12424022122c0d327010046806800f048a09047fd829f201a3ff47f98261001a003c804865308a215e426e85290a7e402c8018149038e00442388fef02ee055a122cff7058215049aa42419b4e369407c82b7089a046411ccffd01f2370c6e385ad05b1046622684a908a102f624c802d801e0902013c2c105863fdc3f48ffe801b00347f840178a6600463b68011079d003605e8fff005a08e47fd8017004e003c006900f006a007c1f38118817b08e405e8ffa847300348078027005a054600782b71a0e037a08cc3531bce060a05ec017023202f47fb40fd86ae3fca05ec5bd1fde009c016800f01be401c07b8f310fd23fca00bc261001a403c08c8ff70b7a3fbc0e48d8d20060fc407e803505860af47ff8ff906020c6c11c80bd033a10ec24284052009003608c8ff70b7a3fbc0e48d8d20060fc42998443001a005c7fd8261048a0c044038ffe802f00346c6900302323fdc2de8fef039203f400782b1056a3fe47ff81fd06360c040a888032016402438693a1200e0d8c0ce400d89ca3634801844302323fdc29985bd1fde0724048806907e2515c36788750ede09143968ffb0cf600347988017000a0f3c0a38e6a8e5b16f47f781191fee09147fe83011ffe0d7c6e19006848b363480184430b7a3fbc0e483f1012204647fb8533047d046608c8033049104660198ac51ffe046480685410489) (ReplayFast.packedGroup 6 0x13fc2f8855f1e6615b463482131e122a822f8c5f10ada2b82277c4ef124a37e22f8cf33193e15b45b1855f0d6e084c2f88397032d2d8e2ca85a116c532ce397873b2621327e31f8232991704947c14555831e15520bec17d06d1320e1d48cae900f167c4034c7f89fe4f4c1c18a4e98f712ac8814c778b56440a5cac5950b422e52639c5950b3e33ea2a6c54d032d0b562b682d48a9b51d42a64c6f96fa1142632c12507e113ee22a84b709f63b0408d813d0301318e2518676986f06140c4805325b930ce63f8b028edb25843b64c31a22205947dc49cf8526273c14a4c25899a41da60fc1d901bd304e08783ee85f3115409282f88aa316d42a84c1196da501a606cc092225301e05a84ad03712ed60a38bb497e7051c25d8bd697e31a341b54547a6be151c3bd48af915e307c457833f18e52f965018aa1151226cc0f78ae297a718748a241ef83be07ba5e8c05d1da12ebe6f8836892bb18ec4ae42fd85fa0a4a4b5cbaf20ee10b48a140fd88aa03f2003c00712d5151e0038546831f001c0c74b97800e2e5a5e5c0071c8d2f260038fa49683001c5a04423800e108a037c00700dd2f1e0038de69787001c7064bc1800e3bfa5dfc0071de9037e00380de8073001c01c4aeb95c22b9c2ce8ae315422bac54484550c7631ba2ebc3ed0bad2ef672288fa8633167c18c4bb38a1e02725d7cc0d20ed235e1ac824d058e394a2f8cf630be2235a5d3c5ad02752e6e23c8bfe973316b405a8296817b0e9405e41439996050c6684b7b81f2354a055c4f7015520fe346836c83e3166441f41eb824a3da2060c1f1018207aa4aec14705c6257205dc0bb03692d6e171869c86670ccc5ad92b8923f0b8c48f4b73816a16b414c4b578b56162237dc5a30df52d1626e91e896772ef48894b2b86660d42574c63d0cb129562ca8c768ab713cc2b085108ab3018441e45079fca2e9c94a42bb8c2a182c30886170ab2156c283420f8576083a528c6550c0e148a521c5030406148251bcc9f1525096612c8bdf073e2f4a376c1a30dd928a61198eda944f4154073921a944b002c4e84233944a15a41194a25845a2bb24f8c08f012a408a355c5b50d5527ae2ca893893cf12ac0db49d395020b2456e49cf80b608aa4d4c72d16e601f24d2c621024a0dfa4c9c0d108a1002600492e8931704b40da496b94aa083203ec03f01d2059c03e429d81260a749f544ef8cea19b4277494f98f6324a4a4c59f0ff90f2e1e5835a925b165451b48b38b3a22ca493c61d14a121d60918874923f18bc82e491789fe01c2481d393163d23fe2ca8a9891db16d42ca937a914f2e64513812518211a5e34b8337114d234e9868cb8914f0cfc514487d81c636ea43ac8ff104d21b64368a250242047c5f2486d93d626a409289d290cb047c07e85f91bbd20c684c816321d9208630f86211765202630f86211519201e2ca8cde82b3039c0ac480599162eb451f4803a16646540b0910a8fff06844c9420f8c16180c3088617041d1fe608a8d148fe70cfca2447e9867e4ce20e4c1c103910cf60e0833c8fb3076467347d58c663e1a3bfc59513ed1c9e3308726813b142404e46ed83961bb20edc60103b51df607c84508ef71a3475e41938952064a3b7c0f519ad1db69ce8b448e9b038c6094741807a3192396c1a117851cae0478c068e3703cc64146c98b2e2cea35bc6211c69169631e8d76855f18cc157427b8b4a09ea2fdc6610d9108fe2cb85fa8393039465941058392041211bc06b0d6e08fc11b8e6a8d6f1dbc35b807c8e1309b461942bd857a38ea0edc6070c2a18340ed46fb874a2d5a11dc4570ffe3e6c3d2823b091d1b7e25b93ec8d6b1ad401546cf8e7e0c1a35ac5ad1f3d1a1e2dd937a8cf7186c3d945c5896e32d2213c5bb084d07fe31e8e0127a607fca1745bd88a216de06884ca8af30cfc1758bb48aa3167c2ef454d89fe4f4c36f85528a930bac47045478d1a12ac48b80da81fb187c07e45138bb20d62287c5ad267513962d08762893318949fb44938b6a16ec6a5435186a23eca237d1a3223205947e044278faa177a20cc5bb01791026049940c83df051c0f743f7a2fe43dc0b28f9287eb146c2ba43f18c3e39721e5d337060d0e363178642870b18843f086630f7a1ce464e851286fb16d48344379a69a1a1a1b1c1c303d10d0e0b28926867b059c5e542d1823e048c52142c38a822fc2006c43f001908a6114824715ed0ae60308e51076509861c692f884b32f1c12acbbf074a2f02123d31704520e7c573422984524c5a122c96b048a048409289ce848b279c08f8be084831a3499d423f888211c41e7423b881228f211cc43d1e4101660dc8059036d06ee02f805b0375082e02c80b883df047c0b4890311f5076e1c6823c839f1fd46124199833215842b38ae683332ba42b58b2a832717f430281ce8263012407281a31e26066208cc59f131503f60908e5c81f700d4011813081b71a341b440cf8b5a1132062c3ed10ca124a05ec59d0ac213cc2ef87d90a2101d661b919c80e716547af40718b561492016c32f050606d2013c7390b42198a012c24f063d005e4f884ca8023057c09a8972801f106c4108e9c801b0dcc78b40058002000e078827f128100060028ff70006000468c8d12800b000400180cf06f9000e00180c50022000405e80fa800716f47f780c51e62)) (q (ReplayFast.packedGroup 6 0xc863af87390e960c826aac223044200e25e0c0ed04e60c740ee82ce93431a2c1b5492782b652ac0688dac90ab19b416b947717820a5a3d8c56f18d10176031805d1341138611e84e087a3165c30e892710aa1f841cb82130f8e0f4208cc4550231078e25b84550faa09e440788150f161ec40f1933e9a9b1a3429fc6251a990dfe310837e853b14fc1ea40e781ce0a7249ecf4315c11d964438ae087934e4c3b2847108820f2449e4d5394ea0b245684d51980a2ffa4b5c01f12d52f7e30e8bde9a9f2aac0a38b0e99d31e04674808c9a9b16a49634d4b8cde0db26a4d1e5088247b2152c06b0549351e2b78656854b07f415284088a07411c2d58503044214926a1c4b30e66209a6a0c65f094a2e9a2d9c5b326f5104e3c286a9082609cc2f24d3fa64e209a055c567015534ee2598d309a6f12dc6984d3583b64b7c28f4d3189a23b146f2457d895a15f253fc5a10b2a29fa5efc61f0c422f7a0d8d32303612f4e0928b0a8beb3d8c2fa8bd29a5b18c4695c6331625349625b86331a473ad4a034d1b936a0e944db4d139a2626aa68cc66d06d92f361d18bcc94ab18cc25d8a448a17167428540ab815629523d4c6370b76346221bc71728ea10da055c7a90155346625b8a449a2f19bc1b44d13842e26b2688c5b51531343e07b84388063007401883b312d9341e3988cf685df15a41774d05825a06da67ed38b06d10d96a28836485df0bbc08e8c0719f9340e07b8fb099fb142467dc41d12711636097858c99f300dc6c24cf79f4e5152177c56905de165c49c42ef95322ac431782ef286d33ce07b844c90631424418423783a208da2e2c6330b89297e2ca8a5e90c719b443146df8c661b7a098c1c102610e162ce838499e30b8c1728a9c94f7168c7e5435381a60d4c1b543e38ad229ea12bc25707c520f6097883c9673021c1af820093c32644361855c900f2ce4043411d823a201a320c641100f03641c6c5950719190616a862f0c82201c321464193c20b5431786410fda1cc45d689d5142127864f08a9899d303d414c47e78fce21f204fc09f14ed339e3468c6299cb128c24e4cd78b2a335a66fcbfb21f90b7e02d82de97bb13dc2d983ed17b9336e8bd90f502ca3e32535c2c914d5142e2b5850a99a313d435049598b2a256265bd32f1181050e63e814297ab18746a741ab83ba06aa418cf3d17a9058e41881631eb531d61e29260913b227426f4c2198420cfc19c8c749843303c19b8c2098f305740c047f58cbe4e52367c6350d061b3c40841cf839e0cfc3fa8c7898fb32dc6688d168da331f43684cd1873e0e8c67c4cb787420e8c6704ca58b3e167467c4c638cbe318a633c5bb1015109e3188426977b3efc8d08165222d08fe2da823e8a0f19a432f8667010e319c2834301a222492418091e886a703441a94ae98d8e27745f88ac78dae50a434949dd83821a6a159c2b31e3520c6418816702ca41d24b5c035076525568d68fd102ca449a431c1d912d51ffe25b8ae48fef0e8c315416382c63d9a3dec68b15d11d6e3bc8ac506d51bee5b183688a0f10e42004001807e00f400040d781ae141a36ad25f283a3ee2286c50d24ad1606552814715fd14462b789768a1b3eec1ed92608a17187c3f087bd074614442fa8f62874f0db41b48581056a376a1cec65f094e12621c6c59f18790c8619087ff28a90bb61768cd115610bb64f08a9905aa18bc171905d05de278454c82ed0c5e0b54171905d0667046c4f3411d85aa04745b5838c85db0bb44f0811d153218bc16a86410fda1cc43fb875f0e860ccc56d42ed93c2047454c862f05aa19043f6873100560bb44f08a10823b278454c82e3023a18bc16a905d05df28440928b0885db2eb4584412983360a6208ec9e10c5e0b5432087ed0e6204745de8a98823b278436a81290b5618bc16a86410fda1cc4563878b15323294109811d05da4f6469042ed88aa0bbc98741298daa18bc16a86410fda1e2c0cf89e113ba057c30d86fb12ae33dc674895508aa4c3c1d3839d0eb61434285812905da1f8a3adccb715311bee36a862f05aa278437d8d2b082e1d6a36ac9e11611047622b811d05df218c1cb84f10a490bb617782ed0da904a63c5862f0c36115499f87e305de04a266ac19b1bd20a6209fc397027d312e2ca87b2827f16a409f8526958f3f6454c49dd99a22b1c4ee8a991c5a312a563ccd119aa270a199c7bb14fe0ccc5634cd599a2335454c4cd78b3a2cb266ac2d50c5e19043f68731042a334e5848cd185aa27aa4f0c595259d268614b8e8705310fae3c0909103790b464d082d113c10ca61f5847684cf099c19443eb87d611a205dc15b28c6034405d4bb3895a2eca384c0e30e11103e346840e8ab716742ad4b9b89562e6a667c6690371320e2808c8293e302444f8420f864e083a11bc441046d33360338e6a84ef1a2413b4bdd8b2a2f720ffc56f03fd306e1ee8c1a805b0bcc0164247880e091a665c0ed19e5308e0758c22903f0ab440f4bc99c122f22055c63701552e662ce859518d50f465cc83d10a29331e2da86c899730cfc2a442df85120b7a65acc9506d12d8e0c48b631a29116622c8a728a1711542854c9f85c6225a5b1c18b021e0622301c2ad03fa161c20445f1806a007c5e142bb8c060aea16ac5f105a9225e0928f8e8d6f0b8c44340d781ae225c7ea45f1993e) (q (ReplayFast.packedGroup 6 0x1142085cf9301c210a4820841523ce042c1ee91ef08760ddc0a48d65079d05267c980e3007a101c3b386bb03f60292088c2730fcd042e085874c81c345fc0708f9302be029c04640e7821e1c748f1803d00ee220c38b92f923ce03ec8a8819f05d5038603b8167214612fc1fb40cd822a0572053d1e901e603dc8208f9304a221f40e091f101ee3e4c8bf80f3208203e48ee80e101a61abca1086bb019a044414b90a304da029ca3a91e307be05248f740a79f26019c01e91e5110635241ee806101ce47bc8ed80a7237e0c740fdc1a322a1029e33c851d080e07ec13480a684db3e4c8f5803d09ba09f48f2888307ba01848f78449080e226405391bf04d209b428e81fb23b509f6a3a91e3053a0f7c8f74111852a47aa066d1eb038247c407b8f9322fe03cc82080f923ba03347408e83052a0a5c851827d054a479ca3a91e3053a4be4088840b00462bac1568ade854b03e48ee80f3208245fc07b8f93038247c414a829721461c5c13e42978d5e1aec0d380c9108e1c248df8269057a476a14ac1c7038a47b43ec91e084fb4794359870104a203dc7c9806722fe03cc82080f923ba0384068827d1a921f648f0915106ae370213ec6ad011e332c8f087d923da0f2487b817113d1094607b8f9322fe034413e41c181ee3e4c0799041007a45fc0708251052a47b414b8883038201fc0af83f702ce52d485141c1852e479422180f923ba0a8c07b8f9300ce03cc820808f22fe038435681c10eed0a5e12891e301f2477415180f71f26019c0799041007a45fc38b91e7087e102c97a9150852b45fc0e380f3208203dc7c9844501c203e48ee82a304a2478c03388a92842034414a8883052e4be438b91e71bf609a49a442959f2645fc3a6827d82be09f2128d47523ca110c07c91dd054603dc7c9806701e6410401e808f22fe0384068829511525084666807d02be09441fb4297811e3e4c03387770e4a526c35d803d23ba46fc5e08ccc852b45fc0e0c1c122a109f61fb816704a327a485140cb9486032a0b6c61d1d6d05666fa8df30ced043631c83390b76309a061c6250af901ce31e865480db16ac0058c070c4a50bc293806d048a269c33b842f052e09342ca80730f8e20243f040bf940a2a3408f89b680db301c09a8c6909e2149c2d5942f0016189433b853f084a10bc14b824d1012424c05f806d21ad02fe05f81df015a270a05fcb27015b16d46ab406d9406159c507400d82be1f9a005c60d173e16ac0058c690a3e003421488d6801b00349748de901a605b414a400d80da021c9a8876c801719a432f8661080e16ac134800b13220034110827d0a3a0a0c50b86c309da10e41e983e5260e1c4c38c93e30db61a6c36b86a50e1e110c024857f02b10036330800b1322184430686050c1e16ac3768cd5001a0a644b0806d882a0fe2006c42907f1002e3068b9f180e16ac0058297017e0f5c2148de907f1002e334865f0c1a18142d5851d12da0034005829509da10e4a50930701f21c4c38786dd01be2dec34d86cd056a1b2c2ae85ff0a660c6c9fa400b980e02b4134800b055100a64ee86c68017288c9ab8713010e1a6c36686d70d8e1b94a1481c101da1c3c0058587087e0a94365400d8b5619a428e896d180e1fc432f840701ba03440df8029006a366c4e88405144607646de84330e2650a436d86cd0dae1b1c362870b0dca1c3c51285c7001a03b403493bf0ed500a62d586690a3a25b41108c0704d235540368a2311ae06fc06880dd0c1a183c9ab8713072a021c37286cd0dae1b1c1dc802903b236f4a14810d01da094406186030d95235e0cd83f885534f341fc406d8a3a19a420385ab052a13b421c94a107ca1c4c38786a50e321b6c34d86cd00da110c02482a925ea1b1a457c11b0f551de6310859f0ef2198a3eacecf023651543978731282a1d5c46b8d7a8f57187c79f47798e7233da20fc5950c6a12cc20f41b1823e244c0ef81b08ec32c8c58887790f564afc3b0477996463dbc58847619a4e2cb2393c595083d1bb631285250cce186233cc51d0759141e19c8aa0881315ec5144389896e28ec3ea42eb86e6102c11c876101490b2e0498da0855b2f2c65741fd890a13120e5c227188a39da0cac2e505d62a0a044c0230a0e080401185070cbe198401b808928521b0ca768b7d0bfe021c36681950d360adc1fc86d719321a9437686c68113072c16580230a0e197c3068605006a00dc0fe896101124c1c5a087190aba1b6c1ec838883fb008c28381cb0d961c3c156806b0cc200dc36b8679010e1b9450b843f0d9a1c9c363941103fa161c9a489dd04d2102233cc70f0cbe183430293070aba176c1c4c5bf12421b9a0e5c0230a0e197c01a8037292e1de456288bf0d9a1b5c33c85ff010e0b049da83e516821004387871907f21b6c34d840700da110c64c81cb27f21a92165c0230a0e1994330803705962b142ff875b115d0b2e32f86650cc20b2ca1494ed16fa17fc0438195115e0adc1b542cb8d9618343028661006a00dc38783890a5215741dc838b0e32021c4b08a171a2a1b5c366940f0595141e330819b25d203dc9a985069a8f16846324bbf83b22efa32dc63d0cb51a0631e8d46860f18d4183868126712ed619f8bb49ad713fc2b7863d149e08c416092f91c013566398878b05ee17e47d44d578b2a4caa3afc35d1b39) (ReplayFast.packedGroup 6 0x3f8221fc66317aa1ce464e43d18b2a16ca1b9c62f1c610d860828404859b13fc1b9422f817e048409189fc80eb01d404e420b8f66203c3ab87630e7e0ce47e7835b059a08ba04ec20b02360d844df809d136a168c30e89b71a362ddc7cd89bb094e2fba105c361137e02744da85a3135a26dc68d87aa813b0d844df809d133a26bc4db843f0b2e270a04ec9ad06c226fc4e1859707a2082c04e88c713610f461b089bf138613d40d1856b07a110ee255849886c326e41b089c50c5a27544e14361888626d42d4843b034626e43448625136e187c22a83610ade27041ea83c50b7626b422289ab0b42319452a899d0fea26ea222c5a9087612a41b186dd16ae04d45bb90cb0ca642da1b0c4450b52320c1b044459372068c2d489c11a6a0f142b385bb0b9e4a72221c9b9136e04640d1443f8d6e26b221dc9bd13720bac4e14435953e07844ff4425941e2abc64f8b06858720ec47d41318c6e04c2065c2c30195106e0ba8926882b0e7c315440d822a52aa202c4ff0f610fde330813a87c72ba441f43d782f24daa1e9c56725650f3e2cc840c879b168472143c98d120e5623c8bff09d2227496e8c37003e1f4a1c7c30d08f2151a0cbc56f032d0be638f8b03154a0b945da41a395122b8c0d18ab705f20e544d942f995d60be45728ae115c62a240d18ab705ca18841c787ff07922b2c19b86de879318cc22a868b061a0da41b68d250662164c5a584fb09e203d46f493cd0a490be654482f91366068c55b8ae3072b1c7c57042f983462adc17c838f15420cfc5cd8b9d08f212ac0dc807f0336162444e94350bfd068e17c838f0cc2068c4d983950956162403f8b9a872b2b9457183950ffe18cc9f64395834626cc1c783310a0e2b2c1a0c30d12f9068e5718aa10c76051c54482e30c422b84091845527762fa40d187890dc61cf43cb84c10d4205a40b588e1061611dc07483410a62132217cc2f91596280c550850715120b8c5708bad110e1cbc39892bf0eae144c71f42f9871e2a2417c8ae1072a11e457189b316b62a821cacae315ca280c5448ae1024a1ffc399933e85f30e3c1ca830d1d52182430586230ea2181c9768a8915420b8c34582f914060f1c53785a10ec90f1e03885ab19aa1bea1cac38f15422a24171868b140626cc489932117ca2b941ca8a6f15c2221c2ce859f15ce2b7c005853e872b2a2431084e485f3280c544821315c22a8417182f8871f2bb408e8aed15120e3c603893d14050e3e5768a6f05aa168449c8aec820b15bc6b58c83020a4d220e6c6210ec61eac9908397039a0bea1bbc8d104ed0be617c8ae2845f0b8c71f88351d2e4c4422281c7045d07c627b81f086e718f42b78c7f0a450d8e3c0808d16fe343a1b0cd6b285d0cf60928b02863b367c18dcf0b07b63bea188c2d114350bae2da8388857b10d428c40738ade01ca156c4a90a1d0aa652f8a98854b32541b5429d914e0bea14bc1250f550a5699f93f104fb0e7c5714273968e148211ec273269208f2139c23d25be09ca0edc1db0a4909ce1c7852484db140429242518b4e1d8a11cca8314d2085c556421f82e2222a105cd13137d07eea3181b683d3312469b8c408393187c3108ba083470d849dd41a18c3e2d9a0c8c121023e2e8203fc1b900b203cc03f41498c4a31da099c25b068a0cb2098c3c709f214da089c5bb1469043e68a8184821712a47244107905633a2082c5ab06f62ff40ff80630d6104062ca87da81cf0644a2140e381ce33ec07140e781c60f8c2b48aad0b424b3a071c2d713a6089c6228311238503863368baf1a31033e90292ad0a664a5205bd2070a5e4a5a053c5bb1661029606982b7194d01868bf806123d101fe21680cf1d390186070807f23ce02dc8f18373014e0184851915109161cb437783cd0472101c205839f20820cf47c9805113ce0292070c061214602dc8f1804d014e01fc8f380e122a204040d0848b0256041c39640b7a68e45447c98061214601fc8f380a7091626a2053d1eb23da029c8f48b4508a102162a18b1e80ff1c5c071904122fe018485181a723d202dc8f1804d23d60384042840700fe3e4c441825081c7038c20d91e881c702148f440b7a3d2105404240a5814e112a03fc40707ca105420d807f23c6410435e86bf278a1c048a880612146038408081c902621e7c08290f702ea3012042c0a7089901fe03090a3080e106c10f904080c347ac0a4807f010a02948f180610706323c5c784a90b5210da052c0a7029207ec7c98085208200f407191e909ba45fc8f680a523ce45440d182ea814b1c5c03f40858292029c042820b016e16b47408e83029e47a203fd1e923ca029c0a4808503f613748bf91ed00fe478c052817108f243dc238810b11a50296042871b208201840a484dd23da45fc27180e1172604cc20a91510226479c0d1848b134501fe0a4917f09ba47b405381fb1f2603a48f280e107b6010c03f86ad079243dc0b89462810b47a404290410292029c7408e8323d61134216814e810b47a404291e30292029c7408e8323d6250c0a7408584da052404290f70092067c26780e1014e47a48bf83630dfa1aec4c480a4810b47ac0a4819f099e0384053810f02e252cc8f680851f2645fc0e381e90dfe5084073874c84db03948bf42518e9a038c6db41fb82f629020e0c2e3196623ea0a4d1e9014e))))) (q (q (q (ReplayFast.packedGroup 6 0x144186938d013a009434581470282089c09e80d1030b2e5c0c28aab0956119a09ec051028214e4186809d027a06463f29473166d05060298141081e1134255840f01e606e20a0c051004a0c3404e8147027a353c0c289a1028203d4169823911ed05060288bdf004a0c3404e8147155a014c5518d4f02820d5418c8aa3033e02740b08edd0322113c7f0419180ae357486183a51549061619886df0049060e184901680a7188c345805100a60c340c185c3030a089c256813b004a07ec04e819103d2064c0ca823d028e43cc8808a7321d60144186809d04d609bc88490171b6610b4221423d844e2ac454e8a690472093c8e04195a6ca098c4d041938d16188c5d98b048323046c532878103f10616028830d095a009422a861f0d16060c31185c314fe014c0fd809d030a064c0c881e902462a0c54c8a95150a18ec0b6819519a107a61139071213e051c11c41938d16188c028830d00a6009425681fb013a2ecc35a8a95155a1dec53284af12b9064608d884c830b12b418683ea8307199c37393ef16fe340c984405380a20c343458052804b0144186868b030a060c0128b1100a7014c061402580a20c3404e8aff030a060c58a8a8f02462a9c345862317662af443a9455161a1cbc6a09415004a29d20c1c185032212a4028818316220c3409a8a8f013a2bfc0918def174e089c53a8217213d06460288a8f061a027457f8a07026a06420c1c051061a04d45038a8f013a2bfc0c1819183222c3a0c1c68b00e601441868135140e0614547809d15fe048c2548182830b0144547830d013a2bfc553818515e10646091818b83be42520c2c2e315c6048c1cf8f8e8307014418681a31bde16a45d3836307ee3d5c678889707b608f486540bf9396064451581231431014e33483eb0dcd01460298a8300a2014c5474051834602fc0298051135a34dc5498183095e37944088799267a2a32028c7bd00a202fc02981a3151e044e0af8147021f0f141ea912b28c6432a029c68b25de014c05f80510abe23ec39a872f0d524afc64983310b761794163836680a7014405f8053021e1ef496f81131542151c09a93fb154d044e3de805325be043c05f811318ea2a82089c68b0f7a4b7c1cb80bf00a24bbc3118ae313ae314469884190966314c627851b0fea28b40ef818a821f014c34592ef030a044c087418b98ea314425a8c40821f014c0878397017e1064556410f80a61a2c0c2868b25de043c02981138a3a1a2c32c860716c6137c1e38364821f014c0878397017e01443b0855b1ad21f02087c68b0306061444e40538d164bbc3de857500a21a2c32c86070f7a043c089871501ea01c49748da9014e014c85e41138d160db2087c1a307aa143205fc7bd017e2c943de8b13017e1b7c1c483310b6249942de8876817f02fc02887bd0d161964311810f0b26167c2d0818b022630ec67382c319dd044e05f87bd0d1619640c98b7916a2044c5ad89c8831733740c98b70821f151c05f80510f7a043c0c58c550d6e294a0c5c4550822319451a411389520f22087c411189102fe05f87bd17c102fe3de8bed00a21a2c05f8a931d6a3b0205fc68b0f7a19643048ba9017e043c08983950f7a1a2c977855f1a2e352c2548331058e31cc688837883071a2c32c86070f7a4bbc7c584e70df60614389844a822712bc25d84e909462fda087ca21175226b442484af096e12ec5498ce517ed02fe22a80510a8e2a4c25b933f1d821e24198879506824c6c4d6405180a21ef454b81e90c4202fc028868b0cb2189c3de810f02262c0c66e84b70b3e348a089c125021e07a40898621017e014408d87bd03060914524859f16cd043e089811b03160f242518d4b021e095c00f92e883d3044c028811b0d161ef40c181e9048a12a41ca4245867a29720f4c11b0226060c05f80510f7a07a4092845504f216d453141e98f7a014458341a58b3a2d9a089c621017e0144089868b0cb218143de8623048a151c0d286b50b862e540f489f90b8a277a0f4c123028e2c0c2bc8c8c834b01443de82450a8e02fc0f481a513f107a60918b03034b12dc932930524d902fe02887bd1a02046c3de805117da04940918a53030627ba028c051017e2bfa0c2cde906d902fe345836900a2046c0f4819f017e06141a2868b0cb2182c0c5836d01ea0694643832e830b1a2c763818483d307a40288a0483d3014408d854703062c0c25b89b70b0213b2028c1e909c6151c08d89fd024202740c583c9095201441f744e389c607a409281230a8e1a2c977855f013a0f2425484a31a2e352c5048331058e12ec2dd8afb06f1138e0f485470f7e2a3a0f4c1e9151e048c09281e9140e046c27144ed981a49b213cc4b704f107a622a811b0b7607a454981e3096e26b413cc279027a06120f4c11b024a048c0f484e3830602720f4cd371415044e54184e303d22a940928a2d022634dc518411383d22a0c5528125145a1154091899f0f7a044c08d8185027a0f242518279097628ba0f4c7bd0a8e13b40f48b0289db151c08d818309c62a0c09189d71a6e2762271ca8302361ef46248125024628d44ed81838d161964305834116c60db40c2810f056a03d40ea801f13160b6460392db0305043e345810f06d1132604489d0897f2b6c50881e1164d10d621a8aaa889714942ba44458daa068a221d13502ca) (ReplayFast.packedGroup 6 0x25343a488151032512448c83311f3e0d9c0be8869024a0014856413d8ca20c34345862301220254047813d0f4e1be43a5814b103205ac0c1895b1b1239040a08f9f10cd060e04888710681052e09e87a10f321e3446c88cd11aa11742588fa1267a052c471416b827a1e843cc878d12222454486845709623e8499e891d02971a04450413d8122025471392b712b5044e0848091012a26644c1897508ba044c5498651092a0fdc3d38ac10e962062089c90112ea18d433a8091012a117425d84970f421e343cc8473127e2c0c1e2930f1afe22841cb837b131d0426048808f1156188c345810902262a4c4ba893f160619441fb87f5094a21ac4a88e41265e1722089c11302121a2c311813d0ca20fdc3fa84a50296217c433841510b9052e2538860827b1a2c32883f7094a04f4310814b10722514186895b1a4a16644b4414b8122023c0928e410de61e34235933f028309f44a5413d91aa233c46c84151199044e3458623022619443fa813d0282214c4338f7910ad0506048808f03be04840d486f30f1a4cfc46c81b111f104f6048808f152624043a9886a82272c0c3458623011e2354479865103621fd443041098d16188c084811312222324048808f11b619443fa8858822716842cf88b51a82243a084c68b0c46044c32887f510f20244047809310321d1c3a487850dee390471c83250b420422089c095012621e440c87470f8e3a144b4410f812a023c0498e4f1cf23a12084c85f1a82213a076d4ad0531034e01c8bc704b902e66ef82e51591015e5c58c071991014e1d2814a80a3108c195404981a61142012c04900a20c3404e802500a6015c4ff89fd14163de4502405780a60094028830d013a0124117813500ae02e40c58aaa817307bc5ad8b0280af02740c58a9280a70144186809d009208bc09a80250d16015c05c8a8313fa051c4249071095e52ac029815a81731a2c028830d004a012402b8135013a08bc6f780b909522e9c07689ff11821e4c39c82fb1a9a08e2076cb5b013902e6012868b00a20c340248057013a4eec3c98739045e23ec1c68f5c80af02741178135140a160483894ab02b63024029cc1309d2007c06884a901710126345804900e6014c028830d013a009402b80ed15062a5c546814703460e7c1ea83c5250644ac98694aa81db0144186802501da042455d810f154a0274a2a872f0e7632e2087c11b01da01440848abb004a0c3404e89e705f10426028810902364f640768b01154a0b8c012830d013a043c1988bf2821f014418689a1021e1034195410f80362992084c0510d16012403980ed160e0094186809d0b020422076c051004a1a2c0248073061a0274091869d05c62abc0768109821e068a076c02500a20c3404e805727761a2c02488090d3a0b8c3c68cf1024603b41288a6881db19845ab839d1a9e2aa425c8ab0817718dc31d8aae80af1a2c024807300a60144186809d004a2a2c5518af915de0b8c31d814708aa048c5f481130dc61cf43cb816902d60c2c23a847701d212bc40f877b03c62bd2024c05300a20c3404e802500922a2c02b8c95081a0cac55c871f15dd015e05d805100a60124012813d061a0d54875841700ae09a454582e315ee2234447863b013a2bbc22a812317d241c4371873d0f2e1f5c728816b11c20c2c23a8477274603a40e282ab0882448c9b493eb18360e8c66285e080af2bdc545822714e2085c879404980a60144186809d0d1601242b181fb124e0a94255930123723f840b390d2809302ec09e819f00a20c3404e802506aa43ac02b833106be44240768109009243cc0a08781166e3d940c881b3050e4404181821b0a92341c39e404986aa01441868053027a0d7c884804904d2067c9a887e521fa3d940c8829f051e060a024c2692212067c06980a9202e0504879823121fa0a7c472803b009208ac1d891228283405c88482131472337c1484109827a089c87980570662009408486df146d042609e8e1300a6188c2d78c7a80af014409e8053061a268489a80f92602015c25587811aba06f202bc05700a616bc0c84057934204f4875819f00a20c3404e826905a605040c290f300ae2a540c98f65032203a41468281202e440405181f70211064e04e8d5d20e2048c582405793420b4c05d813d00a20c3404e802503261e0402b8d5d202e448c9db8df9074a102c58082bd1605064e09e8051061a02744d0818521e60b4c0a0826921d6446c0e28bdf033e3d9403380e903220a3414090172202023c05182a7190a1af435c94210eee1d041f483a114290646028830d013a2cdc09e8e1300a61a2c311813b0fea39449d181b32246405c20583fd226506161698051061a14e40c8414180764c247b28041007a43cc1449016817704f40298051061a02740128a83155a02ec0c28e13032a26840a08219032643cc145813a832b04f4028830d004a2a0c0c29429156216d489f4141827a01441868025150606148758e1300a602ec1348141155a067c04e83551342446c0e2819302762ac41469017037a03940518d5d0d7a1afc7b294210e021d040f6856b0c6612dc3934193894e12ac5548aa5155612c4399845a830b027464a840d06562a7438f8aa48177089c11c90f32956007c05d4141827a014418680d102b60504113823921e505060688051061a4e343458184827b)) (q (ReplayFast.packedGroup 6 0x2c0a441c590562dfc29241b194223d0c5844005800a082a0d7c0051ae506b60028fd28353001411b4195800a1a7a0c9c0050ae10646002869082e700140b94019800a00620c6c0050d31062e2da880a830b16ac005880682fb09541d08bcc82db1a043368bfc82d7194c36a414199162eb209ecb5b0e3e3052090ca5b1e863432089c59f15e503166718c3513c62d6c66c40b397d21cdc37187970f220ca2056c1231ab102561c583930ab9024e3c0801b1056346414c409195662a6c50986b71615023e5e98a9a801f10c48a14005800a003c317862d11f1003e00286450fda22942ca867b000b003c0028884801f003c439808f0126024408986f481230504048808f112a390443c400f8166031400780ad1606260c0488095011e389c3d386f91c822a4a062c0ad0122025404980c50f9e1e94090816b027a02b404a8093148e26120b5c0ad11561a2406287cf0f0e1fc40b58e390a7e25320b5c0ad018a1f3c3d281210f86024404a84950bda16543fe40c5815a025404980c51d0a04860488095130e125c4bf40c5812a024c3ce80c51d0a05b44cd40c58f3a22ac34487f10d2a14fc4ab812112d1003e0078095012603143d187c71d0a21ba062c0ad001e21a40488095092e219a059c0ad001e0014059885b10d2031442b40b3815a024404a80b3035a1bc43ce8e6711ba257c0928e1f11f902ce05680050122025404788cb1262399c3d386f901650506007884a821f187448340b39c8224aa056c0ad016602540498e850fa21d2c087800502d5043e04a80931d0a1f1c40987d10e960244746898d11cd02ce00280ad001e0244047809310de248c49b8e8d0e921bdc3708a98815b22ac00787f1015a02cc0878141132a128c3288e48828302540498e850f9e1f1c3c38813131a38e4477410f82fa1654087814110bd05f64378957035a389471c4141812a024c0d686f50df21f1c0be40b3815a001449b810f125102b60028095012602b449b85951d0a1f1c1db88ca815b22ac252800f0fe216b472480ad0c26117c059899512fe12dc3198140816702540498e850f8616543558a470ffa0cc430f8bc3173e258a056c0ad016612bc45584a50fe216b4724800f02830254049818506fa3a12059c8ab094a003c3f885ad1c92126c0a080ad01660616437899503c206b437c87b509a902b604985e90bde18d405689048283129400787f1115616b47248095028219f4355886f132a07843ae81ac8283129424d88ab0fe216b472480b3132a12dc4bf40b387f6129404a80930b2a3a146ad85b50f921f0c19887d7178622ac3f885ad1c9202cc047814108720eac5ef87fc828331bc2f18357207104f62ca881c8243187c4a4400f9156001409e800e818b0ce404880951cce51645c4400f801e0314015400f801e031404a808f012608340a08121116a239c19c921120ae0b2491282b129290506048890b126623aca21874b102e1fcc497400f8122003c2578141121623aca21947b0fd10506062800f095e05040c68880828302440498140824303140908093031602440c88633108a06120c8c92f018a04840c5818d866e06420c5c091012622dc0a0c141116904860628121118612dc45e412182422b0425b891482430484048809306461d1c3e384030e96062c0c641918122024c19187470806023c1e6418d811e024c1e6893683170254049859b02fb16442f58662824303140be84b70241003e0628191031a03140c887210122023c1328037042216944508ea50326062c0ca81a90a66003c80c418ba6ca02448b0818b096e05f20d4c721012206542999152832b4d94048867f22bd064e8b791550a6645a20c8c09101261cac5ec915682430244047809312662b0446181211d19062e0488095012624cc56088c3132a3a342cd93730b1d061646585a1064903166038185018a27c20c2c401094e03140dc4183a8e606f20bec92f066e24520b5c90b1032232a062c17d016a05ac4c180c5097625d20b5c09502d62534449895682fb02d4253817d0c4602440499157050e09fc1f387f522b245b42ed915d0c9e45aa0becbd926062d52062c09112a22654062898282d702540478e4f021e1e0c3ce86d8828322c431a884482431d1c089c4030799001600288ab027a0014455812110f21fc4089802508f21a340a0817d030605aa0a0c091011e213c41781411179060e311865118c6060c4128ee91081060e048808f0246398c14a88690f261be4720417d89522e9a0b5c091011e217c41b894b028332dc7204121800a22ac01284790122023c46a81211071044e01284790122023c08988d5107204f4090c8610ea623ca089c879004a11e40898121027a2092090c02508f2044c0478093024609ec09087930e72085442b813d8fe219442c441218246398c311868d052a4cfc4b7897b10ce252c2d487f48227044c37993210f1a04840928980824326b446088d8822702440478e41035e042609089ac800b042408988ab000a04f40a08839028202544ad82bd11e5052e23e8024828305044d6809511b20af44624141812a024471387a70e961e8c3c287a10f1a398c3458623011e116c09288191066209435a8e4f106d04f64b78005108223744af93bb0f261ce410a88fc800b194409e88dd004a257c49d896f061a1a2c311808f0126131420a84b71eea) (q (ReplayFast.packedGroup 6 0x25c021803f007611e4344801d00e6027c2d08b4f16ba04345c1403b807616845c3403f8076025c01f8689164100fe04b803f0102044a01fc01d15a600fc03d859d163501ee04b804308f201cc5488b1d157e08dc50440438086027203cc3a30345019e00e8ad28087068c00e8043141207745694043961a2a4404c806700f201ec03e815f003a2b4c504804316020c5c9dd869d015a41e422a87890f2617dc17382e90dc61d5c3cb86f902d206ac0a2819d0dd21bac0c683bd07360e045d5843d02e60cec1ad409982be04d4548807d1e96301484940138026001204bcb191552282400e8097176e2b3c0928f6b1951025e5048aa91522078404b8731175a18846258d0c812f1d5c6e84083824a07a2040c003055901f608f81231495010e04e8b0d152204f4580401d803a00fe590803b95220b5431486430b2a048200ec025003a11e40d1803b008600fc580807d16b6142c4fa407d8a163172021c0250346007423c803b189e33fc4f6889f0b2a348201fc003004a068c00e84790076188401f8a4b1886279417189130e5e1ce439d8487049e336464484a90b52090201fc003003a068c08c8455004a11e401d868b018a077c25485a9267604f44d18d47138d00ee50f89ad17b62f9c28580fd02322fd42d08bcf03be2cfa00ec1a302960c3400e803b17b62f9c3fb8bf50a222fdc0558a988077007401d803f1a3e0bac69c403f8296007401d803f061a14445868f751a6e1cdc52c8bad18bd00fe1868d0919fe144469b8d0a8077188400e802f034a33fa017c50b034500765498a5718b62c0c0a08d1c801b112491340038c4a188c0018c9b04663c8a001c02f003a003431286230006326c7cc804301ee3582001c02f001a000c33986250c4619c426394750e2e068c26e843308fe05fc41f82ed18fa3b3200ec00d000619c401d8129003900ee5e2800c803b003400e803b02fe39cc01f86250c46311201dc03f003a003400186730c4a188c338882b0f020fac14c886d0076094201fc02f095e16c419a403b801a05e409a402f805e007401d8f19001a188c0bf848280771d3c006402f803a0034339866b09d623d4274401d8c4a188c204400d805e003400186250c46026429480a5003a35f474d8e7d195609d49cf86ad007608b42bd8ec28077000c312854b0102020c730803b007e057c29c81371bb1007631180a5013214a4017800d00061894338807d044e14e413489cf004207cc00e8cab1d1e0a7c648942b273e1ca435682cf06aa038c116809681c70204041803f02be04dc62b40a5814a527c00682051bfa018c3388673087218941148ef2814b00340018ebb00fb00346c9802f001a3a3c04c8623014a01042948625192e4e7c3568bbb045a01f2052c00d1ce1026600686250c460262017c00d0c4a188c01780998ae6010e2b28f1c805f00bc021407d801a18943118096805f00bc00685451e39010e017800d0086150478e40438c4a18042fe86230af6154a017c003005e003475d402f801a00742ed8f1f0a9e3c0c011c3dd034500766c9800d805e068c00e800d000619cc312866b0c4619c401180670af63b0c73b8e5901d6010c0e58efb0452091c1ea80310132082403e816502b23b6c0b78e16813314a40018ec30d5a1abc9cf86bb192e226474a8dc9057e153c0798c991e5a037c78a82a3037e3872021c0031d8618941d68429043e101c0888dc8803b0074011cc9b1b3d007600e8c9b1db6000c7618eed05421894335862306d63964071831506ae09a40af8c22803b003431286230af639da006c00d0346326c12a862519f24be2006c06300061894338822719f237f41da842901d9000e01786250c4615ec00680030ede367a006c0030c0217f40068c9b149e367c01192ea801b4b9c00186250c4600342bb85651b3e3c7479188f51db5003664d80030c4a188c7cc800d0466367a006c0f518c1000e04c80f9089a003404c8c9b07aa03e400e86010bfa000c16c94510149000e312800d01324be467c8c9b0c461c5c0d1947504ae11ec1198e770ce619c421b80031d5a07dc72c80e909ba3c9c0e38f15087a010c12e836f004600d4033866b0a2a04e40ac8ead1db605dc70b80ff031a0654165829b0ba63cb204bc57b1e39003664d80970346189431181cb075a101c1318f1d08523c8c6e4800d08fd098e31283ad080e025c0d1862307ba3c1c781847f0852057c3f38dbe839701dc0e5831a812f18941348227012d09760d1862308fe095e77b83df1e45010e02180411cd1095618e81cb83960b6c6c541cb87b20f746c34097812e026664d802f1e39025e3128623046609a404b8c9b058e3ab473b81cb04e218a45d2409781f22502017c6250c4608ca00ec01d013200bc04b88bb26b1087e339866b0ce2367c72c8f2302ce05940ac821f1c2d072e3128623039509466228dd2849f18cc19f9330847b12ac11e424589fa17647e4410398962a62009c61d0cc61ce43d9880f0e7a18c427980131c7e23ec19c8997106a32047e781030b9a172c0b0846d032508f63308e48846f12441908816843718843cd800484332014453421592d60eb438e8ec8842325e400c416b934a28b2067c16b01ad02de05b80ce84170b5467d41ef8f761da460740b7816e14b429591fa83db15bc31e827683d3377c2fc83f083c7147463f41df8952) (ReplayFast.packedGroup 6 0xf6c0d1426b87b2068a132c3df0345098e1e281a284c31214266425d890a100200ec49d0039095e24f801c84ab128400e425189860072127c45f0039091e253801c8483128c00e405d8cbe0072010c02100b9061632f8184835f16742fa406980d206ba03fc67500fd08ce30f8a54845f16744a941f189ee18c40f883ed08ae1f2c6fb8ea283ef349c08f41518082082413581f702a108b62b581a2843f34b44054219954a0684555416985ca0b8c0b4421585e60cba01dc03b165d024601d8090811f00ec04740b9807602e2105c03b1665081601d883083cf00ec65241dd8076274a0e9c03b0925072e01d86a2814300ec05041bf807634a20ddc03b12b106c601d8c58835700ec67041a5807630fa0cec03b19d5063601d8cf4830700ec5094179807630ba0bbc03b189905ce01d8b2882df00ec5b04169807630720b2c03b1591056601d8afc829f00ec58b414580762a020a1c03b1535050601d8adc827f00ec559413780762c2a090cb8d01bd047e01d8b3480af00ec02b411d807616d463840fb8b520ea413640f988c20072079c4b3160503963dd8769053903663dd87691691033e25480f8818313840d1403b99a6396c3f7861b00762bec3b1403b9cb61fb401d8f4311fe3eba01dc03b180e030201dc03b01b216845dc8a7480fb06ec6af403b85da039401d807d152629e45558ac119e20cfc1b9874516a62c9a03ec68d019e33c403e40cf85aa0aa203ec1a300fa15b41098e2080770bb4067803b03be0472067c0cf01f5039607280f3019f067c06740f381ca0bb407980fb95262aac5058d67160503ce33080d70c81039617680e5007619846a6811c81cb186c53c8aab0c5e2142067c2ed0182028c16a89eb164d030616a89eb142102ce01281a30cea199c9af838f00e6036c41f886307d6033c15a806e810f0e7c0d140298146199432f8669003a021c0598b7300520dac1b68481080206dc0bc87dc8053021c33380b305321e04043866701660a4c33286d7040200a41b583e70d2502ce66780c1016a1e0405940c1999e02d40598669036e05e40bd8ed6810f19a40798665010e057c334865f0146067c1aa836b26a206e424080b50506100406086c700521b5c365870b0dca5044a1e806b25e64eba060c0870cd219949c4836c810f021c33483ea810f080406080e5010d03ce14481b881cb197c20086690cbe02d472f818281830d7c0148ac6814712ac07d80a28167197c2008b388147028c2558c07075a0fac05982290db502ce05980250956028c1f581a3180e0eb4067935d015203ca059c4ab01460fac9ae8313095620fc100828d0165028e1c7811f180e028c01d81428147047c60383ad0d1a0e3c0af84ab099e09a40cf8355046615ec8d68efd018202cc37f86fd28421aec0908df920be03940518047007a473c1eb8fd082433bf40cd80ab051a3f448e782092461047e25580fb8292301c9ae80a9033611341fc40d78b5a12a405940cf819e4be423c803529561a2406b907701f604fc09040d788f2136408f813701ae4be40a08120823f52cc01a811e826f194c23c8145019e4be407d8136828b136423c80cf25f2050672881b6827f194c09b4121826a04e4090413d82f2424209cc22f16ed04de4b9809c825316b41b14121a1ae21ec7aa411fa5f2033a08cc6750531000e001853a8227000c159411180061ad207ec00304c103e6001824081ef000c24640f38006074a075c0030b85039e0018dca81c7000c99d40c58006053a059c003220502c60018f1a8157000c6b640a5800619da04fc0030c3102666cb843680fb00ec08e807d095a301c16a863f027e186ca2e87ed01321e2c7d3846a81330fcc3d9407d85aa27ac0d88a9880f7129400e401983ce006201dc03b05d901ce001800f18f500ee105803b05de1d8201dc03b00060b54346807305de01ec08e85ad0102339c00e807d28ba247c3f687310e86039c10c407d9732036203dc2d505de28cc53082e328ba1fb43f592bf023a000c3a186290d1a186c2d6808119ce28fc00e834b0fd20cfc18f8585091101ce1778a94807f02744b28350803b01cc569801d00f6057c0a5803e80f7007401f807d01320d04581807b19fd02664f2807d813a2c3401f8341061a01f40d1839f003a101c34585c90f1e1e2c3ba87ad07a6112404c83ad261a1a0468a8d3325be4444268847124bd026600e807d080e025e2249254803b00fc00e838f013a2c0403e81a3073e2a4426982e3155101f603e8af3000600fc00e838f0d16068c04b8bb311d22fd462e8d091a3e27d45ac82e31e22048c0a380b311f5025e04b838f09560fac34580a5074e027c04c40a5871e12ac5d385ad016a08540448d9a813f000c255835f03720f8c6b18863085a309204cc00309562fc4a28935d099213340588dc710462e8a04bc38f09560fac34580c3180e0f8c1d3835f099101f603e8af3007e0074012847d0d160c3460383a680fb000c00e803f0d161ad4676802508fa338c1a0807b86621b7a039ca91155201cc009c59d0c42004a039caa916360ce4310803f003a086c1cc8593048a167c1098bfd00e6301c579407386aa2e0c04f810c80cf159c0d1404385c60ce4353403f807e1684590861b0ec60dcc554403f94ee2c8400e803b980e047200ecaa900ce2a4410d803f003a16742d08b80803b)))) (q (q (ReplayFast.packedGroup 6 0x42e09f89548167001c256811f0166042a099c00700160d04345830d06da0ad4028931f05b10146003868b005203aa005c007001604cc0a78a950b522ff40288d6a829f002c099814517d604a40aa8a92825304a4003414586c2001a005c007028a053c00581df174e2a4c03d81551a762c4a0aac2eb1531053e003814502662fac6018d37152604a614584a902510516546861f152e2a3c53385a108aa1ea41f8808f1525050e30f84e514cd04ce116814300f22a32094c007026a2e9c0948132828706bc546414184021d3c76a413f800e2a343458079010e2a540618a8a826f08b454a408980ce2a5a00dc0070c0a25c41868661003616fc09b802901120fe436e826b0db624946674137826a04ca00dc0070d16006a099c1390d810226003860d0cce19a4302897128ea147c1dc8089061a00a41f582270e320f944e893ab0bf50256003824b0162184c6d84057812a04cc09b826500ae3dc209bd2850916458a099cfe304ca4a2a090c3d50889047e1f58200823b034c92f400f837a003c5e8411380f604ea07dc0070c7a15bc3408c7f17c503e6125824901ba0d3a077c007046222fc0b688a281bf200c49387228173264c63c4091941a2b5c5918aad1c3e2a5201bcfbb24ae09b4930403181ba132a003c1430062024400380b9006e023c0188137109a053a05cc0b9000e023c018813702e606840a740b9806202e2041cd3f055d010630f84550c661a82003c041000e060a020c143026e00c40414007800e00c40a18165008204fc0b481cb043618840b7930b023d01060e581430c4200c402081790c6a202c2da811e8083072c0b2814301be01043ea81a4808301043bc40df8062086a052c125046500c62ca811e80434c3c3b8826300ce068a004d475075a16b40188009075a16b4052802101120eca004c96b075a16b406f863d1146199432680210766063c1c38ee513c202c4089800901ba394c0ae880d030e01d206fc63d0aa600840c7409981321122069d26900463ee2057c28d216902a6116876081430904128801c813749141369246812b45ac954848b254101667aa90d70046432202bcfdd09163f8a020c041095a167c0ac4041826e12ac1238057139a010411d817280af12b40ac4041895606fc1234007828201042d0813f000e077409b861f1f9d01469a480fa8083001c0a2403b874a0a2201bc0070055005e1d483ab1785001e00b80a3008200ec30e8007006e0cb4195824d05c2047c0dd84f513ee1f2c3e388130b061f3422e8ad1131a06c201bc017095606dc08d8331000e02842c180410076187408f84f5006e0b8435081430e5e0bda01bc0410076047c2c1832f049a331a003c017095606e400b80a3105a12ac05780a900a2001c1288120800f005c25580a3105a02bc02880a903b200dc14a800680a303e400e824f01a500de00b80a3105a010460381e7007618741ff942903b23cd41c980df0c8e0afc305855d01de074c9bd4017980e010401d811f09ea00dc123861d0b06005c19880510536095425784530c2e2d2c197824d0d92050c171811c80a3005c01b824700ae119c04d8422802f015c020803b040a047c01b82470656185c12a801d002e0f94257805080af00dc123868f01c6015c02c832c80af010401d8205006e091c02b8059850e06e202bc331023e091c19786170c16185412a801d07ca3cd404a88291d460afc2ae820a806f301c020803b023e16d401b85d7031900de08f8041007613d430e8d2f033a117431981f7101e1f243f181550efd005e123813304aa007479a85d307fe00dc2828e23002d010602c8041023e301c02b85b5028616ac0d583ed0c421d8c3fe93210f86162c96585f7049a0bd4109832d29060bf204ac42b06590166020882d023e015c3308247053a1264257868f04a201640dc80a901be096c10a832f065a034c30b860b28520afc12a83e5012a01467e1820a8083010414e80a3048e119c6588051084606e430b861505e60bc41968059050609545a080708083028c0fe8041180e028c303811f03c630042af8221054a021c0bb41e38546047a020cc070a06301c051844903e2082c0f18355023e16ac0cf86610542057c682825d107a2d041498b85285e4ba42af82a507da474c94f91b71fba071c02084bc84bb112427f825d023d0a4e07386b10a3a0aea0f1c1e303e314a40e980a30286188408f8c0700ae0564079c3ed03e203cc7e141e38cde082c0f1829285470e5c110c221031a0bac0ce422181420fb41e787830f3a06fc24741e3844213fc051811f180e11243ad81e304bb30042af8177054a021c12e41779606107c0bb425d87da097494242938416028c08f8c070b56015c3308917285e0e5c2af82a505460b1c149829906d602bc19380e6854b063420f81a48547157c1e787870fbe179a150c3130906499214ec247053603e400e809b0c260e442d580d31aaa1564292429b848e095a119c45508d106ae0d5823303390a561278254851f021c235428d9e9e09b485b419183221ae2078c59f010e3d8a047c33301e20a2c0478182851711e401240f1866604e200dc01b06a60232070c36d014a03c414680e082c344440b0919a8513187421f427d86ba114213dcaaf0ac22ab213cc067155d068e1f081a284ef0efc0d14275877a068a138c3c1034509be1dd81a284db) (ReplayFast.packedGroup 6 0x13413782750325011e932802f02ea44448cd81c302f642e40cd9055008a069c0048055005203ec030802503e608941348e03121208d40238b12809b06541388068807b00a4030806b001200bc9328ca319f2089c92a92f904d2497c222837102ea05ec0cd8055222242e482a919b045603fc026884703e60642014c007001200bc932820308f222fc56280dd0582132c40d402180160b5c134819b007a4152004c007001205b476980211626019c1e88b148043001c004816d005216ac017926508f2011c5818b2504c6008492f839703b5011e00580291a6e2a5c56c8b071ae211545078c0701e22be2014c007001600bc932847905ae486c6a989f31a6e29f41648ad88013001c8e4802f24ca11e40048a3700522a3c588821714e900a67698029095e107451e4029896e499a004d1c9005e4994012826900b2486c00490550522011c0288fb902ea05ec88890b9233603fc0d38e0301921af45fd86d3278a1c1ca15806102562c7c0fa8c9705fe0c1422a88b304390026012819b1f7208243568029273e01b429480730012325c0304009800e499432685ad0a821514222842f01c60022039c007005e499423c80a924d101b62ba819924d1016602c90550016001c017926508f2094c01882b5056e206a02cc269007a3ee4028c0250052101c3f3403d80164994017817502f6097c5fc91112172466c15a83011c0500be04e8025805e00947dc402f82be4244045808d2172007c068815702c100968cd807702be059c61894632171006e2cf859d1871003e005800f16062b3c0f084d710121eb46258b08801f2a34552800f000e002c56783390c421a2458281ed160e324c0868237257e116455d894901022bba007c00b159e004c552400b807a2bfc01e800b16060bac584400b800e00f4007830d004a194c047802f00360eb400580a3026a08a4582822d218d006e003808f004a003c329801b061a002c05185ab020e051409a8d35018a0162005c02f007a2d94047800b08222a92017c007004a003c329801b0d1614fc0038025001e194c00d80d7000e003c113808f007a0c34005809d14e62c1410b802e807b001c007830d001600f4091809c807b00f42d0805114d2001c2c98025001e194c00d800b0586044c5b54051800e003c01286530036164c09d800b0b2a167c2ce8051058601ec57d4051801630f403d88270f261ce417d821318d6001c007830d004a194c345806c807b07a4005402f845a001c012800f0ca642842b1813d19b5003e007803d0272014401e800f026a00bc005805d07aa42dc1468263084901460288afe80bb301485c4051805e2c4c01e809d001602b440780070d163ad4649403d800e00bc007800b0c420a2c01e8b0f1626281c57f812500ce1a1c6a185930b3e01740898af0807b00bc01e8073007a00bc007800b00a2360469b8a0e80a300f4041863b005e003c00587890f261e5439c8bad141e12dc1318baa807b001c041828b001600f40284083800e0a2c5558aa7005e003c0058aa5155e27fc05d84b704c6311c6c040739a6e2c1a028cf6b160500be005862100a21674039802f16ce2bfa039c007007a01442ce807305162c3c4268b0280e7001c01e80510b3a25dc2af8511001e002c09a809d00e601e443290b5128e27ec5058129075901ce003809d001e04d401e868b196a16048354051800e1444007800b141a2c14092805116460a2c588809d109a1c7c2c98417019e2b0a028c0070a22133c3b0403d811e003c619800a803b12bc2598247003900a61d68096801f001c345836d00a2003c16f935d0892001c007868b06da014416f935d000e1a2c1b68051001e0b7c38a819f004a0d547dc919b20aa00f41a191110052052c003402982e206d2007c007004a020c051847d000e003c041868b06da00a41b4807304fe03840d9818103aa1fe41978cfc80e7020c9c28007010600943458369001e01cc0af8051014611241b68029033e0a0410780930c92039c050c0fd0889024e1348b750ec20eb4114822d018d003e0038083004a003c0494083800e1a2c1b4836d056a0d34003805101060eb4345836d1b46025e11492548107001c345836906da01449bc8083012e2e440da4097800e0a2c01580070d160e9a041c0070a22001c345836d00a2368c0904073800e007c3458369025e34540c04051800e0144059814a80a3001c345805106da5144145811119f9003e0cd87fa8017020c003800f05160c3400583ad00e6025a041c007001e030c5468a8f061a14440108a9680e7002c0be8258801f001c005800f075a00940398653003611f404789ad15162a3c5468a83051e020c3c682410292050a007c007001e04d4012847d011e26b45478a8d01862a0c041814720da056c23280a080e7001c0078135004a11f40478073216a030e0058b5e80e7001c0078135004a11f4047800b075a144454b92df151e098c85b400f800e26b4012847d00161a2c25583eb00e620fc06d811f1c92368c83b81d9018611145c8800e81874be46c88e5112e501ce00380250c96194c03980c3011204142a640c3800e009423e84ab03f6194c00d83eb135a002c0b18e51171e042a039c007004a11f425581fb0ca6006c1f589ad00160eb409b400b800e0094345800b095a04cc4d6847d07d602cc329801b03f6030c0398137826e)) (q (ReplayFast.packedGroup 6 0x2405c81bb022a25ac195859d02c200da00bc47d0061004600080310836164c008813b01f6032c00b401187aa29fc00880310026048c000802102ba03544c98d55088a0ea407a4021800200c400981710246054c00081150996050c06781671f6649348ad91952166073c4d4401380023254a5594630be202740b380de8023000400894ab14fe004c018401194fe00c400880138246165457d8b2716122c5405d8a99180e35c4508401180023254000811502da0cac2e7818c8003004403080750002004a00bd475027d004e5498aab0146226c07a801700262c8a00bc4ff016605b42d48c071906005c07d82731686090c01c401180c2041c03a800101ea12b400480490022024c3368665013200842e985568043041c2e98094802f05b411880fa802301d4030800101ea00c404181110166005c4048c07083a074c0148011023606040cd81f8802f0004004804913261df407a802100ea00c404e8141180a07947bb918b0592005c041811101d603145358b2b14d1005e602809d000225cc07a8bbd0376099401f9427002e0ae2010c0db00c20004023845500fe02cc01080e080ff00244c9877d008e132c25b8389243e176c9384061800203d4000807500fe080401880090efa06ec1ea804904961744030808d0106044407581671762034490b408d80021df403f880100ea019c13c8c0701a2237a03fc03100fe000403a817b0119023e4c98008811b066c0fc80f480ff3014004407580a2000403a8047161e2a3c5038aa7175a1ebc1e1407580a2000422a807515262aac0f58a0a80eb000401280090efa264c26584b707122d9c2ec921e80bb32b45414029951e2a5422a8020802300445568f6b1621004603c859d0f5500060188123013a00c40918029026a000402e906b021605f40088075009a01fc85a8079155901fe08583ad1946427411c808102cd01d60a38339008d004602e8031024600a409a90b30022053c046405d8062048c0148138802300a400840018062048c01481390062048c014813500ba00c40918029026a42241ea90b720d602bc7a78973001203a44d684dd0e3642ec0008471008e2c4c4eb81c104ee06a2038c0bf067205cc0dc810901b5008e92d925300463ed2014c4ab0062048c1f58028806f026c7d94029801200a40188123013a13741a88935007e19fc23783e7065900a601881230052033c03f8006806300c4004803709b601c40c38c0900e900de01b80a9028a023c90e80c704c6034653e82c9012d031e01b81b6811f00dc054814507aa023c0db9218811f05141ea818924c501c600484db033d00de0a28037033601c4018810b0252023c2ba86070b5607140ce824102324f3438980d104c2139a038c0c70e2a37a404781210c0e01c42ba4037828a0024018810b0b9e00dc0c78da3033202040c64037828a00241ea80370062080408581930aea10ec38d851d07ea0a620c9c12900610636053816724a10516083808f021600c207ac449001100c60188107031a023c336866f01ea4874004899308921d3c04c84cb006e49b421481b119460a6207ac77d0011031e07a87150336064a018c1db24da076493785b70062031c65884cb183e075c3db824b167605120edc1db1626077625b8b2483b7173c0ed41b1836e12dc0d841db8b7649ba0c4c4af097609040c441d9806217520eac0a715f6087a0e9c0db154a2aec0d98c6c8313042c27440258c3e18840124075831201d20e7c4bb09662c3a007c00f1499072e2248cf302160304083811e837f029c9bd4091829201e40b0400b801602420ddc00b04f906e60058310807f002c01f4007847a001a0b6c16d000d06de0058d528367002c22c41b1801627ca0d7c00b097d06ae0058434834f0b3400341a586ee001a0cfc3c9000d06761ca8006832f065c003419980160d1a0cac405000d064e0058854832335ac003418f801651da0c6c65b000d061e6a8800683072944003417d8d02001a0bcc00b104105de00581ce82eb002c610417380160b420b7cb9b000d05a65ab800682cf002c4b2416580161a5a0b1c1ff000d05860058c2a82b7002c60c4159801622b20abcbfd000d0556005882c829f002c1ae414b801622220a4c00b0da1051600588428287002c323413f9c02001a09dc37b000d04de0058dae80cb002c0324133973a001a097ce99000d04ae00593c282531974003412388f2001a090d2ef000d047e32a80068227193c003410b8d12001a083c63d000d04160058a9e81fb002c66040f18016330a073c00b185903860058ad681b7002c56740d780162b32069c00b1401033e005820c8193002c65d40c780160b72062c00b0691030e0058cbe8177002c56d40b38ade001a056c00b185102a600582d68147002c56a409780162b62049c657000d023e32c80068117002c53640838c9a001a03dc00b181501de0058ab480e7002c187406d80161d7a034c2451d2d0166005859f0b2a3282028c00f140901360078a2a808f002c568404595060ce401ec00b150d00be0058463088d00a600384ab0d1213ac005820d06ba12ac5df82150b7100960078a1c804301e42ce8f62801300a4004803d01f60f5492f8021088a14740694021805e4994014803d01f60f5492f806100d600940ba817b0336008488890b920aa289c8cd921b01fe01140e1829f008e) (q (ReplayFast.packedGroup 6 0x1a407e40098016005c2cf8167004200141098c070012003c0f7401b8b3a002c0b380170042006c05687d5182d002660380088017059c0008021000a084c1138b432692437400580230b420364397800f257e041c27f8273044a080c2aa85b1169a1a0a011c6210cc6231c39c87bb01b20e6403d400b8c42164c3d9880f0322002a00bc167000a084c01080e50002188439c86630b2a1cc43ab872f257e005c34185d906b202ea00bc5f30c6a039c0d586a6801f1cbc95f8c93001e34ac341400f8042188439c86630b2a1cc43ab85d906b204da005cc931a5a2c4c0ee8684800300840028213000606940838627001e000425582410016008c072872f257e1a1464980308017000c0d2860b1cfe000c0d28107000212ac02884a9048200843108005042600d41c68ee302d500060078003034a182c0858021000a084c000800b01c60a14197400b834a189c0918023004900060d28605021602ac083800b01d633e40de8cbd0002005a012c10b01ca1cbc95f8b6d0d09008e0d28607029205dc01180e502ca1cdc39c89a50f22043c05285931c6e0582011c1a5020e056c2dd81490c0a042c00580eb02c202f40ba400f80060014109800f0042008c07287390216069430282270a7e18845b586628047000c00780cf000a069408393490046527486e80a90a6a048c0b78133004a09442e782c500de0ebc0e54025800a000c010800f034a041c9a4821313ce046c00082fb002e1cdc01683970f222dbc0a4400f800a009400784ab00f9003e0028003034a0cc40108213001e00b43dd805d05f500b631381070e5e4afc0538682804b001400181a5020e4d24011949d1791003e00181a5020e06cc007402380aa018c00b402190122cf40228a991a22004200ec0050b5604ec0b183830321004e103800d00be016c0da400d82aa00e4096802c8017069430281688013088c2d5813b0d62058a002c009045a004c002800b00122024053800d0c6a22442ee880a801b029c404800b15622abc2ca92c2800b004c294800d17be2ab454a8cd7000900360018107034a002c011942f032e065433685a90152047c22481a7208e00845fd8ac51f8a484c00681512395004e00e80130006007408381a50016032436f8046803b05e400581050176029c31a80118b2a202a005c0090016019c00e400b8016004401280138006041c0d280db032e0e5c051862b008d004611680088017002400183390016142413d8107034a167410c8aa680170ce400480450006059c012802f1562165413c801109fe0654015805d039900260098003001606943038107151a2a0c01e8a97021a23c4004880f18d21ee454a80790ab5004e001800b034a182c00983310656059a017c0db06722a92012c0e106722ab200ecaaf0672025a009c01d0006002c091810b0026020401b40138006002c00e84a9002618840d286270246042c20e8c10803b1884001800b034a041c0ea40138c42000c00581a5020e048c085812f0b520754005810b0006048c0c18397025e164c0d2860718d2007419c8013009a0a5c4ff40138672004c552401d81b60e5c2c9829701a6004e1cb85930006048c45784ee8017002c0098025003a1884171802f032a31a460380350672016406d84f10ffa010402340358c4218d401f8c73043600d201fc6350b762bec405403598e6062c078402f8026007466b821b01761884476401d803a2f7c48d8421153100765498025002618d4005819518d223fc2e78d110c263cac00e8a44804b004c31a800b004a00ac54c88ff019e00bc2da8eeb1015009653f86210026002c10d802b011602ec45c8076802707240058013180e0e343f086a91562154455140138056041406780a90392004c01a89672451002e0128aab14162c0c5498125175a104439785930b3a165495f800b02ae030c4788d44804b0144012803f0092015c516892d0341015e10d85951421012601280d3007f049401f80471ed6041201fc1251ae2387c5534025804a23b454c4037819e49fa01ac5b5020100ce0018cf90b5a3b3c05a858d1c162f0c03680ec801f036c026810d001d00660fa8018806312ec58940298b6a2ac2011c15f0005000609e8000804305fc000401f8226000200bc1230181004e1648a688023157c13c8107034900261648a66800701cc000c0010022000c03382790112086c04b40038002202400881be8003007c01880130246000c000855718de0022000c0010062004c0838003012619bc0918017005236343e98022800700c400080130246000c047815c8007005c10080210062004c00f80fb024600040198115022e25ac00184450092099c0b380368043007c018801301f6041c0918017000208043fc8d1512d6008402480a080430194000401f8002007c15f8064803f00c40098123002e00040108107003e14f42a28201006a4e6406e899301de111201ac0b1013e0374066401f8042041c0188001002605c40918017012619bc00f87d301720474011c71728ea015c12b401f8002008408380930cca005c00f8035022a045c69e80f7013e13fc4b58023012200da010c0f90001005e000841b006100460188001083600440008031002e048ca318c95295600d44b592f913ce02bc0388036802f005c010800900530004018817125f200d405c4021800200c400b81710022) (ReplayFast.packedGroup 5 0x2157c0018005152a02cc54b880907a22a62002ca8d00f21674546855f0be9000e40480050002007c2af800301b604141718635000e056404580b30b42025c44385bb01a6319c0b388e901ae021c2098eae800f041431a82e301b600141098001000e03842ce8887001204ac405400981b6007c2af833102ce198405d800d074a0cb4126823e800f041417180db003e157c05985ab012e16ec004833102ce061407180bb0b2a221c069800d000e03cc12340098b7618d406d8683101e1cc45d680d3180e035c2cf8426800700040028003001620242af800900020014001800b1012157c0598029155a16749bd400b82be20242af82e30c6a0ce4005835b10fe253c1e587570eb21d5403587310e7e1dcc95f88fb132e38fc02581d101fe170400c801508da11c435083750345002e19c82e302be157c1cc821b0b3a002c00780110d9e4c442ec8db48023167419c81f5002217649d983590e1a1d5c3828731043a012c47d4011838e0ce431a86831122203c40881ad192e1cc439f84c10e2223ec0428996801f0ce42dd804f192601ac0fa880f10221cc439f87c511f6265c02580ff043a084438181311205002e2ce833905c64f8499c830717ae1764407881100d607d40e187310f8a23ec02580ff043a08443819393273e05340988c90800b001400780690002157c546801100162a52008c809000a003c19c800101662a5c6498103101d003e01e80db000a0b8c0078017110d003e06d861f000a18d400786610256052c00880ba801f0014007826901a6036c000801f0abe006c006801301c20e9453d80530fae1f0439c8e4d024e177c28b822f0b822392009c001003e157c0598499012e004c05d401b807a167c006800e802f165405d401397ba091a006c0d301d6035a002c0051505002e03c92fe800b2024000855f000a02cc004caaf07a22ac2002c38515590006002821300420034000800b0b3a16840048aad003a29a2004c00504260084000800b0b3a0034034800f003a0382000c00d00120084002821300060004034800f003a004a007c6210116009c3dd4001801200040158021154a00240068005042600740198aad082e00ec551400d8012000401080050426000c0078017001a004e67c8012801b000c00282130042000400b8009001e029c2e7853516d2088c603800d0a02300422486b1255a02dc13c8069012d005e005859501762ac40d7804280170144310866300160dfa007c009000200843108005042629fc015866306fe0144005c7390f760172004c0210c42001410980090cc6231c39c87bb153900260108005042616742ca80090036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36072 : (runProg 6 (evenMask 217) (s36072,get4 s36072 0) p36072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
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
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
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
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,Z6893,(R u1 Z4 1)⟩,⟨(R u1 Z830 1),(R (R Z4908 u20 20) u84 84),(R (R Z7623 u40 40) u44 44),(R u1 Z830 1)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5401 u90 90),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2951 121),Z6188,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4135 u20 20) u84 84),(R (R Z7064 u44 44) u77 77),(R Z164 u20 20)⟩,⟨Z1106,(R (R Z5071 u20 20) u84 84),(R Z7798 u40 40),Z1106⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5517 u117 117),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6410 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4343 u91 91),(R Z7234 u44 44),(R u1 Z392 1)⟩,⟨Z1358,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R (R Z5756 u106 106) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,Z6632,Z3472,Z3472⟩⟩,⟨⟨(R Z593 u80 80),(R Z4614 u107 107),(R Z7415 u80 80),(R Z593 u80 80)⟩,⟨Z1680,Z5286,Z1680,Z1680⟩,⟨Z2729,(R Z5990 u28 28),Z2729,Z2729⟩,⟨Z3670,(R (R Z6789 u44 44) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3939 u107 107),(R Z6925 u77 77),(R u65 Z22 65)⟩,⟨Z897,(R Z4947 u90 90),(R Z7695 u28 28),Z897⟩,⟨Z1957,(R Z5432 u91 91),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6248 u77 77),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z267,(R (R Z4171 u20 20) u84 84),Z7093,Z267⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),(R Z7835 u40 40),(R u7 Z1137 7)⟩,⟨(R Z2346 u77 77),(R Z5604 u117 117),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3325,Z6460,Z3325,Z3325⟩⟩,⟨⟨Z453,(R Z4405 u117 117),(R Z7267 u40 40),Z453⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5170 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2608,(R (R Z5792 u107 107) u117 117),Z2608,Z2608⟩,⟨Z3531,(R Z6688 u40 40),Z3531,Z3531⟩⟩,⟨⟨Z653,Z4738,(R (R Z7451 u28 28) u80 80),Z653⟩,⟨Z1724,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1724,Z1724⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6024,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3737,Z6818,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4019,(R Z6961 u28 28),(R u1 Z38 1)⟩,⟨Z943,(R Z4975 u117 117),(R Z7729 u44 44),Z943⟩,⟨(R u7 Z1995 7),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6312 u28 28) u80 80),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4224,(R Z7147 u40 40),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z5108 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u63 Z2418 63),(R Z5639 u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3378,Z6524,Z3378,Z3378⟩⟩,⟨⟨Z497,(R Z4490 u100 100),(R (R Z7293 u77 77) u80 80),Z497⟩,⟨(R u63 Z1571 63),(R Z5201 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2646,(R Z5839 u117 117),Z2646,Z2646⟩,⟨Z3589,Z6725,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4763 u20 20) u84 84),(R Z7508 u44 44),(R u7 Z707 7)⟩,⟨Z1770,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1770,Z1770⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6076,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3783,(R Z6847 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4083 u106 106),(R Z7028 u40 40),(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R Z5043 u117 117),(R (R Z7750 u28 28) u44 44),(R Z1072 u117 117)⟩,⟨(R u121 Z2128 121),(R (R Z5484 u91 91) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6358,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z334,(R Z4288 u90 90),(R (R Z7183 u40 40) u77 77),Z334⟩,⟨Z1235,(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),Z1235,Z1235⟩,⟨Z2488,(R Z5715 u106 106),Z2488,Z2488⟩,⟨Z3430,Z6576,Z3430,Z3430⟩⟩,⟨⟨Z547,(R Z4566 u106 106),(R Z7369 u77 77),Z547⟩,⟨Z1639,Z5245,Z1639,Z1639⟩,⟨(R u56 Z2667 56),Z5942,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3620,Z6757,Z3620,Z3620⟩⟩,⟨⟨Z774,(R Z4828 u106 106),(R Z7588 u28 28),Z774⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5377 u90 90) u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6138,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3833,(R (R Z6874 u40 40) u44 44),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R Z6897 u44 44),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R (R Z4913 u20 20) u84 84),(R Z7627 u44 44),(R u65 Z849 65)⟩,⟨Z1930,(R (R Z5413 u90 90) u117 117),Z1930,Z1930⟩,⟨(R u121 Z2956 121),Z6202,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R Z7072 u28 28) u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨Z1114,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R (R Z7808 u40 40) u44 44),Z1114⟩,⟨Z2308,(R Z5543 u106 106),Z2308,Z2308⟩,⟨(R u126 Z3302 126),Z6420,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4369,(R Z7244 u44 44),(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2560,(R Z5762 u106 106),Z2560,Z2560⟩,⟨Z3495,Z6644,Z3495,Z3495⟩⟩,⟨⟨(R Z597 u80 80),(R Z4636 u117 117),(R Z7427 u80 80),(R Z597 u80 80)⟩,⟨(R u65 Z1695 65),Z5292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,Z6000,Z2738,Z2738⟩,⟨Z3707,Z6800,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3978 u20 20) u84 84),(R Z6934 u80 80),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z4953 u91 91),Z7703,(R Z913 u84 84)⟩,⟨Z1963,(R Z5437 u91 91),Z1963,Z1963⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6264 u77 77),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z287,(R (R Z4182 u20 20) u84 84),(R Z7102 u40 40),Z287⟩,⟨(R u7 Z1145 7),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z7846 u40 40),(R u7 Z1145 7)⟩,⟨(R u126 Z2388 126),(R Z5617 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3335,(R Z6476 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z461,Z4427,(R Z7273 u40 40),Z461⟩,⟨(R Z1495 u94 94),(R (R Z5176 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2613,(R Z5800 u107 107),Z2613,Z2613⟩,⟨Z3547,Z6708,Z3547,Z3547⟩⟩,⟨⟨(R Z674 u46 46),Z4749,(R (R Z7464 u44 44) u80 80),(R Z674 u46 46)⟩,⟨Z1744,(R (R Z5322 u90 90) u91 91),Z1744,Z1744⟩,⟨(R u126 Z2815 126),Z6036,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3756,Z6831,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4042,Z6969,(R u1 Z42 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z5007,(R (R Z7736 u28 28) u40 40),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5468 u91 91) u106 106),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z3105,(R Z6321 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z316 7),(R Z4259 u90 90),(R Z7153 u40 40),(R u7 Z316 7)⟩,⟨(R u56 Z1197 56),(R (R Z5113 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2451 u103 103) u127 127),(R (R (R Z5668 u100 100) u106 106) u117 117),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3385,(R Z6536 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z512,(R Z4518 u107 107),(R (R Z7298 u77 77) u80 80),Z512⟩,⟨(R Z1600 u91 91),(R Z5208 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2655,(R Z5858 u117 117),Z2655,Z2655⟩,⟨Z3595,Z6731,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),Z4779,(R (R Z7526 u28 28) u40 40),(R u7 Z716 7)⟩,⟨Z1787,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1787,Z1787⟩,⟨(R u63 Z2840 63),Z6094,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3803,Z6857,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,Z7041,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R (R Z5058 u20 20) u84 84) u91 91),(R (R Z7761 u28 28) u40 40),Z1076⟩,⟨(R Z2161 u46 46),(R Z5492 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3198 126),Z6370,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4316 u91 91),(R (R Z7197 u40 40) u80 80),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2503 u80 80),(R (R Z5721 u107 107) u117 117),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3445,Z6592,Z3445,Z3445⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4575 u106 106) u117 117),(R Z7380 u77 77),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5262,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u56 Z2677 56),Z5960,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3645,(R (R Z6764 u77 77) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z780,(R (R Z4864 u106 106) u117 117),(R (R Z7592 u28 28) u40 40),Z780⟩,⟨Z1874,(R (R Z5383 u90 90) u107 107),Z1874,Z1874⟩,⟨(R u57 Z2933 57),Z6148,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3854,(R Z6879 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R Z6901 u77 77),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4917 u20 20) u84 84) u117 117),Z7654,(R u65 Z856 65)⟩,⟨(R Z1949 u46 46),(R (R Z5421 u91 91) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2960 121),Z6212,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4148 u20 20) u84 84),(R Z7076 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z7813 u44 44),(R Z1123 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5561,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,(R Z6432 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R Z4383 u106 106),(R (R Z7252 u28 28) u40 40),(R u65 Z421 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2581,(R (R Z5770 u106 106) u117 117),Z2581,Z2581⟩,⟨Z3503,(R Z6656 u40 40),Z3503,Z3503⟩⟩,⟨⟨Z609,Z4654,(R (R Z7439 u40 40) u80 80),Z609⟩,⟨(R u65 Z1703 65),(R Z5299 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2744 u61 61),Z6008,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3713,Z6807,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3988 u90 90),(R Z6939 u80 80),(R u65 Z30 65)⟩,⟨Z917,(R Z4959 u91 91),Z7710,Z917⟩,⟨Z1969,(R (R Z5447 u91 91) u100 100),Z1969,Z1969⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6276 u40 40) u77 77),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z291,(R Z4195 u91 91),(R Z7123 u40 40),Z291⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R Z7850 u44 44),(R u71 Z1158 71)⟩,⟨Z2402,Z5625,Z2402,Z2402⟩,⟨Z3353,Z6500,Z3353,Z3353⟩⟩,⟨⟨(R Z487 u90 90),Z4439,(R Z7278 u40 40),(R Z487 u90 90)⟩,⟨Z1553,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1553,Z1553⟩,⟨Z2629,(R (R Z5812 u107 107) u117 117),Z2629,Z2629⟩,⟨Z3564,Z6713,Z3564,Z3564⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4754 u20 20) u84 84),(R (R Z7469 u40 40) u80 80),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1761 u100 100),(R Z5341 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2825,Z6049,Z2825,Z2825⟩,⟨Z3762,(R Z6835 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,Z6990,(R u65 Z62 65)⟩,⟨Z1038,(R Z5019 u106 106),(R Z7740 u28 28),Z1038⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z5474 u91 91) u107 107),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z3116,(R (R Z6330 u40 40) u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z320 71),(R Z4272 u90 90),(R Z7158 u40 40),(R u71 Z320 71)⟩,⟨Z1210,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1210,Z1210⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5696 u100 100),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3413,(R Z6548 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z519,Z4527,(R (R Z7322 u28 28) u77 77),Z519⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5217 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2659,(R Z5894 u80 80),Z2659,Z2659⟩,⟨Z3611,Z6740,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4795 u90 90) u117 117),(R Z7548 u44 44),(R u7 Z723 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5366 u90 90),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z6112 u80 80),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨Z3809,Z6861,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4121 u20 20) u84 84),(R Z7049 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1083,(R (R Z5062 u20 20) u84 84),(R Z7766 u28 28),Z1083⟩,⟨Z2207,(R (R Z5504 u91 91) u117 117),Z2207,Z2207⟩,⟨(R u126 Z3204 126),(R Z6382 u40 40),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4330 u91 91) u106 106),(R Z7210 u40 40),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2507,Z5730,Z2507,Z2507⟩,⟨Z3451,Z6602,Z3451,Z3451⟩⟩,⟨⟨Z576,(R Z4592 u107 107),(R Z7398 u80 80),Z576⟩,⟨(R u1 Z1663 1),(R Z5272 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z5970 u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3653,(R (R Z6774 u40 40) u77 77),Z3653,Z3653⟩⟩,⟨⟨Z784,(R (R Z4872 u107 107) u117 117),(R Z7596 u28 28),Z784⟩,⟨Z1888,(R (R Z5388 u90 90) u107 107),Z1888,Z1888⟩,⟨(R u57 Z2940 57),Z6160,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3861,(R Z6885 u77 77),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3895,(R Z6919 u77 77),(R u1 Z18 1)⟩,⟨Z884,(R (R Z4937 u90 90) u91 91),(R Z7690 u28 28),Z884⟩,⟨Z1953,(R Z5426 u91 91),Z1953,Z1953⟩,⟨(R u121 Z2964 121),Z6232,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4162 u20 20) u84 84),(R Z7080 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z7827 u44 44),(R Z1128 u94 94)⟩,⟨Z2332,Z5600,Z2332,Z2332⟩,⟨Z3321,Z6448,Z3321,Z3321⟩⟩,⟨⟨(R Z436 u77 77),Z4391,(R Z7256 u28 28),(R Z436 u77 77)⟩,⟨Z1459,(R (R Z5165 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2589,(R (R Z5779 u106 106) u117 117),Z2589,Z2589⟩,⟨Z3521,(R (R Z6674 u40 40) u44 44),Z3521,Z3521⟩⟩,⟨⟨Z621,Z4667,(R (R Z7446 u28 28) u80 80),Z621⟩,⟨Z1713,(R (R Z5313 u90 90) u91 91),Z1713,Z1713⟩,⟨(R u62 Z2780 62),(R Z6016 u44 44),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3719,Z6812,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4011 u106 106),(R Z6945 u80 80),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z4966,(R (R Z7723 u40 40) u44 44),(R Z938 u20 20)⟩,⟨Z1976,(R Z5458 u91 91),Z1976,Z1976⟩,⟨(R u57 Z3033 57),(R Z6296 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z295,(R Z4216 u106 106),(R (R Z7132 u28 28) u40 40),Z295⟩,⟨(R u71 Z1167 71),(R (R Z5104 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 Z2411 63),Z5630,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3372,Z6512,Z3372,Z3372⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4470 u100 100),(R Z7285 u40 40),(R (R Z491 u90 90) u106 106)⟩,⟨(R u63 Z1560 63),(R Z5197 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2635,(R Z5824 u117 117),Z2635,Z2635⟩,⟨Z3570,Z6720,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u94 94),(R (R (R Z4759 u20 20) u84 84) u107 107),(R (R (R Z7479 u40 40) u44 44) u80 80),(R (R (R Z702 u77 77) u80 80) u94 94)⟩,⟨Z1765,(R Z5345 u90 90),Z1765,Z1765⟩,⟨(R u56 Z2829 56),(R Z6064 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3776,(R (R Z6843 u28 28) u40 40),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4067,Z7006,(R u65 Z66 65)⟩,⟨Z1049,Z5031,(R Z7745 u28 28),Z1049⟩,⟨(R u57 Z2091 57),(R (R Z5479 u91 91) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3120,(R Z6342 u80 80),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4279 u90 90) u107 107),(R Z7168 u44 44),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5122 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2481,(R Z5709 u106 106),Z2481,Z2481⟩,⟨Z3424,(R Z6560 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4554 u106 106) u107 107),(R (R Z7348 u40 40) u77 77),(R (R Z543 u91 91) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5227,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2663,Z5910,Z2663,Z2663⟩,⟨Z3616,Z6745,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R Z4806 u91 91),(R Z7561 u44 44),(R u71 Z751 71)⟩,⟨Z1821,(R Z5371 u90 90),Z1821,Z1821⟩,⟨(R u56 Z2882 56),Z6126,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3828,Z6866,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7056 u77 77),Z156⟩,⟨(R Z1100 u30 30),(R (R Z5066 u20 20) u84 84),(R (R Z7787 u40 40) u44 44),(R Z1100 u30 30)⟩,⟨Z2287,(R Z5512 u107 107),Z2287,Z2287⟩,⟨(R u63 Z3228 63),Z6400,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4335 u91 91) u107 107),Z7219,(R u71 Z370 71)⟩,⟨(R Z1312 u28 28),(R (R Z5143 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2521 57),Z5741,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3458,Z6620,Z3458,Z3458⟩⟩,⟨⟨Z586,(R Z4598 u107 107),(R (R Z7407 u44 44) u80 80),Z586⟩,⟨(R u1 Z1674 1),(R Z5280 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z5980,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3663,(R Z6785 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z819 1),Z4884,Z7610,(R u1 Z819 1)⟩,⟨Z1897,(R (R Z5393 u90 90) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2947 57),(R Z6172 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3866,Z6889,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,Z6894,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4909 u20 20) u84 84) u100 100),(R Z7624 u40 40),(R u65 Z840 65)⟩,⟨(R Z1922 u117 117),(R Z5403 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2953 121),Z6192,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4136 u20 20) u84 84),(R Z7065 u77 77),(R Z166 u20 20)⟩,⟨Z1108,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R Z7799 u44 44),Z1108⟩,⟨(R (R Z2294 u100 100) u106 106),Z5519,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6412 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4350 u91 91),(R Z7238 u28 28),(R u1 Z396 1)⟩,⟨Z1360,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1360,Z1360⟩,⟨(R u121 Z2542 121),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3488,(R Z6634 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R Z594 u80 80),Z4623,(R Z7416 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1689 65),Z5287,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2731,(R Z5992 u28 28),Z2731,Z2731⟩,⟨Z3671,(R Z6790 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3974,(R Z6926 u77 77),(R u65 Z23 65)⟩,⟨Z909,(R (R Z4948 u90 90) u117 117),(R Z7696 u28 28),Z909⟩,⟨Z1960,(R (R Z5433 u91 91) u106 106),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6252 u77 77),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z268,(R (R Z4172 u20 20) u84 84),(R Z7097 u28 28),Z268⟩,⟨(R u7 Z1139 7),(R (R (R Z5091 u20 20) u84 84) u91 91),(R (R Z7843 u40 40) u44 44),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),(R Z5609 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3326,Z6464,Z3326,Z3326⟩⟩,⟨⟨Z456,(R Z4407 u117 117),(R Z7268 u44 44),Z456⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5172 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2610,(R Z5794 u107 107),Z2610,Z2610⟩,⟨Z3534,(R Z6694 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z654,Z4743,(R (R Z7452 u28 28) u80 80),Z654⟩,⟨Z1726,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1726,Z1726⟩,⟨(R u62 Z2789 62),Z6028,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3738,Z6822,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4020,Z6963,(R u1 Z39 1)⟩,⟨Z956,(R Z4981 u106 106),Z7731,Z956⟩,⟨(R u7 Z1996 7),(R (R Z5465 u91 91) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6316 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4227,(R Z7148 u44 44),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R Z5109 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2431,(R Z5643 u117 117),Z2431,Z2431⟩,⟨Z3380,Z6526,Z3380,Z3380⟩⟩,⟨⟨Z499,(R Z4514 u106 106),(R (R Z7294 u77 77) u80 80),Z499⟩,⟨Z1574,(R Z5202 u90 90),Z1574,Z1574⟩,⟨Z2647,Z5841,Z2647,Z2647⟩,⟨Z3591,(R Z6726 u40 40),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z7512 u28 28),(R u7 Z710 7)⟩,⟨Z1771,(R (R Z5355 u90 90) u100 100),Z1771,Z1771⟩,⟨(R u63 Z2836 63),Z6080,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3784,Z6849,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4084 u106 106),(R Z7029 u40 40),(R u65 Z71 65)⟩,⟨(R Z1073 u117 117),(R Z5047 u117 117),(R Z7751 u28 28),(R Z1073 u117 117)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5486 u91 91),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6360,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4291 u90 90),(R (R Z7192 u28 28) u80 80),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2491,(R Z5717 u107 107),Z2491,Z2491⟩,⟨Z3433,Z6580,Z3433,Z3433⟩⟩,⟨⟨Z548,(R Z4567 u106 106),(R (R Z7372 u40 40) u77 77),Z548⟩,⟨Z1650,(R (R Z5254 u100 100) u117 117),Z1650,Z1650⟩,⟨Z2669,Z5950,Z2669,Z2669⟩,⟨Z3621,(R Z6759 u40 40),Z3621,Z3621⟩⟩,⟨⟨Z775,Z4851,(R Z7589 u28 28),Z775⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6140,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3835,(R Z6875 u40 40),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,Z6898,(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z4914 u20 20) u84 84),(R Z7628 u44 44),(R u65 Z851 65)⟩,⟨Z1931,(R Z5418 u91 91),Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z6204,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7073 u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨Z1115,(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z7809 u40 40),Z1115⟩,⟨Z2310,(R Z5545 u106 106),Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z6424,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4371,(R Z7248 u28 28),(R u1 Z404 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2563,(R Z5763 u106 106),Z2563,Z2563⟩,⟨Z3498,Z6646,Z3498,Z3498⟩⟩,⟨⟨(R Z598 u80 80),Z4641,(R (R Z7434 u28 28) u80 80),(R Z598 u80 80)⟩,⟨(R u65 Z1698 65),Z5293,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2740 u61 61),Z6002,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3708,(R Z6802 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3979 u20 20) u84 84),(R Z6935 u80 80),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4956 u91 91) u106 106),(R Z7707 u40 40),(R (R Z914 u84 84) u90 90)⟩,⟨Z1965,(R Z5438 u91 91),Z1965,Z1965⟩,⟨(R u57 Z3020 57),(R Z6266 u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z288,(R (R Z4183 u20 20) u84 84),(R Z7103 u44 44),Z288⟩,⟨(R u7 Z1146 7),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z7847 u40 40),(R u7 Z1146 7)⟩,⟨(R u126 Z2390 126),(R Z5619 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3341,Z6484,Z3341,Z3341⟩⟩,⟨⟨Z462,(R Z4431 u106 106),(R Z7274 u44 44),Z462⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z5178 u20 20) u84 84),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2619,(R (R Z5803 u107 107) u117 117),Z2619,Z2619⟩,⟨Z3548,Z6709,Z3548,Z3548⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4751 u20 20) u84 84),(R Z7465 u80 80),(R (R Z675 u30 30) u46 46)⟩,⟨Z1757,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1757,Z1757⟩,⟨(R u126 Z2816 126),(R Z6040 u77 77),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3758,Z6832,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4051 u20 20) u84 84),Z6984,(R u1 Z43 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5013 u106 106),(R (R Z7737 u28 28) u44 44),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R (R Z5469 u91 91) u106 106) u117 117),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3107,(R Z6322 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z317 7),(R Z4263 u90 90),(R Z7154 u44 44),(R u7 Z317 7)⟩,⟨(R u56 Z1198 56),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R Z5670 u100 100) u106 106),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3386,(R Z6537 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z514,(R Z4519 u107 107),(R (R Z7300 u77 77) u80 80),Z514⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5209 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2656,(R Z5864 u117 117),Z2656,Z2656⟩,⟨Z3596,(R Z6733 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4784 u90 90) u91 91),(R Z7534 u40 40),(R u7 Z719 7)⟩,⟨Z1788,(R (R Z5361 u90 90) u100 100),Z1788,Z1788⟩,⟨(R u63 Z2842 63),Z6100,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3805,(R Z6858 u40 40),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R Z7043 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5059 u20 20) u84 84),(R (R Z7762 u28 28) u40 40),Z1077⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5495 u91 91) u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3200 126),Z6372,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4319 u91 91),(R (R Z7198 u44 44) u80 80),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2504 u80 80),(R Z5723 u107 107),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3446,Z6593,Z3446,Z3446⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4582 u106 106),(R (R Z7390 u40 40) u77 77),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5264 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u56 Z2678 56),Z5962,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3647,(R Z6768 u77 77),Z3647,Z3647⟩⟩,⟨⟨Z781,(R Z4866 u106 106),(R (R Z7593 u28 28) u44 44),Z781⟩,⟨Z1876,(R (R Z5384 u90 90) u107 107),Z1876,Z1876⟩,⟨(R u57 Z2935 57),(R Z6149 u40 40),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3858,Z6881,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,Z6909,(R u1 Z15 1)⟩,⟨Z864,(R (R Z4919 u20 20) u84 84),(R Z7655 u40 40),Z864⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5422 u91 91) u107 107),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2961 121),(R Z6220 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z7077 u40 40) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z7823 u40 40) u44 44),(R Z1124 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5562 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3318,Z6440,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R Z4384 u106 106),(R (R Z7253 u28 28) u44 44),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2582,(R Z5772 u106 106),Z2582,Z2582⟩,⟨Z3505,Z6664,Z3505,Z3505⟩⟩,⟨⟨Z615,(R Z4658 u117 117),(R Z7442 u80 80),Z615⟩,⟨(R u65 Z1704 65),Z5301,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2772,(R Z6010 u40 40),Z2772,Z2772⟩,⟨Z3715,(R Z6808 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3995,(R (R Z6941 u40 40) u80 80),(R u65 Z31 65)⟩,⟨Z928,(R Z4960 u91 91),(R Z7713 u40 40),Z928⟩,⟨Z1971,(R (R Z5454 u91 91) u106 106),Z1971,Z1971⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6280 u44 44) u77 77),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z292,(R Z4196 u91 91),(R Z7128 u28 28),Z292⟩,⟨(R u71 Z1161 71),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u63 Z2404 63),Z5626,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3355,Z6502,Z3355,Z3355⟩⟩,⟨⟨(R Z488 u106 106),Z4443,(R Z7279 u44 44),(R Z488 u106 106)⟩,⟨Z1554,(R (R Z5185 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2632,Z5818,Z2632,Z2632⟩,⟨Z3566,(R Z6715 u77 77),Z3566,Z3566⟩⟩,⟨⟨Z696,(R (R (R Z4756 u20 20) u84 84) u100 100),(R (R Z7470 u44 44) u80 80),Z696⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5342 u90 90) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u56 Z2826 56),Z6052,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3763,(R Z6839 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4059 u90 90),(R Z6994 u28 28),(R u65 Z63 65)⟩,⟨Z1044,(R Z5024 u107 107),(R Z7741 u28 28),Z1044⟩,⟨Z2083,(R (R Z5475 u91 91) u107 107),Z2083,Z2083⟩,⟨Z3117,(R (R Z6332 u40 40) u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4274 u90 90) u106 106),(R (R Z7163 u40 40) u44 44),(R u71 Z321 71)⟩,⟨Z1222,(R (R Z5119 u20 20) u84 84),Z1222,Z1222⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5698 u100 100) u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3415,(R (R Z6549 u28 28) u40 40),Z3415,Z3415⟩⟩,⟨⟨Z520,Z4530,(R (R Z7327 u40 40) u77 77),Z520⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5218 u91 91) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2660,Z5898,Z2660,Z2660⟩,⟨Z3613,Z6741,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R Z4797 u90 90),(R Z7552 u40 40),(R u7 Z725 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5367 u90 90),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6114,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3823,Z6863,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4123 u20 20) u84 84),Z7050,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R (R Z5063 u20 20) u84 84) u106 106),Z7773,Z1088⟩,⟨(R Z2210 u44 44),(R Z5509 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3205 126),(R Z6386 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4331 u91 91) u106 106),(R Z7211 u44 44),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R (R Z5140 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2509 57),(R Z5734 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3454,(R Z6610 u40 40),Z3454,Z3454⟩⟩,⟨⟨Z580,(R Z4594 u107 107),(R Z7400 u80 80),Z580⟩,⟨(R u1 Z1666 1),(R (R Z5273 u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5972 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3654,(R Z6780 u80 80),Z3654,Z3654⟩⟩,⟨⟨Z811,Z4876,(R Z7607 u40 40),Z811⟩,⟨Z1893,(R Z5390 u90 90),Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z6162,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3862,(R Z6886 u80 80),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3903 u20 20) u84 84),(R Z6920 u77 77),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R Z4939 u90 90),(R (R Z7692 u28 28) u40 40),(R Z885 u20 20)⟩,⟨Z1954,(R (R Z5427 u91 91) u117 117),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6236 u77 77) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4164 u20 20) u84 84),(R Z7081 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z7828 u44 44),Z1129⟩,⟨Z2342,Z5601,Z2342,Z2342⟩,⟨Z3322,Z6450,Z3322,Z3322⟩⟩,⟨⟨Z440,Z4392,(R Z7261 u44 44),Z440⟩,⟨Z1461,(R (R Z5166 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2598,(R (R Z5784 u106 106) u117 117),Z2598,Z2598⟩,⟨Z3524,(R Z6680 u40 40),Z3524,Z3524⟩⟩,⟨⟨Z623,(R Z4679 u117 117),(R (R (R Z7448 u28 28) u40 40) u80 80),Z623⟩,⟨Z1714,(R (R Z5314 u90 90) u91 91),Z1714,Z1714⟩,⟨(R u62 Z2781 62),Z6018,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3722,(R Z6813 u40 40),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R Z4012 u106 106),Z6946,Z35⟩,⟨(R Z940 u20 20),Z4968,(R Z7725 u40 40),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5459 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),(R Z6300 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z296,(R Z4218 u107 107),(R Z7134 u28 28),Z296⟩,⟨(R u71 Z1169 71),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u63 Z2413 63),Z5632,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3373,(R Z6514 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4483 u100 100),(R Z7287 u44 44),(R (R Z492 u90 90) u106 106)⟩,⟨(R u63 Z1562 63),(R (R Z5198 u90 90) u106 106),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2642,Z5826,Z2642,Z2642⟩,⟨Z3572,(R Z6721 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R (R Z4760 u20 20) u84 84),(R (R Z7481 u40 40) u80 80),(R (R Z703 u77 77) u94 94)⟩,⟨Z1766,(R (R Z5348 u90 90) u117 117),Z1766,Z1766⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6068,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3778,(R (R Z6844 u28 28) u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4071,(R Z7011 u40 40),(R u65 Z67 65)⟩,⟨Z1051,(R Z5032 u117 117),(R Z7746 u28 28),Z1051⟩,⟨(R u57 Z2093 57),(R Z5481 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3121,(R Z6348 u80 80),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4280 u90 90) u107 107),Z7170,(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2482,(R Z5710 u106 106),Z2482,Z2482⟩,⟨Z3425,(R Z6562 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4555 u106 106) u107 107),(R (R Z7353 u28 28) u77 77),(R (R Z544 u91 91) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5238 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z5918,Z2664,Z2664⟩,⟨Z3617,Z6746,Z3617,Z3617⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R Z4808 u91 91),(R Z7568 u28 28),(R (R Z754 u77 77) u80 80)⟩,⟨Z1822,(R (R Z5374 u90 90) u106 106),Z1822,Z1822⟩,⟨(R u56 Z2885 56),Z6128,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3829,Z6867,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R Z7058 u28 28) u77 77),Z159⟩,⟨(R Z1101 u30 30),(R (R Z5067 u20 20) u84 84),(R Z7788 u40 40),(R Z1101 u30 30)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z5513,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨(R u63 Z3229 63),Z6404,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4336 u91 91) u107 107),(R Z7222 u40 40),(R Z386 u80 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2524 57),(R Z5743 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3469,Z6622,Z3469,Z3469⟩⟩,⟨⟨Z587,(R Z4599 u107 107),(R Z7409 u80 80),Z587⟩,⟨(R u1 Z1675 1),(R (R Z5281 u107 107) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z5984,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3665,(R Z6786 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4904 u20 20) u84 84),(R Z7613 u40 40),(R u1 Z821 1)⟩,⟨Z1902,(R Z5395 u90 90),Z1902,Z1902⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6176 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3868,Z6890,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,Z6895,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z7625 u40 40),(R u65 Z843 65)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5404 u90 90) u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6196 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4139 u20 20) u84 84),(R Z7067 u77 77),(R Z188 u84 84)⟩,⟨Z1109,(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z7803 u40 40),Z1109⟩,⟨Z2295,Z5534,Z2295,Z2295⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6416,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4355 u91 91) u117 117),Z7240,(R u1 Z398 1)⟩,⟨Z1361,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1361,Z1361⟩,⟨(R u121 Z2547 121),(R (R Z5759 u106 106) u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3489,(R Z6636 u40 40),Z3489,Z3489⟩⟩,⟨⟨(R Z595 u80 80),Z4627,(R (R Z7418 u40 40) u80 80),(R Z595 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5288 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2732,Z5996,Z2732,Z2732⟩,⟨Z3675,(R Z6791 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3975,(R (R Z6928 u44 44) u77 77),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4950 u90 90),Z7699,(R (R Z911 u84 84) u90 90)⟩,⟨Z1961,(R (R Z5434 u91 91) u107 107),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6256 u28 28) u77 77),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z269,(R (R (R Z4175 u20 20) u84 84) u117 117),Z7099,Z269⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R (R Z7844 u40 40) u44 44),(R u7 Z1141 7)⟩,⟨(R u126 Z2382 126),(R (R Z5613 u106 106) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3331,Z6468,Z3331,Z3331⟩⟩,⟨⟨Z459,(R Z4408 u117 117),Z7269,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5173 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2611,(R Z5796 u107 107),Z2611,Z2611⟩,⟨Z3545,(R Z6700 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z657,Z4746,(R Z7461 u80 80),Z657⟩,⟨Z1729,(R (R Z5319 u90 90) u91 91),Z1729,Z1729⟩,⟨(R u62 Z2790 62),Z6030,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3739,Z6823,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4026,Z6965,(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4983,(R Z7733 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1997 7),(R (R Z5466 u91 91) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6318 u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4255 u90 90) u91 91),Z7149,(R u7 Z306 7)⟩,⟨Z1177,(R (R Z5110 u20 20) u84 84),Z1177,Z1177⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z5648 u117 117),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3382,Z6528,Z3382,Z3382⟩⟩,⟨⟨Z500,(R Z4515 u106 106),(R (R Z7295 u77 77) u80 80),Z500⟩,⟨Z1581,(R (R Z5204 u90 90) u117 117),Z1581,Z1581⟩,⟨Z2649,(R Z5843 u117 117),Z2649,Z2649⟩,⟨Z3593,(R Z6727 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4766 u20 20) u84 84),Z7514,(R u7 Z713 7)⟩,⟨Z1773,(R (R Z5356 u90 90) u100 100),Z1773,Z1773⟩,⟨Z2837,(R Z6084 u40 40),Z2837,Z2837⟩,⟨Z3787,(R Z6851 u40 40),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z88,(R Z4086 u107 107),(R Z7031 u44 44),Z88⟩,⟨(R Z1074 u117 117),(R Z5052 u117 117),(R (R (R Z7759 u28 28) u40 40) u44 44),(R Z1074 u117 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5489 u91 91),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3195 126),(R Z6364 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4294 u90 90),(R Z7194 u80 80),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2497,(R Z5718 u107 107),Z2497,Z2497⟩,⟨Z3441,(R Z6584 u40 40),Z3441,Z3441⟩⟩,⟨⟨Z551,(R Z4570 u106 106),(R (R Z7378 u40 40) u77 77),Z551⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5258 u106 106),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u56 Z2671 56),Z5956,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3642,(R Z6760 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z777,(R Z4860 u106 106),(R Z7590 u28 28),Z777⟩,⟨Z1871,(R (R Z5380 u90 90) u106 106),Z1871,Z1871⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6142,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3837,(R Z6876 u40 40),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,Z6899,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4915 u20 20) u84 84),Z7630,(R u65 Z853 65)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5419 u91 91) u100 100),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2958 121),Z6206,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4145 u20 20) u84 84),(R Z7074 u80 80),(R (R Z192 u84 84) u100 100)⟩,⟨Z1118,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z7810 u40 40),Z1118⟩,⟨Z2313,(R Z5546 u106 106),Z2313,Z2313⟩,⟨(R u126 Z3306 126),Z6428,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4375 u100 100),(R Z7249 u28 28),(R u1 Z405 1)⟩,⟨Z1439,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1439,Z1439⟩,⟨Z2566,(R (R Z5764 u106 106) u117 117),Z2566,Z2566⟩,⟨Z3500,Z6648,Z3500,Z3500⟩⟩,⟨⟨Z605,Z4643,(R Z7436 u80 80),Z605⟩,⟨(R u65 Z1700 65),(R Z5294 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2741 u61 61),Z6004,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3710,Z6804,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3980 u20 20) u84 84),(R (R Z6936 u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R Z4957 u91 91) u107 107),(R Z7708 u44 44),(R Z915 u90 90)⟩,⟨Z1966,(R (R Z5439 u91 91) u117 117),Z1966,Z1966⟩,⟨(R u57 Z3021 57),(R Z6268 u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z289,(R (R Z4184 u20 20) u84 84),Z7115,Z289⟩,⟨(R u7 Z1148 7),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z7848 u40 40),(R u7 Z1148 7)⟩,⟨(R u126 Z2394 126),(R (R Z5621 u107 107) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3351,Z6486,Z3351,Z3351⟩⟩,⟨⟨Z467,(R Z4434 u107 107),Z7275,Z467⟩,⟨(R (R Z1497 u77 77) u94 94),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2620,(R Z5805 u107 107),Z2620,Z2620⟩,⟨Z3550,Z6710,Z3550,Z3550⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7466 u80 80),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5325 u90 90) u91 91),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u126 Z2818 126),(R Z6044 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3759,Z6833,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4052 u20 20) u84 84),(R Z6987 u40 40),(R u1 Z44 1)⟩,⟨Z1023,(R Z5016 u106 106),(R Z7738 u28 28),Z1023⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R Z5471 u91 91) u106 106),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z3114,(R Z6324 u80 80),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4267 u90 90) u100 100),Z7155,(R u71 Z318 71)⟩,⟨(R u56 Z1202 56),(R (R Z5116 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z5685 u100 100),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3388,(R Z6538 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z515,Z4523,(R (R (R Z7303 u44 44) u77 77) u80 80),Z515⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5213 u91 91) u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2657,Z5878,Z2657,Z2657⟩,⟨Z3609,Z6735,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z720 7),(R Z4793 u90 90),(R Z7541 u40 40),(R u7 Z720 7)⟩,⟨Z1790,(R (R Z5363 u90 90) u106 106),Z1790,Z1790⟩,⟨(R u63 Z2843 63),Z6104,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3806,(R Z6859 u44 44),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4105 u117 117),Z7045,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z5060 u20 20) u84 84),(R (R Z7763 u28 28) u44 44),Z1079⟩,⟨Z2202,(R Z5497 u91 91),Z2202,Z2202⟩,⟨(R u126 Z3201 126),Z6376,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4322 u91 91) u100 100),(R Z7200 u80 80),(R u7 Z342 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2505 u80 80),Z5725,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3447,Z6594,Z3447,Z3447⟩⟩,⟨⟨Z574,(R Z4590 u107 107),(R (R Z7391 u40 40) u77 77),Z574⟩,⟨(R (R Z1658 u80 80) u94 94),Z5266,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u56 Z2683 56),Z5964,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3649,(R (R Z6769 u28 28) u77 77),Z3649,Z3649⟩⟩,⟨⟨Z782,(R Z4868 u107 107),(R Z7594 u28 28),Z782⟩,⟨Z1879,(R (R Z5385 u90 90) u107 107),Z1879,Z1879⟩,⟨(R u57 Z2936 57),(R Z6152 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3859,Z6883,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R Z6912 u40 40),(R u1 Z16 1)⟩,⟨Z869,Z4929,(R Z7663 u44 44),Z869⟩,⟨Z1951,(R Z5423 u91 91),Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z6224,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z7078 u44 44) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z7825 u40 40),(R Z1126 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5577 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,Z6442,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R Z4387 u107 107),(R Z7254 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2585,(R (R Z5775 u106 106) u117 117),Z2585,Z2585⟩,⟨Z3517,Z6666,Z3517,Z3517⟩⟩,⟨⟨Z618,(R Z4659 u117 117),(R (R Z7444 u28 28) u80 80),Z618⟩,⟨Z1706,(R Z5303 u117 117),Z1706,Z1706⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6012 u40 40),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3716,Z6810,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u100 100),(R (R Z6942 u44 44) u80 80),(R u65 Z32 65)⟩,⟨Z932,(R Z4961 u91 91),(R Z7714 u44 44),Z932⟩,⟨Z1974,(R Z5456 u91 91),Z1974,Z1974⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6284 u77 77),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z293,Z4199,(R Z7129 u28 28),Z293⟩,⟨(R u71 Z1163 71),(R (R Z5102 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2406,Z5627,Z2406,Z2406⟩,⟨Z3357,Z6504,Z3357,Z3357⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4450,(R (R Z7283 u40 40) u44 44),(R (R Z489 u90 90) u106 106)⟩,⟨Z1555,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1555,Z1555⟩,⟨Z2633,(R Z5819 u117 117),Z2633,Z2633⟩,⟨Z3568,(R Z6716 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),(R (R Z4757 u20 20) u84 84),(R Z7472 u80 80),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨(R Z1763 u106 106),(R (R Z5343 u90 90) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6056,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3764,(R Z6840 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4060 u90 90),(R (R Z6996 u28 28) u40 40),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5025 u107 107) u117 117),(R (R Z7743 u28 28) u40 40),Z1046⟩,⟨(R u57 Z2086 57),(R (R Z5476 u91 91) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3118,(R (R Z6336 u44 44) u80 80),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4275 u90 90) u106 106),(R Z7164 u40 40),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R Z5120 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5700 u100 100),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3417,(R (R Z6552 u28 28) u40 40),Z3417,Z3417⟩⟩,⟨⟨(R Z540 u91 91),(R Z4537 u117 117),(R Z7329 u77 77),(R Z540 u91 91)⟩,⟨Z1606,(R Z5220 u91 91),Z1606,Z1606⟩,⟨Z2661,Z5902,Z2661,Z2661⟩,⟨Z3614,(R Z6743 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4803 u91 91) u106 106),(R Z7558 u40 40),(R u71 Z748 71)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5368 u90 90),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6120,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,⟨Z3826,(R Z6864 u40 40),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4124 u20 20) u84 84),Z7051,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1089,(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z7777 u40 40),Z1089⟩,⟨(R Z2212 u44 44),Z5510,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3207 126),Z6392,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4332 u91 91) u106 106),Z7213,(R u71 Z366 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5141 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),Z5736,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3455,(R Z6612 u40 40),Z3455,Z3455⟩⟩,⟨⟨Z581,(R Z4595 u107 107),(R Z7404 u80 80),Z581⟩,⟨(R u1 Z1669 1),(R Z5275 u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z5976,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3656,(R Z6782 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z814 1),Z4877,(R Z7608 u44 44),(R u1 Z814 1)⟩,⟨Z1894,(R Z5391 u90 90),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6164,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3863,Z6887,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3931,(R (R Z6922 u28 28) u77 77),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R (R Z4942 u90 90) u106 106),(R (R Z7693 u28 28) u44 44),(R Z887 u20 20)⟩,⟨Z1955,(R Z5429 u91 91),Z1955,Z1955⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6240 u77 77),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4166 u20 20) u84 84),(R Z7085 u28 28),Z247⟩,⟨(R u7 Z1132 7),(R (R (R Z5088 u20 20) u84 84) u91 91),Z7832,(R u7 Z1132 7)⟩,⟨(R Z2344 u77 77),Z5602,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3323,Z6452,Z3323,Z3323⟩⟩,⟨⟨Z450,Z4399,Z7265,Z450⟩,⟨Z1464,(R (R Z5167 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2602,(R Z5789 u107 107),Z2602,Z2602⟩,⟨Z3528,(R Z6682 u40 40),Z3528,Z3528⟩⟩,⟨⟨Z625,(R (R Z4733 u20 20) u84 84),(R (R (R Z7449 u28 28) u44 44) u80 80),Z625⟩,⟨Z1720,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1720,Z1720⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6020,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3733,(R Z6814 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4014 u107 107),Z6948,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z4971,(R Z7726 u40 40),(R Z941 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z5460 u91 91) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z6304 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z297,(R Z4219 u107 107),(R Z7136 u28 28),Z297⟩,⟨(R u71 Z1171 71),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u63 Z2415 63),Z5633,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3375,(R Z6516 u40 40),Z3375,Z3375⟩⟩,⟨⟨Z493,(R Z4486 u100 100),(R Z7288 u44 44),Z493⟩,⟨Z1564,(R (R Z5199 u90 90) u107 107),Z1564,Z1564⟩,⟨Z2643,(R Z5828 u117 117),Z2643,Z2643⟩,⟨Z3574,Z6723,Z3574,Z3574⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4761 u20 20) u84 84),(R (R Z7483 u44 44) u80 80),(R (R Z704 u80 80) u94 94)⟩,⟨Z1767,(R Z5350 u90 90),Z1767,Z1767⟩,⟨(R u56 Z2831 56),Z6072,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3780,(R Z6845 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4075 u100 100),(R Z7012 u44 44),(R u65 Z68 65)⟩,⟨Z1054,Z5037,(R Z7748 u28 28),Z1054⟩,⟨(R u57 Z2095 57),(R Z5482 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3123,Z6352,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z330 71),(R Z4283 u90 90),(R (R Z7173 u77 77) u80 80),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5125 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2485,(R Z5712 u106 106),Z2485,Z2485⟩,⟨Z3427,(R Z6568 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4556 u106 106) u107 107),(R (R (R Z7357 u28 28) u40 40) u77 77),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5239,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2665,Z5930,Z2665,Z2665⟩,⟨Z3618,(R Z6754 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z770,(R (R Z4809 u91 91) u117 117),(R Z7578 u28 28),Z770⟩,⟨Z1828,(R (R Z5375 u90 90) u106 106),Z1828,Z1828⟩,⟨(R u56 Z2891 56),(R Z6130 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3830,(R Z6869 u40 40),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7059 u77 77),(R Z162 u20 20)⟩,⟨Z1103,(R (R Z5068 u20 20) u84 84),(R Z7791 u44 44),Z1103⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),Z5515,(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨(R u63 Z3230 63),Z6406,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z387,(R Z4339 u91 91),(R Z7223 u44 44),Z387⟩,⟨Z1353,(R (R Z5146 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u57 Z2525 57),(R Z5748 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3470,Z6624,Z3470,Z3470⟩⟩,⟨⟨Z588,(R Z4602 u107 107),(R Z7412 u80 80),Z588⟩,⟨(R u1 Z1677 1),(R Z5283 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2722,Z5986,Z2722,Z2722⟩,⟨Z3666,(R Z6787 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7614 u44 44),(R u1 Z823 1)⟩,⟨(R Z1919 u103 103),(R Z5398 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2949 121),Z6180,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3873,(R Z6891 u28 28),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R Z6896 u40 40),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7626 u40 40),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5408 u90 90) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z6200,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4140 u20 20) u84 84),(R Z7070 u80 80),(R Z189 u100 100)⟩,⟨Z1112,(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z7804 u44 44),Z1112⟩,⟨Z2306,(R Z5538 u117 117),Z2306,Z2306⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6418,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4362 u91 91),(R Z7243 u40 40),(R u1 Z401 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2548 121),(R Z5761 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3491,(R Z6638 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z596,(R Z4635 u117 117),(R Z7421 u80 80),Z596⟩,⟨(R u65 Z1694 65),Z5290,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z5998,Z2735,Z2735⟩,⟨Z3677,Z6794,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3976,(R Z6933 u80 80),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4952 u91 91),(R Z7700 u40 40),(R (R Z912 u84 84) u90 90)⟩,⟨Z1962,(R Z5435 u91 91),Z1962,Z1962⟩,⟨Z3018,(R Z6260 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z270,(R (R (R Z4176 u20 20) u84 84) u117 117),Z7100,Z270⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R (R Z7845 u40 40) u44 44),(R u7 Z1143 7)⟩,⟨(R u126 Z2384 126),(R Z5615 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3333,Z6472,Z3333,Z3333⟩⟩,⟨⟨Z460,(R Z4422 u100 100),Z7270,Z460⟩,⟨Z1484,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1484,Z1484⟩,⟨Z2612,(R (R Z5798 u107 107) u117 117),Z2612,Z2612⟩,⟨Z3546,Z6702,Z3546,Z3546⟩⟩,⟨⟨Z663,(R Z4747 u117 117),(R (R Z7463 u40 40) u80 80),Z663⟩,⟨Z1732,(R (R Z5321 u90 90) u91 91),Z1732,Z1732⟩,⟨(R u62 Z2792 62),Z6032,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3741,(R Z6825 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,Z6968,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z4987 u117 117),(R Z7734 u28 28),(R Z966 u84 84)⟩,⟨Z2071,(R (R Z5467 u91 91) u106 106),Z2071,Z2071⟩,⟨Z3102,(R Z6320 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4256 u90 90) u91 91),Z7150,(R u7 Z314 7)⟩,⟨Z1182,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z5661 u100 100),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3384,Z6532,Z3384,Z3384⟩⟩,⟨⟨Z503,(R Z4516 u106 106),(R (R (R Z7297 u28 28) u77 77) u80 80),Z503⟩,⟨Z1582,(R Z5206 u90 90),Z1582,Z1582⟩,⟨Z2651,(R Z5848 u117 117),Z2651,Z2651⟩,⟨Z3594,Z6728,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z714 7),Z4776,(R Z7517 u40 40),(R u7 Z714 7)⟩,⟨Z1779,(R (R Z5357 u90 90) u100 100),Z1779,Z1779⟩,⟨(R u63 Z2839 63),Z6092,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3801,(R Z6852 u44 44),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4087 u107 107),(R Z7037 u77 77),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u117 117),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z7760 u28 28) u40 40),(R Z1075 u117 117)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5490 u91 91) u117 117),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3197 126),Z6368,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4315 u91 91),(R Z7195 u80 80),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2502 u80 80),(R Z5719 u107 107),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3443,(R Z6588 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z557,(R (R Z4574 u106 106) u117 117),(R (R Z7379 u44 44) u77 77),Z557⟩,⟨(R Z1654 u94 94),Z5261,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u56 Z2672 56),Z5958,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3644,Z6762,Z3644,Z3644⟩⟩,⟨⟨Z779,(R Z4863 u106 106),(R Z7591 u28 28),Z779⟩,⟨Z1873,(R (R Z5382 u90 90) u107 107),Z1873,Z1873⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6144,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3840,(R Z6878 u44 44),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,Z6900,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z4916 u20 20) u84 84),(R Z7645 u28 28),(R u65 Z854 65)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5420 u91 91),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2959 121),Z6208,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4147 u20 20) u84 84),(R Z7075 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z7812 u44 44),Z1121⟩,⟨(R (R Z2316 u46 46) u61 61),Z5559,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6430 u40 40),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4379,(R Z7250 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2576,(R Z5766 u106 106),Z2576,Z2576⟩,⟨Z3501,Z6652,Z3501,Z3501⟩⟩,⟨⟨Z606,Z4651,(R Z7437 u80 80),Z606⟩,⟨(R u65 Z1701 65),Z5296,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2743 u61 61),Z6006,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3712,Z6806,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3983,(R Z6937 u80 80),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4958 u91 91),Z7709,(R (R Z916 u84 84) u90 90)⟩,⟨Z1968,(R Z5441 u91 91),Z1968,Z1968⟩,⟨(R u57 Z3022 57),(R Z6272 u77 77),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,(R Z4192 u90 90),Z7120,Z290⟩,⟨(R u7 Z1149 7),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z7849 u44 44),(R u7 Z1149 7)⟩,⟨Z2401,(R Z5623 u107 107),Z2401,Z2401⟩,⟨Z3352,Z6492,Z3352,Z3352⟩⟩,⟨⟨Z477,(R Z4435 u107 107),Z7276,Z477⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z5181 u20 20) u84 84),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2623,(R (R Z5807 u107 107) u117 117),Z2623,Z2623⟩,⟨Z3563,Z6712,Z3563,Z3563⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4753 u20 20) u84 84) u91 91),(R Z7468 u80 80),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5327 u90 90),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6048,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3760,(R Z6834 u40 40),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,Z6989,(R u1 Z45 1)⟩,⟨Z1032,(R (R Z5017 u106 106) u117 117),(R Z7739 u28 28),Z1032⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5473 u91 91) u107 107),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3115,(R Z6328 u80 80),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z319 71),(R Z4271 u90 90),Z7156,(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2454,(R Z5691 u100 100),Z2454,Z2454⟩,⟨Z3390,(R Z6544 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z518,Z4524,(R (R Z7305 u77 77) u80 80),Z518⟩,⟨(R Z1603 u127 127),(R Z5214 u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2658,Z5886,Z2658,Z2658⟩,⟨Z3610,(R Z6738 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z722 7),(R Z4794 u90 90),Z7544,(R u7 Z722 7)⟩,⟨Z1791,(R Z5365 u90 90),Z1791,Z1791⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6108 u77 77),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3808,Z6860,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4107 u117 117),(R Z7048 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R (R Z5061 u20 20) u84 84) u100 100),(R (R Z7765 u28 28) u44 44),Z1082⟩,⟨Z2204,(R (R Z5499 u91 91) u117 117),Z2204,Z2204⟩,⟨(R u126 Z3202 126),Z6380,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4327 u91 91),Z7207,(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2506 u80 80),Z5727,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3449,Z6600,Z3449,Z3449⟩⟩,⟨⟨Z575,(R Z4591 u107 107),(R Z7396 u77 77),Z575⟩,⟨Z1659,(R Z5269 u106 106),Z1659,Z1659⟩,⟨Z2694,(R Z5968 u77 77),Z2694,Z2694⟩,⟨Z3651,(R Z6773 u77 77),Z3651,Z3651⟩⟩,⟨⟨Z783,(R Z4871 u107 107),(R Z7595 u28 28),Z783⟩,⟨Z1885,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1885,Z1885⟩,⟨(R u57 Z2939 57),(R Z6156 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3860,Z6884,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R Z6913 u44 44),(R u1 Z17 1)⟩,⟨Z882,(R Z4933 u117 117),(R Z7688 u28 28),Z882⟩,⟨Z1952,(R Z5425 u91 91),Z1952,Z1952⟩,⟨(R u121 Z2963 121),Z6226,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7079 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z7826 u40 40),(R Z1127 u94 94)⟩,⟨(R Z2321 u61 61),(R Z5590 u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3320,Z6444,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),Z4390,(R Z7255 u28 28),(R u65 Z428 65)⟩,⟨Z1447,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1447,Z1447⟩,⟨Z2586,(R Z5777 u106 106),Z2586,Z2586⟩,⟨Z3519,Z6672,Z3519,Z3519⟩⟩,⟨⟨Z620,Z4665,(R (R Z7445 u28 28) u80 80),Z620⟩,⟨Z1712,(R Z5308 u117 117),Z1712,Z1712⟩,⟨(R u62 Z2777 62),(R Z6014 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3718,Z6811,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4007,(R Z6943 u80 80),(R u65 Z33 65)⟩,⟨Z935,(R (R Z4962 u91 91) u117 117),(R Z7718 u40 40),Z935⟩,⟨Z1975,(R Z5457 u91 91),Z1975,Z1975⟩,⟨(R u57 Z3032 57),(R Z6292 u77 77),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z294,Z4203,(R Z7130 u28 28),Z294⟩,⟨(R u71 Z1165 71),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u63 Z2407 63),(R Z5628 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3359,Z6508,Z3359,Z3359⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4455 u117 117),(R Z7284 u40 40),(R (R Z490 u90 90) u106 106)⟩,⟨(R u63 Z1557 63),(R (R Z5193 u90 90) u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2634,Z5821,Z2634,Z2634⟩,⟨Z3569,Z6718,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u94 94),(R (R (R Z4758 u20 20) u84 84) u106 106),(R (R Z7474 u40 40) u80 80),(R (R (R Z701 u77 77) u80 80) u94 94)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5344 u90 90),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u56 Z2828 56),Z6060,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3775,(R Z6841 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4063 u91 91),Z7003,(R u65 Z65 65)⟩,⟨Z1047,Z5029,(R (R Z7744 u28 28) u44 44),Z1047⟩,⟨(R u57 Z2089 57),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3119,(R Z6340 u80 80),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4276 u90 90) u106 106),(R Z7165 u40 40),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5121 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z5703 u100 100) u117 117),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3422,(R (R Z6556 u28 28) u44 44),Z3422,Z3422⟩⟩,⟨⟨(R Z541 u107 107),(R Z4539 u117 117),(R (R Z7338 u40 40) u77 77),(R Z541 u107 107)⟩,⟨Z1614,Z5222,Z1614,Z1614⟩,⟨Z2662,Z5906,Z2662,Z2662⟩,⟨Z3615,(R Z6744 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4804 u91 91) u107 107),(R Z7559 u40 40),(R u71 Z749 71)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5369 u90 90) u117 117),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6124,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z3827,(R Z6865 u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7055 u77 77),Z141⟩,⟨(R Z1098 u30 30),(R (R Z5065 u20 20) u84 84),(R Z7778 u44 44),(R Z1098 u30 30)⟩,⟨(R Z2213 u44 44),(R Z5511 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6394,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4334 u91 91) u107 107),(R Z7217 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5142 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R Z5739 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R Z6614 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z582,(R Z4596 u107 107),(R (R Z7406 u40 40) u80 80),Z582⟩,⟨(R u1 Z1672 1),(R Z5277 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z5978,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3661,(R (R Z6783 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R Z4879 u117 117),Z7609,(R u1 Z817 1)⟩,⟨Z1895,(R Z5392 u90 90),Z1895,Z1895⟩,⟨(R u57 Z2946 57),Z6168,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3864,Z6888,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3935 u106 106),(R Z6923 u77 77),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R Z4944 u90 90),(R Z7694 u28 28),(R Z888 u20 20)⟩,⟨Z1956,(R (R Z5431 u91 91) u100 100),Z1956,Z1956⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6244 u77 77),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z263,(R (R Z4170 u20 20) u84 84),(R Z7091 u44 44),Z263⟩,⟨(R u7 Z1135 7),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z7834 u40 40),(R u7 Z1135 7)⟩,⟨(R Z2345 u77 77),Z5603,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3324,(R Z6456 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z452,Z4402,Z7266,Z452⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2607,(R Z5790 u107 107),Z2607,Z2607⟩,⟨Z3530,(R Z6686 u40 40),Z3530,Z3530⟩⟩,⟨⟨Z652,(R Z4736 u91 91),(R (R Z7450 u28 28) u80 80),Z652⟩,⟨Z1723,(R (R Z5316 u90 90) u91 91),Z1723,Z1723⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6022,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3735,Z6816,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4016 u107 107),(R Z6954 u40 40),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z4973,(R Z7727 u44 44),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5462 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z6308 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z298,Z4221,Z7145,Z298⟩,⟨(R u71 Z1172 71),(R (R Z5107 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 Z2417 63),(R Z5634 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3376,(R Z6520 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z496,(R Z4487 u100 100),(R Z7289 u44 44),Z496⟩,⟨(R u63 Z1566 63),(R Z5200 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2645,(R Z5833 u117 117),Z2645,Z2645⟩,⟨Z3575,Z6724,Z3575,Z3575⟩⟩,⟨⟨Z705,(R (R Z4762 u20 20) u84 84),(R Z7491 u28 28),Z705⟩,⟨Z1768,(R (R Z5352 u90 90) u100 100),Z1768,Z1768⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6074,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3782,(R Z6846 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,Z7014,(R u65 Z69 65)⟩,⟨Z1070,(R Z5038 u117 117),(R (R Z7749 u28 28) u40 40),Z1070⟩,⟨(R u121 Z2126 121),(R Z5483 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6356,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4284 u90 90),(R Z7180 u77 77),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5127 u20 20) u84 84) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2486,(R (R Z5713 u106 106) u117 117),Z2486,Z2486⟩,⟨Z3428,Z6572,Z3428,Z3428⟩⟩,⟨⟨Z546,(R Z4559 u106 106),(R Z7363 u77 77),Z546⟩,⟨Z1637,(R Z5243 u117 117),Z1637,Z1637⟩,⟨Z2666,(R Z5934 u40 40),Z2666,Z2666⟩,⟨Z3619,Z6756,Z3619,Z3619⟩⟩,⟨⟨Z771,Z4821,(R Z7583 u40 40),Z771⟩,⟨Z1834,(R (R Z5376 u90 90) u106 106),Z1834,Z1834⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6136,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3831,(R Z6870 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R Z7063 u40 40) u77 77),Z163⟩,⟨Z1105,(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z7792 u44 44),Z1105⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),Z5516,(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨(R u63 Z3231 63),Z6408,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4342 u91 91),(R Z7233 u40 40),(R u1 Z389 1)⟩,⟨Z1355,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1355,Z1355⟩,⟨(R u121 Z2535 121),(R (R Z5753 u106 106) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3471,Z6628,Z3471,Z3471⟩⟩,⟨⟨Z592,(R (R Z4607 u107 107) u117 117),(R (R Z7413 u28 28) u80 80),Z592⟩,⟨(R u1 Z1678 1),Z5285,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2723,Z5988,Z2723,Z2723⟩,⟨Z3668,(R (R Z6788 u40 40) u80 80),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z7618 u40 40),(R u1 Z828 1)⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5399 u90 90) u117 117),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2950 121),Z6184,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3874,Z6892,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36072 ok36072)
