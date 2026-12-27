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
private def s11852 : Store4 := (node (node (node (node (node (lf 155653) (lf 15101206729) (lf 1130517867491098672) (lf 155653)) (node (lf 10403094675) (lf 1859795) (lf 10403094675) (lf 10403094675)) (node (lf 1342104577880973346) (lf 3211591) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1597507) (lf 1130525561656688652) (lf 1597507) (lf 1597507))) (node (node (lf 2483134469) (lf 52232909840411) (lf 138004682801220) (lf 2483134469)) (node (lf 10404369013426501148690) (lf 17248821441) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3154468903) (lf 3416479) (lf 3154468903) (lf 3154468903)) (node (lf 1468229558850871362) (lf 1130496975293464602) (lf 1468229558850871362) (lf 1468229558850871362))) (node (node (lf 147335631970308) (lf 15504007363) (lf 147335631970308) (lf 147335631970308)) (node (lf 2080595991) (lf 3211535) (lf 2080595991) (lf 2080595991)) (node (lf 12953460881) (lf 123159530176596) (lf 12953460881) (lf 12953460881)) (node (lf 128107132035209) (lf 138002668584992) (lf 128107132035209) (lf 128107132035209))) (node (node (lf 2214731789) (lf 8121032807) (lf 2214731789) (lf 2214731789)) (node (lf 11476983971) (lf 3309863) (lf 11476983971) (lf 11476983971)) (node (lf 12953559197) (lf 1130494775062216712) (lf 12953559197) (lf 12953559197)) (node (lf 6376005711) (lf 1130517866820010022) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 548883) (lf 1794259) (lf 16846274744) (lf 548883)) (node (lf 10537312403) (lf 25233924200) (lf 10537312403) (lf 10537312403)) (node (lf 11879669925) (lf 3195211) (lf 11879669925) (lf 11879669925)) (node (lf 13624713411) (lf 137999044263958) (lf 13624713411) (lf 13624713411))) (node (node (lf 11074084997) (lf 6510338139) (lf 1130531063107223622) (lf 11074084997)) (node (lf 981886983818403986) (lf 3195139) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11879702695) (lf 3441023) (lf 11879702695) (lf 11879702695)) (node (lf 40136939708425) (lf 1130514567479771162) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 647199) (lf 15571108036) (lf 647199) (lf 647199)) (node (lf 14966579355) (lf 3162391) (lf 14966579355) (lf 14966579355)) (node (lf 4228177943) (lf 8043645209526441345082) (lf 4228177943) (lf 4228177943)) (node (lf 119860593516738) (lf 1130507971080994852) (lf 119860593516738) (lf 119860593516738))) (node (node (lf 3288604689) (lf 136355080093896) (lf 3288604689) (lf 3288604689)) (node (lf 160531180961796) (lf 3260715) (lf 160531180961796) (lf 160531180961796)) (node (lf 532543) (lf 1130512367248523272) (lf 532543) (lf 532543)) (node (lf 14027448523) (lf 1130507971483648042) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 1335443) (lf 117112082825364) (lf 1130517868430622782) (lf 1335443)) (node (lf 1269787) (lf 2056411) (lf 1269787) (lf 1269787)) (node (lf 103365905563812) (lf 3252619) (lf 103365905563812) (lf 103365905563812)) (node (lf 1614019) (lf 138000118136854) (lf 1614019) (lf 1614019))) (node (node (lf 145136608681988) (lf 1843297) (lf 1130525565817438282) (lf 145136608681988)) (node (lf 18143888236557) (lf 3178761) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819226795) (lf 7379562406379015110684) (lf 12819226795) (lf 12819226795)) (node (lf 57729259986953) (lf 137999715434528) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 1433745) (lf 1892455) (lf 1433745) (lf 1433745)) (node (lf 10625756950164884652048) (lf 3162395) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16644571321) (lf 8265123232001670463546) (lf 16644571321) (lf 16644571321)) (node (lf 14027366541) (lf 1130525563267301412) (lf 14027366541) (lf 14027366541))) (node (node (lf 11879456909) (lf 131407076245678) (lf 11879456909) (lf 11879456909)) (node (lf 11678310562) (lf 3391797) (lf 11678310562) (lf 11678310562)) (node (lf 864796144299262110) (lf 1130531058946473992) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13893198023) (lf 1130517867088445482) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 872488965) (lf 16510501062) (lf 138004682752062) (lf 872488965)) (node (lf 50031738740763) (lf 17181917372) (lf 50031738740763) (lf 50031738740763)) (node (lf 1433647) (lf 3449251) (lf 1433647) (lf 1433647)) (node (lf 1630279) (lf 138002265882646) (lf 1630279) (lf 1630279))) (node (node (lf 109960827576452) (lf 17181712592) (lf 16846274648) (lf 109960827576452)) (node (lf 1302559) (lf 3195149) (lf 1302559) (lf 1302559)) (node (lf 16040583343) (lf 1523770) (lf 16040583343) (lf 16040583343)) (node (lf 114912455614661) (lf 16845832224) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 1695919) (lf 9076870068535266394310) (lf 1695919) (lf 1695919)) (node (lf 2885984291) (lf 3244321) (lf 2885984291) (lf 2885984291)) (node (lf 9224227824150620029098) (lf 137997836271624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13960249484) (lf 1130507971215212582) (lf 13960249484) (lf 13960249484))) (node (node (lf 14027202705) (lf 2023635) (lf 14027202705) (lf 14027202705)) (node (lf 126455515504802) (lf 3350935) (lf 126455515504802) (lf 126455515504802)) (node (lf 175926223028256) (lf 1130496974353940492) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040714439) (lf 138004682588202) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 286725) (lf 15101206673) (lf 1130525564072607792) (lf 286725)) (node (lf 12013756563) (lf 1126035161941164210) (lf 12013756563) (lf 12013756563)) (node (lf 12550791339) (lf 3227975) (lf 12550791339) (lf 12550791339)) (node (lf 5033730115) (lf 138004682342412) (lf 5033730115) (lf 5033730115))) (node (node (lf 2483200005) (lf 122610245001371) (lf 1130514570432561222) (lf 2483200005)) (node (lf 102815008792731) (lf 141303889002688) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243499) (lf 3359103) (lf 4228243499) (lf 4228243499)) (node (lf 15503794375) (lf 1130500273828397082) (lf 15503794375) (lf 15503794375))) (node (node (lf 1187981) (lf 15504007331) (lf 1187981) (lf 1187981)) (node (lf 4228112411) (lf 3244303) (lf 4228112411) (lf 4228112411)) (node (lf 105564995960976) (lf 1736788) (lf 105564995960976) (lf 105564995960976)) (node (lf 1663051) (lf 138003608223776) (lf 1663051) (lf 1663051))) (node (node (lf 2214731785) (lf 8121032777) (lf 2214731785) (lf 2214731785)) (node (lf 12013887651) (lf 3162411) (lf 12013887651) (lf 12013887651)) (node (lf 1548445) (lf 1130496974085505032) (lf 1548445) (lf 1548445)) (node (lf 5302214727) (lf 1130525563401519142) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 548899) (lf 1728707) (lf 1130511271360757822) (lf 548899)) (node (lf 10537312389) (lf 25233924184) (lf 10537312389) (lf 10537312389)) (node (lf 11879669901) (lf 3277151) (lf 11879669901) (lf 11879669901)) (node (lf 13624729795) (lf 16844587030) (lf 13624729795) (lf 13624729795))) (node (node (lf 13221568645) (lf 6376087631) (lf 138004682817606) (lf 13221568645)) (node (lf 981886983952621714) (lf 3227907) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819243183) (lf 3539327) (lf 12819243183) (lf 12819243183)) (node (lf 57729796874311) (lf 1130517866014703642) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 647215) (lf 15571108004) (lf 647215) (lf 647215)) (node (lf 14966841503) (lf 3227927) (lf 14966841503) (lf 14966841503)) (node (lf 20804255782) (lf 8265006138411358617658) (lf 20804255782) (lf 20804255782)) (node (lf 14027415749) (lf 1130511269615927332) (lf 14027415749) (lf 14027415749))) (node (node (lf 5436088337) (lf 16040902862) (lf 5436088337) (lf 5436088337)) (node (lf 1351843) (lf 3309867) (lf 1351843) (lf 1351843)) (node (lf 516155) (lf 1130514566271811592) (lf 516155) (lf 516155)) (node (lf 14027448519) (lf 1130511270018580522) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 1597587) (lf 135254830104774) (lf 138001460691006) (lf 1597587)) (node (lf 32437539397651) (lf 2056379) (lf 32437539397651) (lf 32437539397651)) (node (lf 103365905563788) (lf 3375481) (lf 103365905563788) (lf 103365905563788)) (node (lf 1646789) (lf 138000520839190) (lf 1646789) (lf 1646789))) (node (node (lf 1188989885118226436) (lf 53332689952801) (lf 138004682850378) (lf 1188989885118226436)) (node (lf 86322065875085) (lf 3211529) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040452267) (lf 8043681221830785957916) (lf 16040452267) (lf 16040452267)) (node (lf 48933166948361) (lf 137999849668640) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 1695889) (lf 131407277777095) (lf 1695889) (lf 1695889)) (node (lf 10625756967207516225552) (lf 3195163) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 34638576050203) (lf 119859250413626) (lf 34638576050203) (lf 34638576050203)) (node (lf 13960298692) (lf 138004682539044) (lf 13960298692) (lf 13960298692))) (node (node (lf 14026940557) (lf 7047094321) (lf 14026940557) (lf 14026940557)) (node (lf 126455515504802) (lf 3522869) (lf 126455515504802) (lf 126455515504802)) (node (lf 105015844126878) (lf 138004682309640) (lf 105015844126878) (lf 105015844126878)) (node (lf 14966972619) (lf 138000118513706) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 1409359877) (lf 16510599366) (lf 1130517868833275972) (lf 1409359877)) (node (lf 50031738707987) (lf 3129406) (lf 50031738707987) (lf 50031738707987)) (node (lf 3288719403) (lf 3539321) (lf 3288719403) (lf 3288719403)) (node (lf 1468216364308684866) (lf 138002668584982) (lf 1468216364308684866) (lf 1468216364308684866))) (node (node (lf 1155085) (lf 1892579) (lf 138004683014238) (lf 1155085)) (node (lf 2214846491) (lf 3244301) (lf 2214846491) (lf 2214846491)) (node (lf 8781505959783715651750) (lf 119859653066816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 110514274869385) (lf 138001460477984) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 113261375897744) (lf 9076843046387410583718) (lf 113261375897744) (lf 113261375897744)) (node (lf 2886000675) (lf 3178789) (lf 2886000675) (lf 2886000675)) (node (lf 1548475) (lf 1130488177992351752) (lf 1548475) (lf 1548475)) (node (lf 1695823) (lf 1130511269750145062) (lf 1695823) (lf 1695823))) (node (node (lf 1204243) (lf 2023603) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 3375425) (lf 1400875) (lf 1400875)) (node (lf 106115691389105) (lf 1130500272888872972) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040845519) (lf 1130507971886301232) (lf 16040845519) (lf 16040845519))))) (node (node (node (node (lf 548869) (lf 1008921229322158224) (lf 138004682637360) (lf 548869)) (node (lf 1220629) (lf 2040055) (lf 1220629) (lf 1220629)) (node (lf 12550758563) (lf 3293511) (lf 12550758563) (lf 12550758563)) (node (lf 5033746499) (lf 1130507970007253012) (lf 5033746499) (lf 5033746499))) (node (node (lf 4630814725) (lf 120410684874907) (lf 1130517868967493702) (lf 4630814725)) (node (lf 120409073885339) (lf 3162371) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243495) (lf 3383707) (lf 4228243495) (lf 4228243495)) (node (lf 1035941177416278210) (lf 1130507970409906202) (lf 1035941177416278210) (lf 1035941177416278210))) (node (node (lf 10537246853) (lf 15638225061) (lf 10537246853) (lf 10537246853)) (node (lf 6375596059) (lf 3260687) (lf 6375596059) (lf 6375596059)) (node (lf 2523172) (lf 1884262) (lf 2523172) (lf 2523172)) (node (lf 1486237360290619458) (lf 16846274592) (lf 1486237360290619458) (lf 1486237360290619458))) (node (node (lf 3288473609) (lf 15638257865) (lf 3288473609) (lf 3288473609)) (node (lf 15235113123) (lf 3195179) (lf 15235113123) (lf 15235113123)) (node (lf 1564735) (lf 1130500272620437512) (lf 1564735) (lf 1564735)) (node (lf 6375989323) (lf 138004682555430) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 1161964990027153412) (lf 1728659) (lf 1130512370872401982) (lf 1161964990027153412)) (node (lf 152834129715218) (lf 141303956300009) (lf 152834129715218) (lf 152834129715218)) (node (lf 11476967565) (lf 3318163) (lf 11476967565) (lf 11476967565)) (node (lf 15235375299) (lf 137999715434518) (lf 15235375299) (lf 15235375299))) (node (node (lf 13221666949) (lf 12913153249393756454942) (lf 1130517869235929162) (lf 13221666949)) (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 16040468655) (lf 123155772080156) (lf 16040468655) (lf 16040468655)) (node (lf 44535120453641) (lf 1130531060154433562) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 1216014783430770704) (lf 15168209060) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 122058542669978) (lf 3277079) (lf 122058542669978) (lf 122058542669978)) (node (lf 20804255766) (lf 105565599039546) (lf 20804255766) (lf 20804255766)) (node (lf 14027415693) (lf 1130512369127571492) (lf 14027415693) (lf 14027415693))) (node (node (lf 5436219409) (lf 16040902830) (lf 5436219409) (lf 5436219409)) (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 105565935583406) (lf 1130517864806744072) (lf 105565935583406) (lf 105565935583406)) (node (lf 14966989007) (lf 1130512369530224682) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 1597603) (lf 14899888326) (lf 1130525565012131902) (lf 1597603)) (node (lf 50029725442067) (lf 2105595) (lf 50029725442067) (lf 50029725442067)) (node (lf 103365502861452) (lf 3408249) (lf 103365502861452) (lf 103365502861452)) (node (lf 1745093) (lf 138001460477974) (lf 1745093) (lf 1745093))) (node (node (lf 1188989885118226436) (lf 17181712606) (lf 1130525566220091472) (lf 1188989885118226436)) (node (lf 103364630364300) (lf 3227913) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (node (lf 48933703852041) (lf 138000118136864) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 1433759) (lf 131407277777063) (lf 1433759) (lf 1433759)) (node (lf 1335331) (lf 3244315) (lf 1335331) (lf 1335331)) (node (lf 172627486793754) (lf 8265123235300205346880) (lf 172627486793754) (lf 172627486793754)) (node (lf 13960298636) (lf 1130496976098770982) (lf 13960298636) (lf 13960298636))) (node (node (lf 11879456905) (lf 2056439) (lf 11879456905) (lf 11879456905)) (node (lf 15436406946) (lf 3424567) (lf 15436406946) (lf 15436406946)) (node (lf 1581121) (lf 137998104707084) (lf 1581121) (lf 1581121)) (node (lf 16040714443) (lf 1130525563669954602) (lf 16040714443) (lf 16040714443)))) (node (node (node (lf 2483101701) (lf 135254830104774) (lf 138001863344196) (lf 2483101701)) (node (lf 10404224882845128286226) (lf 17249018081) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3288719399) (lf 3187075) (lf 3288719399) (lf 3288719399)) (node (lf 12027736546106405347394) (lf 16846274582) (lf 12027736546106405347394) (lf 12027736546106405347394))) (node (node (lf 1206980094371930116) (lf 1859779) (lf 130854232850440) (lf 1206980094371930116)) (node (lf 2214846487) (lf 3326221) (lf 2214846487) (lf 2214846487)) (node (lf 1450033) (lf 1572928) (lf 1450033) (lf 1450033)) (node (lf 114912455614601) (lf 138001997414432) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 1187857) (lf 9076870067985174806694) (lf 1187857) (lf 1187857)) (node (lf 11208532131) (lf 3227943) (lf 11208532131) (lf 11208532131)) (node (lf 12685107357) (lf 137997836353544) (lf 12685107357) (lf 12685107357)) (node (lf 5436465227) (lf 1130512369261789222) (lf 5436465227) (lf 5436465227))) (node (node (lf 1543675923) (lf 2056419) (lf 1543675923) (lf 1543675923)) (node (lf 1342104577880973346) (lf 3547567) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 9445602264933595545776) (lf 1130507969470382092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1712209) (lf 1130512369932877872) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 286739) (lf 1745107) (lf 138001998348358) (lf 286739)) (node (lf 5704491029) (lf 2023655) (lf 5704491029) (lf 5704491029)) (node (lf 102266259726498) (lf 3342663) (lf 102266259726498) (lf 102266259726498)) (node (lf 13356277955) (lf 138004682407956) (lf 13356277955) (lf 13356277955))) (node (node (lf 9463472261) (lf 1826911) (lf 1130525565549002822) (lf 9463472261)) (node (lf 981886983952629915) (lf 3187075) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11879702699) (lf 3408255) (lf 11879702699) (lf 11879702699)) (node (lf 1646665) (lf 1130512368456482842) (lf 1646665) (lf 1646665))) (node (node (lf 1286285) (lf 15637979301) (lf 1286285) (lf 1286285)) (node (lf 12819095707) (lf 3293455) (lf 12819095707) (lf 12819095707)) (node (lf 2523156) (lf 2031736) (lf 2523156) (lf 2523156)) (node (lf 14698504387) (lf 1130496975964553252) (lf 14698504387) (lf 14698504387))) (node (node (lf 5435957257) (lf 16712016073) (lf 5435957257) (lf 5435957257)) (node (lf 1351717) (lf 3244331) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 1130507969201946632) (lf 4362592315) (lf 4362592315)) (node (lf 6375989319) (lf 1130500274902138922) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1597573) (lf 14295908548) (lf 1130514569895690302) (lf 1597573)) (node (lf 12416360585) (lf 140754200477880) (lf 12416360585) (lf 12416360585)) (node (lf 11879620749) (lf 3285391) (lf 11879620749) (lf 11879620749)) (node (lf 8338874188302428700867) (lf 137999849668630) (lf 8338874188302428700867) (lf 8338874188302428700867))) (node (node (lf 1122313) (lf 1008928926708908190) (lf 138002265997386) (lf 1122313)) (node (lf 18143888236565) (lf 3318163) (lf 18143888236565) (lf 18143888236565)) (node (lf 11745452199) (lf 1277980) (lf 11745452199) (lf 11745452199)) (node (lf 48933166964745) (lf 138004682457114) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 1302673) (lf 15570862244) (lf 1302673) (lf 1302673)) (node (lf 10625612834976808796176) (lf 3293463) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 16711688377) (lf 9150449853951027707962) (lf 16711688377) (lf 16711688377)) (node (lf 13624713357) (lf 1130514568150859812) (lf 13624713357) (lf 13624713357))) (node (node (lf 9731940489) (lf 16040706222) (lf 9731940489) (lf 9731940489)) (node (lf 1324114368627269666) (lf 3375413) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 105565935583390) (lf 1130525561388253192) (lf 105565935583390) (lf 105565935583390)) (node (lf 16040730831) (lf 1130514568553513002) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 106663500726404) (lf 16510599378) (lf 1130531062570352702) (lf 106663500726404)) (node (lf 50031738724379) (lf 2056381) (lf 50031738724379) (lf 50031738724379)) (node (lf 103365905514636) (lf 3424633) (lf 103365905514636) (lf 103365905514636)) (node (lf 1613957) (lf 138001997414422) (lf 1613957) (lf 1613957))) (node (node (lf 145140366835721) (lf 140752589668560) (lf 138004682899536) (lf 145140366835721)) (node (lf 103364630315148) (lf 3178765) (lf 103364630315148) (lf 103364630315148)) (node (lf 16040452263) (lf 123157785346106) (lf 16040452263) (lf 16040452263)) (node (lf 57729796874249) (lf 138000520839200) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 1695903) (lf 131407143297191) (lf 1695903) (lf 1695903)) (node (lf 2617548835) (lf 3178785) (lf 2617548835) (lf 2617548835)) (node (lf 102816351084699) (lf 123159932829786) (lf 102816351084699) (lf 102816351084699)) (node (lf 13557596300) (lf 1130500274633703462) (lf 13557596300) (lf 13557596300))) (node (node (lf 14026940553) (lf 2023651) (lf 14026940553) (lf 14026940553)) (node (lf 15436464295) (lf 3522875) (lf 15436464295) (lf 15436464295)) (node (lf 35738356162593) (lf 1130494775330652172) (lf 35738356162593) (lf 35738356162593)) (node (lf 14966972615) (lf 1130531061228175402) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 4630585349) (lf 66526963769429) (lf 1130525565414785092) (lf 4630585349)) (node (lf 10404368998033204142098) (lf 17249018049) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228259887) (lf 3219847) (lf 4228259887) (lf 4228259887)) (node (lf 1468229558448218178) (lf 137999044313114) (lf 1468229558448218178) (lf 1468229558448218178))) (node (node (lf 1206980094371930116) (lf 1859747) (lf 130854232883212) (lf 1206980094371930116)) (node (lf 4228128799) (lf 3162383) (lf 4228128799) (lf 4228128799)) (node (lf 1369129474381430800) (lf 1638472) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 128106595131529) (lf 138002265882656) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 1140957193) (lf 1908841) (lf 1140957193) (lf 1140957193)) (node (lf 11476967587) (lf 3260711) (lf 11476967587) (lf 11476967587)) (node (lf 1581245) (lf 1130493675550572552) (lf 1581245) (lf 1581245)) (node (lf 5436465223) (lf 1130514568285077542) (lf 5436465223) (lf 5436465223))) (node (node (lf 1812127763) (lf 2056403) (lf 1812127763) (lf 1812127763)) (node (lf 163831125229611) (lf 3162439) (lf 163831125229611) (lf 163831125229611)) (node (lf 1153027620231151792) (lf 1130512367516958732) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101206735) (lf 1130514568956166192) (lf 15101206735) (lf 15101206735))))))
set_option maxRecDepth 524288 in
private def p11852 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4740ee80cf006d018600d83a500fe018c05c8060836700fc00d83a500fe018c05c81b300c300cc03082b08367006400f832306f900fe19c8411007e102c0d98412867306d4209403f80360e9403f806301720234164831d056e0ce40e8803f06f90ce605881d106f90c8e0e8840a85ff05d4149816d02d20f6204ec09d05ab119c16a42b9803a00c20cfc25104e104261fc810907a503e6091811b07f500be02b80550571006e00d80c9018e02e402b8055052200bc1f1841507860af403183f502460ce41e8801d026200c4158831d05fe0b8c21881f10392109c00a8181031203e420f82510352067a171c05700aa078c213843b04af095c138402f805e006c047c05700aa09bc1f2402f80ae0154017826f08ad00be063802f05fe0c74158808f003a0b8c19183ba85c7023c00e802f05fe0c7415882bd05c60ed4191c06300610b8e017830306220b0c05c805700aa048c02682b980c60aca047c02f06060c4416180c701720ce41c283c90762048c031804c805f015417182b90646015c0178291079e07c40e483cd03020624047819a870b0af419c83c685730b8c15e80c70172015c02a829101e200540e483bf081e0ae41f7433980aa0c8a171c05506720e1412882e30796095c19183cc87970154228438580ae015407c827101ba0f4a19cc2bd018e02e402b8055067209c415e825105c6095c20683bd05720fb219cc419078a0fe415cc12302610ace13783c48037006c01e4121809e01540a1403d80aa0ce200dc0c700aa0a44149814900360eec031803105620acc18e831f057e0b2415c8385023a04841fd83e90216041c1be8011007a02b40544385818e02e41e5838500fb01f4046449183ca01321e5c0c70776018c064841501720a441498081015202b402681e503c2079c1e5840e891f0fec1c9c14907250bae18682ea891b0ebc0a983f8891704b4137448982a6027215dc05f007a00cc15a82ba85f30bc404080b6857b0a4c070412f85f20af2070c0e1025e041a109c27504fe084a243c04d015f02bc0194485825a11ea19cc05704de0e72195c12906450c5e11c822e85ef0c6418b42c7858e01320aac293067205ac149833902aa0bdc17e832b0535120e0b5834c89030404173831105ba11fe17680b384a209aa00dc2910526006400d837d070a020405980a888fb04e423dc1ef04dd06e60dc835a88f307ec137447583de016a238c11b023a0f52237c185001911b622c817288d304e4137445f8102118a22dc0210272114a22cc05704dd0e260ed826e86bf0d7c1c480bb0715113e14883ef03e20fb21e5c3cb007f006401f42d985b20ad618882b4888f0a441b581f106d110261ef81f107b90f2e14881f106fe0734212438780d201941ae435f817a03041cf4321817602c4156c04d007e0afc18e82b6854f0ab4161804c827f013415f82c3054e0ab41588303027e00d2176c0db01dd0b8e0c281a085a307c421341838052111a09fc005033904f618e82c8826300740318031019f0134057c45b0561023e1e5835f03520f32010c2970526008403d8135011e04440708106804b03640e881cd084210cc01281830019027e12881a081270a4c0bd816c80f701ec22f83c480f701ec202808f85260c840b6407b80420f9414b813d0222023c03d80690789023e098844f03b6115c02d80cb087501ee08e829308ba05d40b640218042043408783f9080a046c03d80b90196031c21d839d075e0f1422b806908d901ee149807b026a05ca03dc3c50042043c202808f06e6019408683f907ca036c03d80ad08de0ebc08d829308be05b40ba813f08b20bb421b82a703a2073415282e3084210cc07e801f0306024c006408f80f602b423783af0812023c1e280af070d01ee1e28021021e1014034845f052605b40ba80cf073a0b5c03d8061854e0b240464021870611d41e28061025600841fc809f05a2032c063843b073a0ebc22b845f08d2013409080f107c90b4623a812b05260b4204fc47502560a4c04f82d1864205c204fc383078a004423183af016200841fc8297022a03741f28121002a018422f829100ae032c0e4843b073a10cc22b807f044211c2010c38308ea0f14030845f02560a4c1488109020e0f4c00880150042118c1d780b1007a0adc15382d108f205c402b80cb039210ec1ce843300fe088404f4479864211d614b82930226045c098847488ef045c23ac0df020d11ce0ef80c5009a0b0c1568303033511c604f804d05a60c7c160446980fe11a2237c2930522029a236c07f08d70134234c2c308cf0ab4165808c88cb0a4c0b94463818e0bc2190c17b081101ee03d807f06410abe170804d055e0b1a230c0c10739117e05e839c88bb04fc02682ed08b70c7415f4459852201b409f82ed054e0afc02681dd03be115222bc29103ce079422ac42b03e210ca229c29302e6085e065821688a30c8c1e9421784fe085a227c293064b013c0288172864703740784321875e0bc61498291015505be13f8275043105b60b7805502d90bbe19082f0851f0c8c19282ee850b0a7c142814f051d11360b0829883e307c40c581c88897057c14c444983f6016a223c1c10071086e0df8038842f09d410b4215843609e410a41b986d608841b7418783d606e40c381a4888b058c14c4443864a0c8a220c28104f2096c12c813701e1) (ReplayFast.packedGroup 6 0x5dc1984391811e0e421e6c2bd030a066c0d783f2879706b40cd438f811e0e3a11cc291052a07dc117805b00f208e21e3c01d070a0fe415e83bd87ca05241ce4397830a0ae60cd81af0871042615f831d05620ae4084438583f60e141c6c13704dd0e160fd82ab07aa05241c8438183c6077c1f782d508590dee08f812507ad0bfe14983dd07da04cc08380d501dd02be1f782d5015d00be0fd848a803b0074017843a85cf07a403c805a805f0a4401781f104250ad60108418856710ac1e58420855f0064020402f84420074219402580a6050a00ec291003a009401781f103ea0d4c0e4842707ea062420f801f03520abc21a81cd0702017c19c8119026e0f8c06d80fd006a0ad417342af80ce077c1378119027210540618486805f009400e802f03de0abc08c813702660f8c1fa80db09010abe23d802f804a10c421a806703ba00bc02c8119026e04e409983e3082a0fd406d80c3017100be017826e854f07740c2822b835a0672017c025086210d4017841502db0a4c00d8172805f00940fc8427035a06140ee8067018600bc1fa8123027f013416183110606067404dc25104d900be14982bd020e0f8c06f8125007a0f42012c02f03fa026c0998137025a046402c8221018a0a440b681f1039a072c0e48181004a0abc1358251045604fc1ee422b83ce0a9c11542af80ca017c1bd422b86060b740ce81a905da0f6a012c221018a009422783eb00be00640f382b282db04cc09b812d023201641f783ff07be019409fc0db04d60944115803e805f026c09c811900b20884148802f078e103c20881c9030205b2017c09b026e04b408c805904420314148802f055e07c40e48181031202cc09f42b38352121a09fc0c505661004212841b00ca079c0d4813e8567031403381e102da0acc1ee42af885a0f7c03381e1055b036c05cc0b3007d00be04d813304420314017409b84de026613a827f03f20872039c2970526041c02d80df00e500ee004819a805f02e4227401d8132026c017803b0272007420a403b80360a4c00e8173082900be04b809905fe00ec0fe838d023204e401782af00be0064156403b85fe0a441c281f5039206040c481d900760e3408c8139005e05b41e3438d86720e1617f822100360a4c20782a9827205ca00ec29302a60fd415e813306a6041c1f1843101aa037c09283d1003a0aa423d84348553019c0ee803f009a09441608271063e07e4154846f084d0ce60fa826e85ff088404c829302a60bfc1c682bd0266041c06a835308460ce40f5826e80e701cc08b4353852604cc0838015052207d40e44339884610b41ef81f900ce078409282710643094401f42ff82a6026405cc1e7017207f40f782d5076a0094031801906420b8e08c826e85ab07bc155c13304dd02e60f3822100360a4414980af03ea072400a81810312076401d80b902da00940bac133020d05b603381ad08e502e61498119023e016c083807107cd02be14983bf07de10b403182bd0266041c0d683df01be04941e7803d809a0074057402f882a10441be822105fd00961fa837907e208840e683ee803700bc01e801b00ae01540ba8025074e095c233409582a60282012c16d012a032c0128291052602e420c813182a60d4a066c005006502e60b6803d057a0fe204ac03d012a05b402a805702ea008406c409582da00f40ba82e3004a0af405c804d00420b0418f82e505a602e41fc841900c3054c050800701f900960ba803d0172015c02a80cd01960094098809504ae10640a98061073902560658175007a0af405c8397012a01fc16a4131857a0fb412b83f881b30364091840d04ae106206cc2bd07d20fb412b8450812b0e5c1f6840d00fe1222012c0d902da0f1401e82bd02ea0fe419c80b10096025404b841307060774087843701fe0f4c01282e706220aaa06cc0cd019600f415e813101b20dd6228841881b3033406581310172013416082c3063e0c4417282cb078a025404b8339007a0af405c80b1011a0dd408780d8826305d419c803d057a02e402b805504ae0ef41f6840d0162048c1bf810f02620f32066c01b019a008419c803d00360334049817500ae015412b840685c7015c02a829104de115c21382e30709104e1488454878f0a44206841503e20884207438d889e08841fa417582ea032c2094175878e05d206cc391071a036407e43c7807a0af40b683f902da119c01e82bd078e02e4228804d05820c7c172815301fa00f402a80d501e1119e00d83ae88a3048c1fc4227844e104e0cc82128797007c0d48032878f05b40cc803d057a006c05c81df06460ebc1fc8021086e073420c838302a60f141ce80b100c10ec60918153001604020d8c1b1027d0e160f88430867300f414b82bd0222037401e805501e10c8e21581e308650bfe0e6840e85a303e408f83e88567036c01f42af852207940f3840f03e2103210bc3e5024a10620d9c2d1086100fe15780ee807b00fc01e417580ae01541378418807f00fc02b8055056500fe10b803e819f09bc010408f80fe023201fc0cf007e023a0b6c057013b0154137406180fe027201fc14900c602e401f81b30822018400c801d003e0df41e4840b021e073c247840f023a077422e40cf80c602e4149817502da0bfc0a4803f036610440308019003a007c1be83c90816043c0e7848f081e)) (q (ReplayFast.packedGroup 6 0x1c2049c1f500b200cc07c81090099023e0fa803307ce0fa408f807181720132019c01b006604a404781db00e209bc22b801b087608e421540718126076c094819903c601c4173848b064501c6038842c8127076c0ef81dd082604ec0388422811f0d7c049803302520f1c04780d9019d023e1e38093006604a404780d98342034e0f781f90849025602681350581024e1af8095006604a40b2809301a50256049803302520254047c0d9009a0b0c18882cb071a023a04ac09300660af40d6817106ea013415a82c306220c0c160831f05a600cc00e801b00e2066c0f58009012905c61c78032812705c404981ed004207e420341ed82e200840c0c27f04ea06640fd821c82e307b40b880c3036a07dc206417182e20ad401982bd02e20dd4026818103db07b4060c0c301820e520f6c171056a00cc15e817106ea0134161831106060b0418f82d3044e04a400e81ed02a60284004822b04a203da0f6c2bd07ea07cc0f5c2c306220c0c15e83cd07dd05c601982bd003a0a4414981fb03f206d40b881e1881a04c41f641b58186031420a417b83fa0a54119823702f505c60fa81fb00660af40da8171009a0eec09183b4836b07f401982bd003a0a5411b8171009a05ec119841502460fd20bdc29106ad05c601981290213026c080c2c306220c0c160831f05a60a9c1158097081d00ce00d8293020200ca069c26f056900ee00d812b052605c40bd83b8806700ec0da8033007610440f782b48077006c14880c30076076c084822f091608c40b4808f05920f1418e80d28213042422b843a8213076c245403b818600ec2458217021104be1d881c4807700ec10b812e834310ac0f58436825f030c084c04d003a0a441498131021100ee02c80c3006607d40f781f9085a0f842128185024a013416183110606026c0d04033825e00ec01982d90916085c1e94135863e0c2201dc03b025f076c0ef81dd0916104a01dc0c30076122c066c217009a0b0c18882cb011d01060d68134807700cc0fd8217007606b41e7403b81860134160831f06120afc18e82b103f607dc0f9801d0076108c06681c48077030c02682c306220c0c160831f05a60074020815300760282020c0c302120132019c12f008206cc01981b589160ad20d9c29103c207740d940338082122c10b80c3009a00cc01fc1b5087100ce160831f05a60afc18e82b1018600740848153014200040194003809a0afc18e82b1006a000c01f4041825e010420681f905690106097801d0082076c0618217009a0606160831f05ca04241d882c1063e0c240ed801d038a104a020c0c303b607d40fc842307ba049402682bf05820c7418f82b705ca0c240e2800507620fb4085804106fd04be0ef81ad025e122c10b81ed082a03140c041ed825e122c10b81ad03be030c0c0c04d05860c441818135833606040c2839d086504be09782b500b2077c00e81f5081e061409a809b054d04d6180831f06120712097c1df018604bc10b804d05860c4418182bf063a0ac40d681df060904be0fa80c3035a077c05c804d0246049405783d5030a042c0cd8377060e04bc15740b985820b0c18f831105a60c0c0cd80978186007400481850142054c057401d8036007405c809700ba018c032806707760edc09583c103da016a04bc01d012e0b5c09a847900410b5e04b83c7070602e4206813b0831034e16b80d2820304ac0b94097870602e415a8469012d034623482b4812f007405c83830522006c117848b04620f641fd83bb055611c405d839507d201fc06d808d05920b3418e830f05ae0ba4068809702010f4e1ca807f018211aa1e8c04d057e0b0c18e831105620c0c182c0cd033504660d681df04de046409c813307d20f6406d8305033606040c2839d081d0c16182830d05c202cc07743c7833205ba1afc09106bd0e7614881c8870702e400e82d983f60ad205cc0b900c601941db82d907050e66094805a8707122c1e2433987f2042c1c142d98172019c19c801c854b0e34209400d852207cc0e48189030203ec14b848b001a095e0e68112801b0f8420d80db003e06a401a82b1063a0a94006807f073501c614881c9031204a4173805b00e207620d7c1af0352107209dc13704ad03fe1cc814907bd02e61e380b903b6054c09180c302760e3404782cd061e0ba407f413b83b604ec15cc48b077904ee0b28297052a0a4c0b4817f069900de148801b03b608bc11880c30332078c0ef8323057210b423d83bf025a0ffc0bb803705b2034a05cc13b078e048c061804d05860c44165801d079e023c1c680b8811f023c1ce438f825209ba05cc01d079e0f1c09180c3009a0b0c18882cb071e036c0a480b907390f3e0fb81fb08550ae60d7842e82770ae409d43cb88660de60fd838c85730f1c09180c3009a0b0c188830305820c7c17283b107a204dc15c413b879e0f1c09180c3009a0b0c188830305820c7c17280fb02ca00741d883cb06720de409d80b303410f461e3812301860134161831106060b0418f82e5003a0ec41e58378879f0f1c09180c3009a0b0c188830305820c7c172801d07620f2c1bc812d05710de619c819b034206bc128827108710ce60f681fb086d0cc614881f30392062400d822f038605940488297052a113c1f581df03520fe41f881cd067208041bc80b5025a0ed40bf80b107ce) (ReplayFast.packedGroup 6 0xa401c401b83f602741488295062d00261dd80bb082a079400d82d503de0fec034800880370eec05d83fb00d2047420a81e5009a0b14187830b0442006c208404b85220a4c1a482210875002e00583bc8083012c0b74035852e0a4c23b400b808200bc1bd80c3006a0ffc1df817700d2002c22e4035805e01040998459052e04cc149810701be045c06a837b01860004005803503f6016c037805f06c900d614a829702fe0dec061829100ba017c037805b03de08dc03083e1076600d41f1406181860dec01d82c306220b7404d80ee80bf00041ae838702ee117202ec00105220a541498365076e100c037822100b607bc11b840104660d540b38350809706f401c403d84fa09d40de81c100790126148829306920a542188229046a0d2a020c02f052e0a54149817f00920f541eb83b302a60102024c295052e00bc0bf804902a6012c02e8149071501761498040809700bc1c94049852a0a5c0bf829307ce0ed40bb8482808305dc1a6403f852e044a006c00105220a4c1b1836506ba06e40a9800c807b096c135403b807610041e0843500d2124201dc1dd009a01b403583b6806f0a5411b829107ce0ed41fa83f1006b05dc110823306a900c61108030805f00bc02b848b056a00bc02b82b8805f00bc1de82b4806700041b9402f805e07e4096803300ea016a019c00106c20d640a48366805f09d413f802f043900c621d8295046e10dc148829302a60d4411983c4803f00041ae806b06d90076110801b846608b2003c1db03c604ec206400583ea0e32000c00102a9000e07c82d107cd000600d800100ba01940338003000a1004010813908e90016001800100c600ea001c003056a0a4c148801d026200040328003080a000402f8339000700040338065003a006c1488293000607bc245800502620fea001c00100ce019402e801b080204b402d81fb0131000600080210002000c0ed8468800300cc00e829705220a54149803500021014003815302fe0f14006c1770691001e20c80018006000409b8388800300f401a80030092012c000800d07b210341ca807f011a0b24166831d061e0ac416f803105da007c1288006801b00d40a98293003a0a4419a4001807a00d400181db003a024400d82970522078c0f38001082a103c11783bb039a072c10080b506fa06bc05883328003000c0f381e3000200cc01f800d006d00fe07d829704ae10c201ec00303b60004208838d07c205241cd40358066007401a8405052e0a4414a82b502fe0f140bb833a806b000c00583e9006a113c0f2838507e900d60f3838106620fd2005c1db0555001620083e7026601ca001c0030042000c09c816c8007002c15a803d018200140198003057a0b4401a403d818200140198003057a0b4402682c306220b2c1c8400b80020304002803300060af4168804d05820c7c17282d3026e00f4005841103de09c409d825104aa10340d88416807b04dc15e83f103de09c409d825104aa0fb40d883f6800f061c205400380060304066400380020304019800301a6001c07c8035055a0f6201ac04d05820c7c17282d30017007403040078002030400180d3000e0aac1f440078002030400180d3000a047c155844f07aa0134160831f06120004069801d04d60c8400581c48007000c003803301f2007402682c1063e0b4c172803500c20f6201ac2c306220b740f7847e800f000400e8291052604c42084003803a001c0f782d505c60fa4061804d00060b040d4831f07d60b4c18481cb012e07140574007800a00041f08411024a030c0384005806610140028165000200cc20081ef01a1001601984050066000420081ef071a00cc01e4001852200040ed81df03ba104c1528469000a07c407f840e800b077c0ee8413036600741488293081a108c1a98131066100060038021000e001415e8375003a000415a80c3009a0b0418f830905ca0102002c0c1000e085c02682bf063a0ac40008413000a00fc01a4005809a0b0418f8309003a00140e2407182d21172020c413025e0fe201ec48f07ad001e00d82930552000400e82910526001c15e838d03f20782003c0c1000200f4020800707b20aac004c11d055a0fa2003c001007a047c02682c1063e0c241698041003a0a44135807102a60284004800706420714204407180020104135825104de04cc02682c306220b7417f800304a606dc1fb404180b207ec0fc81b507ba1034092804d05860c4416e809b07ba0bb417f403d80660fec1fe80c303f20aac09d83e707ae0dec156400180e20084038846100e200f415e8000807b01c401e821700821184026404185860c44181804080e300f4234803d071a01c4061811880e306b4019807101f20f42038c03300e201ec1bd811d07b101ee01e81ad009a000c1a98133033e0402001c3d50166000a038c03307f60f9c1a98070807b0604230803d057a0604010800186ea000201ec03d08c200f403d808f01f600060d6804d05820c7c16982bf063a0ac400e8091006a000415a848d014101ee03d8216811f0a5c0198059052600f41fc810701be045c02682bf05860c7418882b10606023c1cb8432811f06640e782b2807b016400d829303f600f40b981b4807b00f400d805908c900f60fa8059035a00cc1498093011e041c06f807107b20fec1e4811d007901c60d6803306f6))) (q (q (ReplayFast.packedGroup 6 0x5621e8019087d003e00a808d02c602d404080590112091c05080ff03d200740a7826700fe0a7c0078130803b011c00a808d02c602d40408059021203b40758089048e03fc122801d01a2029c0c58214803b03fc0b180b5011a020405081e904d2003c04c801d012603240ab80b0803b0a4c06982f0801f05040078092802b0224023816301ba023405a8081008a01ac1268193032200b400b812300fe04140718269025202ac02780d303a9003e0078053002a01dc00e80f7006500761498031006604cc0068149003901de03b8119006501de07881370065014e14980270072014c03b832500dd036e081810501aa036c079405981da03ac00b402580b2009202ec12b00b9022e03280988113049404480fb002e03b4038404582c2022c02240f982c604ba06fc065044a037a037c06f03b102f605e801c809f074402780f8816302c40808016826704e4236413188b605f2097c2910531034610080d081730cf401e828901720c4a096c02700d2045a079c0a101e6037a038c071024b08f40924129852204a201ec03d04c20d1201ec12d04be068c07d803c825b098c19f412984120302092c1910491048e150844c8203082c06040b5808e02d206ec163008e045203cc0790731033e0b18047022d030e0b180ce805300a406e80c3020101760ad805c8187030c09182650185048e091823b0491048e0df81bb01ba030c01ec4410079047e0328059023d013e0278057040904060808038823f01e4102407d827a01f208dc17901720bea016c2930059046613a827d017e096c0fc829103e211a4001402d852e00b2084c1c70322075a07bc25501ed023e0f2808e81130224046410180a203c2066c079025a11d2049c009040901d60498106805701d401580388173110c0664073832a02e4039405f80be0512037c0ef0312000a00dc06f003503de09b80f681ff011c0eb40118526004207ec291085600840f8800281f708fc075824a81630a1c05840f9815602d207ac45b0005031e14c82f9016902de06380aa805b02d405b80110102117c016800301e7062400b4011802a004414880ab08c6015c077c39d000503960b4816b069d037e02381d481b30364066405b83ea016a06dc20303fe016a060c28705060904060409181b6046c0484045808a02da06cc28f028903560078045032e03540eb4067832a019a04ec293013901c6127824b032e01c2057c21f010e02ba064c05100a6032206ac1c903d2076203fc15f00fd034e02a8057019103460c980a0819f0a7414c40cd82d20a6a065c1f50266032608380150391025e0c980968163083414140af81620a2a054c19701da093200cc0190575029e06480ae80df0a4414980a90026029c02b81c9018e000a013c02700dd030e06e80f48183090c00b409f84a6027a057c1f3015d02fe135805904d902ee14d832900c2052a048c0fd05d6024203ec0bd00f902e61408210816702c41444007800e0102058c31505de051a057c223045d028602381d8811b058c046409f83f2069204ec15d0531026e105818d050501be0378038812f08ec04b409982c6011c089409784ca092201ec2870079017e02f831b0511024e07180e50505024608d82c6811f08840e24083810602aa046c047016d01fe14f829880f705a40a64073832a0932038c23f002d01ae11f823d002d01a603a802b0435019e103820e80cb01e40a14063819604e4224406186320bd202fc2fd05e501761498158800f070c00340018002111a026c0770305012e000836e809300041b6404180020daa01fc00106d100ee0008364806f00041b1403180020d82017c00106b900760008358803700041ad400d80020d9a005c00106e10026150844a800f000c09584528007000c04881548007002400183a9075e002c1d381e3030a001c15e83a5073e02fc00583a70742048c1d18069009a0b0c1888303026e003406e809f01e5003615e82970221001e00183a900120af41d7800b074e06140f18137074a0e840918485000e0eac1d681ab073e02fc035813e800f04a412a826c8007002400d800d081e0ad409b847b000e0eec05d83fb00d20af4001804d058a0c3c1858411071a07ec00e8414801b0a5414b801b02fe002415e800d07fe0efc1f7817702a60f2c024400d852a0a5c00d817f00120034017807700760102017c00900360a5414b817f001a0af4017803b006200dc01c816f0376074a01bc291052a013c0298316806300dc018815308060f0c0bb804a805f002409b847b005d00ee013802b03ad00be004813700360a5414b817f001a030c15e8003071a014c02b81fb007e00dc02e802700760b04161831f06220b9418183b104da002c1288255005e069c01c402f805e067421282730851003615e800d06f200ca00dc009003600cc03a8129057a0a5c13a827f06560454013803901ee00f60d182188037006c004812908f100be0f181dd0849006e00d840f082a088415a8415077612140bd841080370024017801b086500be004802f00660af414b832b007a045403a812904fa09d40138039038206f412c80f6807b10ec01883f8805f002400dc213001707e409d400982aa002c017840f056a0fec1dd83d9023a00041b38009003601dc01e805f0792035c0fd80bb04d60944077839505c201fc18682cf011900f60fd803c80bf) (ReplayFast.packedGroup 4 0xdc0068049003e0004018815303be0242002c005005200ca00cc24703a60064010401d817a00ba00cc13900b5005e0e6804d0032000a009c2470522015c00b801301de07240e9804d003311f40194017848e016400b801904fa09fc0e6818f0006066423e80fc8033091c0e9818b02dd005e1238297002b044c0ec848500230134019400f82c6011c007808d016a020400a809d088a03e406380b70022015402b806f020e022a00ac08d02c602d4040800f008e02b400b80dd013203b4075805901e6048409280cd009a006408f81a704ce054400a4019801e0a5400b809901ba00940b180b5024203b4046808101d603cc03c801900d601640c880ff008e042406681f104ba049406880c304d1005e00c8295011a058c05a8081008e005c02c8191021203fc04d815701a6020a00bc08d02c602d4040800f019e00b406a806b049a064400b8105003900b6067812702c602d400c8295001e029406f807480330a540468163016a020413c827b04ee02a400c8071049a0a340c980c104d1007609080aa803300640468163016a020402380590322042407f801d01a602aa00ec08d02c602d40408059024a0a3402381090032003c05180db0545006613b80a904f602340b180b50102003c02380dd013203ac02c812101e60424032805d0155)) (q (ReplayFast.packedGroup 3 0x49412582490326000c08781d1004e00ec02482730015000e14b8003007200ac02880350225000e14880f5039207d401940018526000400180eb048e04340ba801103b1000e1498001001e0a5c148827d049a064c0c8812d0036000c08b8007019600ca001c29301c200c40e7804303a2042c0018041009200ec0ee806d023a00cc04f8063007e012c0c2808f018a0252000c27d052e000408a824d0222073c034800680030a5c12380150086043c0098297002e00640bf8001001a0072000c297001e043c0098043002e00640bf824703a6070c002800d000200ea006c293004e025c13380b9017e039415a40018036) (q (ReplayFast.packedGroup 2 0xb6a001c0d900030cf414283470002019c1a14001800202bc0064001817200040018337000e0ca40024003801e02e4004832d0006002c1a0400985260022006c00f065d002e043803d0165000e01e805f000602ca000c0010011001e17b803d051100160b5829a8007039c042807280030a5413e80a90002) (ReplayFast.packedGroup 1 0x2000c0b4811b02d202ec14d80d7064e0ca41778061028e01ec01180e900fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11852 : (runProg 5 (evenMask 217) (s11852,get4 s11852 0) p11852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h55 h56 h63 h64 h75 h76 h80 h84 h90 h91 h107 h108 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u3 := (R (R (R (R Z4173 u20 20) u53 53) u84 84) u117 117)
  have u67 := (R (R (R (R Z4174 u20 20) u53 53) u84 84) u117 117)
  have u5 := (R (R (R (R Z4175 u20 20) u53 53) u84 84) u117 117)
  have u69 := (R (R (R (R Z4176 u20 20) u53 53) u84 84) u117 117)
  have u86 := (R (R (R (R (R Z5069 u20 20) u22 22) u53 53) u84 84) u117 117)
  have u26 := (R (R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90) u117 117)
  have u27 := (R (R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91) u117 117)
  have u102 := (R (R (R (R (R Z5144 u20 20) u38 38) u53 53) u84 84) u117 117)
  have u114 := (R (R (R (R (R Z5179 u20 20) u50 50) u53 53) u84 84) u117 117)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have good : Claims4 f s11852 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u102 Z2067 102),Z6516,(R u1 Z5 1)⟩,⟨(R u65 Z418 65),(R u121 Z2961 121),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1049 u5 5) u53 53),Z3644,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,⟨Z1659,Z6092,Z1659,Z1659⟩⟩,⟨⟨(R u1 Z41 1),Z2310,(R Z6628 u55 55),(R u1 Z41 1)⟩,⟨(R Z625 u5 5),(R u126 Z3306 126),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u7 Z1141 7),Z3875,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6248,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),(R u121 Z2547 121),(R (R (R Z270 u5 5) u22 22) u38 38),(R (R (R Z270 u5 5) u22 22) u38 38)⟩,⟨(R u7 Z716 7),Z3384,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u86 Z1222 86),(R (R Z5150 u20 20) u84 84),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1863,(R Z6332 u80 80),Z1863,Z1863⟩⟩,⟨⟨(R u7 Z336 7),(R u56 Z2671 56),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z849 65),Z3505,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 Z1542 126),Z5980,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u7 Z1986 7),Z6432,(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u121 (R u107 Z2121 107) 121),(R (R Z6568 u28 28) u55 55),(R u1 Z16 1)⟩,⟨(R u76 Z467 76),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u86 Z1103 86),Z3663,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u65 Z1692 65),(R Z6172 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u65 Z64 65),(R u63 Z2404 63),Z6648,(R u65 Z64 65)⟩,⟨(R Z650 u69 69),Z3319,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u71 Z1161 71),Z3883,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1822,Z6272,Z1822,Z1822⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R u114 Z2607 114) u118 118) u122 122),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z746 71),Z3422,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u27 Z1358 27),Z5513,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6368,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2717 u84 84) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z3522,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6004,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u71 Z2007 71),Z6460,(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2187 u110 110) u122 122),Z6584,(R u65 Z31 65)⟩,⟨Z599,(R u126 (R u121 Z3156 121) 126),Z599,Z599⟩,⟨(R (R u86 Z1124 86) u118 118),Z3854,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u114 (R u102 Z1744 102) 114),(R Z6188 u75 75),(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z2454,Z6664,(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z654,Z3351,Z654,Z654⟩,⟨(R u71 Z1169 71),Z4979,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1828,(R Z6296 u80 80),Z1828,Z1828⟩⟩,⟨⟨(R u71 Z321 71),Z2613,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z780 u12 12),Z3441,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5559,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u102 Z1963 102),Z6392,(R u102 Z1963 102),(R u102 Z1963 102)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z2877 u117 117) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z3564,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1603 u127 127),Z6024,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u71 Z2016 71),Z6476,(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6600 u55 55),(R u1 Z36 1)⟩,⟨Z615,(R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126),Z615,Z615⟩,⟨Z1129,Z3861,Z1129,Z1129⟩,⟨Z1765,(R Z6212 u75 75),Z1765,Z1765⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R Z6700 u55 55) u108 108),(R (R Z190 u67 67) u84 84)⟩,⟨Z705,Z3373,Z705,Z705⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5111 u20 20) u53 53) u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1845,(R (R Z6312 u28 28) u80 80),Z1845,Z1845⟩⟩,⟨⟨(R u71 Z332 71),Z2660,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z817 1),Z3471,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1495,(R Z5964 u75 75),Z1495,Z1495⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6416,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2956 121),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z969 u67 67) u91 91),Z3613,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6056,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u71 Z2022 71),(R Z6492 u55 55),(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u102 Z2071 102),Z6524,(R u1 Z6 1)⟩,⟨(R u65 Z430 65),(R (R u121 Z2964 121) u122 122),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u86 Z1051 86),Z3645,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u1 Z1666 1),(R Z6100 u55 55),(R u1 Z1666 1),(R u1 Z1666 1)⟩⟩,⟨⟨(R u1 Z43 1),Z2336,Z6632,(R u1 Z43 1)⟩,⟨Z628,(R (R Z3315 u120 120) u127 127),Z628,Z628⟩,⟨(R u7 Z1143 7),Z3880,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z1799 107),Z6252,(R u107 Z1799 107),(R u107 Z1799 107)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R u121 Z2548 121),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u7 Z719 7),Z3385,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5153 u20 20) u53 53) u84 84) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1871,(R Z6340 u80 80),Z1871,Z1871⟩⟩,⟨⟨(R u7 Z339 7),(R u56 Z2683 56),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z854 65),Z3517,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5984,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R u7 Z1990 7),Z6440,(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u121 (R u107 Z2123 107) 121),Z6572,(R u1 Z17 1)⟩,⟨(R u76 Z477 76),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u86 Z1105 86),Z3754,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u65 Z1698 65),(R (R Z6176 u75 75) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z65 65),(R u63 Z2415 63),(R Z6652 u55 55),(R u65 Z65 65)⟩,⟨(R Z651 u69 69),Z3321,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u71 Z1163 71),Z3886,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1824,Z6276,Z1824,Z1824⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R u114 Z2608 114) u118 118) u122 122),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z751 71),Z3425,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z5514,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R u102 Z1951 102),Z6372,(R u102 Z1951 102),(R u102 Z1951 102)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z2872 u117 117) u120 120) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u114 (R u86 Z897 86) 114),Z3524,(R u114 (R u86 Z897 86) 114),(R u114 (R u86 Z897 86) 114)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6008,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u71 Z2010 71),Z6464,(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u107 Z2236 107) u108 108),(R Z6588 u108 108),(R u65 Z32 65)⟩,⟨Z605,(R u126 (R u121 Z3157 121) 126),Z605,Z605⟩,⟨(R (R u86 Z1126 86) u118 118),Z3858,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u114 (R u102 Z1750 102) 114),(R Z6192 u75 75),(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),Z2463,(R Z6672 u55 55),(R (R Z163 u3 3) u12 12)⟩,⟨Z683,Z3352,Z683,Z683⟩,⟨(R u71 Z1171 71),Z4994,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1833,(R Z6300 u80 80),Z1833,Z1833⟩⟩,⟨⟨(R u71 Z322 71),Z2645,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z783 u12 12),Z3443,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1461,(R (R Z5562 u53 53) u117 117),Z1461,Z1461⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z6400 u55 55),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z364 71),(R u56 Z2897 56),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z966 u67 67) u84 84),Z3570,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6028 u55 55),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u71 Z2018 71),(R Z6480 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6612,(R u1 Z37 1)⟩,⟨Z618,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z618,Z618⟩,⟨(R u7 Z1132 7),Z3864,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z6216 u75 75),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩⟩,⟨⟨Z247,(R u121 (R u114 Z2535 114) 121),(R Z6708 u55 55),Z247⟩,⟨(R u7 Z707 7),Z3375,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1177,(R (R Z5119 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1848,(R Z6316 u80 80),Z1848,Z1848⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2663,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u1 Z823 1),Z3488,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5968,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z1977,Z6420,Z1977,Z1977⟩⟩,⟨⟨Z387,(R u121 Z2957 121),Z387,Z387⟩,⟨Z1023,Z3614,Z1023,Z1023⟩,⟨Z1637,Z6060,Z1637,Z1637⟩,⟨(R u71 Z2023 71),Z6500,(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z2081 u120 120),(R Z6532 u55 55),(R u1 Z7 1)⟩,⟨Z440,(R u121 (R u107 Z3047 107) 121),Z440,Z440⟩,⟨(R u86 Z1054 86),Z3649,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u1 Z1672 1),Z6136,(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u1 Z45 1),Z2339,Z6636,(R u1 Z45 1)⟩,⟨Z635,Z3317,Z635,Z635⟩,⟨(R u7 Z1146 7),Z3881,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1814 u67 67),Z6260,(R Z1814 u67 67),(R Z1814 u67 67)⟩⟩,⟨⟨(R u102 Z291 102),(R u114 Z2590 114),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z720 7),Z3386,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R Z5183 u20 20) u53 53) u84 84) u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z1893 u5 5) u38 38),(R (R Z6348 u55 55) u80 80),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩⟩,⟨⟨(R u7 Z340 7),(R u114 Z2695 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z856 65),Z3519,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1553,Z5988,Z1553,Z1553⟩,⟨(R u7 Z1992 7),(R Z6448 u55 55),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u121 (R u107 Z2125 107) 121),Z6576,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z3102,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R u86 Z1108 86),Z3756,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u65 Z1704 65),(R Z6180 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u65 Z70 65),(R Z2423 u43 43),Z6656,(R u65 Z70 65)⟩,⟨Z652,Z3322,Z652,Z652⟩,⟨(R u71 Z1165 71),(R (R Z4914 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1825,Z6288,Z1825,Z1825⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R u114 Z2611 114) u118 118) u122 122),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z754 u75 75) u80 80),Z3427,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R Z5517 u53 53) u117 117),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,⟨(R u102 Z1954 102),Z6376,(R u102 Z1954 102),(R u102 Z1954 102)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z2873 u117 117) u120 120) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u114 (R u86 Z909 86) 114),Z3545,(R u114 (R u86 Z909 86) 114),(R u114 (R u86 Z909 86) 114)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6012,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u71 Z2012 71),Z6468,(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6592,(R u65 Z33 65)⟩,⟨Z606,(R u126 Z3195 126),Z606,Z606⟩,⟨(R (R u86 Z1127 86) u118 118),Z3859,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u114 (R u102 Z1755 102) 114),(R Z6200 u75 75),(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R (R (R Z2503 u80 80) u108 108) u110 110),Z6680,(R (R Z164 u3 3) u20 20)⟩,⟨(R (R Z702 u80 80) u110 110),Z3353,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u71 Z1172 71),(R (R Z5107 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1836,(R Z6304 u80 80),Z1836,Z1836⟩⟩,⟨⟨(R u71 Z330 71),Z2646,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z811,Z3445,Z811,Z811⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5625,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6404,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z2954 121),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z3575,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1606,(R Z6036 u75 75),Z1606,Z1606⟩,⟨(R u71 Z2019 71),Z6484,(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 (R Z2241 u75 75) 107),(R Z6616 u108 108),(R u1 Z38 1)⟩,⟨(R Z620 u5 5),(R u126 Z3302 126),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u7 Z1135 7),Z3866,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1788 u3 3),(R (R Z6232 u55 55) u75 75),(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩,⟨⟨(R (R Z268 u5 5) u22 22),(R u121 (R u114 Z2541 114) 121),(R (R Z6847 u28 28) u55 55),(R (R Z268 u5 5) u22 22)⟩,⟨(R u7 Z710 7),Z3380,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1182,(R (R (R (R Z5123 u20 20) u53 53) u84 84) u117 117),Z1182,Z1182⟩,⟨Z1851,(R Z6324 u80 80),Z1851,Z1851⟩⟩,⟨⟨Z334,Z2665,Z334,Z334⟩,⟨(R u65 Z840 65),Z3501,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u126 Z1536 126),(R Z5972 u80 80),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u7 Z1981 7),Z6424,(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩,⟨⟨(R u1 Z389 1),(R u121 Z2958 121),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1044 u5 5) u22 22),Z3620,(R (R Z1044 u5 5) u22 22),(R (R Z1044 u5 5) u22 22)⟩,⟨Z1654,Z6068,Z1654,Z1654⟩,⟨Z2030,Z6508,Z2030,Z2030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u107 Z2112 107) 121),(R Z6544 u28 28),(R u1 Z15 1)⟩,⟨(R u26 Z459 26),(R u121 (R u107 Z3058 107) 121),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1075 u69 69) u117 117),Z3651,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u65 Z1689 65),(R Z6168 u55 55),(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u65 Z62 65),Z2401,Z6644,(R u65 Z62 65)⟩,⟨(R Z649 u69 69),Z3318,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u71 Z1158 71),Z3882,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1818,Z6268,Z1818,Z1818⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R u114 Z2602 114),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u71 Z745 71),Z3388,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R Z5188 u20 20) u53 53) u84 84) u117 117),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u102 Z1902 102),Z6356,(R u102 Z1902 102),(R u102 Z1902 102)⟩⟩,⟨⟨(R u7 Z341 7),(R u114 Z2706 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z864,Z3521,Z864,Z864⟩,⟨(R u63 Z1557 63),Z5996,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u7 Z1995 7),Z6452,(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z2183 u108 108) u110 110) u122 122),Z6580,(R u65 Z23 65)⟩,⟨(R u76 Z586 76),(R (R Z3120 u108 108) u122 122),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u86 Z1114 86),Z3823,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1706,(R Z6184 u75 75),Z1706,Z1706⟩⟩,⟨⟨Z141,(R Z2451 u127 127),(R Z6660 u108 108),Z141⟩,⟨Z653,Z3326,Z653,Z653⟩,⟨(R u71 Z1167 71),(R (R (R (R Z4917 u20 20) u53 53) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1827,(R Z6292 u55 55),Z1827,Z1827⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u114 Z2612 114) u118 118) u122 122),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z779 u12 12),Z3428,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u76 Z1439 76),Z5519,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u102 Z1957 102),Z6380,(R u102 Z1957 102),(R u102 Z1957 102)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z2875 u117 117) u120 120) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z940 u3 3) u20 20),Z3563,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6020,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u71 Z2013 71),Z6472,(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6596,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z609,(R u126 Z3199 126),Z609,Z609⟩,⟨(R (R u86 Z1128 86) u118 118),Z3860,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u114 (R u102 Z1757 102) 114),(R Z6208 u75 75),(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z2504 u80 80) u110 110),(R Z6688 u55 55),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R (R Z704 u80 80) u110 110),Z3372,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u71 Z1174 71),(R (R Z5108 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1837,(R Z6308 u80 80),Z1837,Z1837⟩⟩,⟨⟨(R u71 Z331 71),Z2658,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z814 1),Z3469,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1490,(R (R Z5819 u53 53) u117 117),Z1490,Z1490⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6408,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z2955 121),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z3596,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1614,Z6052,Z1614,Z1614⟩,⟨(R u71 Z2021 71),Z6488,(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2254,Z6620,(R u1 Z39 1)⟩,⟨(R Z621 u5 5),(R u126 Z3303 126),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u7 Z1137 7),Z3868,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6236 u80 80),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R u121 (R u114 Z2542 114) 121),(R (R Z7000 u28 28) u55 55),(R (R Z269 u5 5) u38 38)⟩,⟨(R u7 Z713 7),Z3382,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R (R Z5134 u20 20) u53 53) u84 84) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z1860,(R Z6328 u80 80),Z1860,Z1860⟩⟩,⟨⟨(R u7 Z335 7),Z2666,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z843 65),Z3503,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5976,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u7 Z1984 7),Z6428,(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R u1 Z398 1),(R u121 Z2959 121),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u53 53),Z3642,(R (R (R Z1047 u5 5) u22 22) u53 53),(R (R (R Z1047 u5 5) u22 22) u53 53)⟩,⟨(R Z1656 u80 80),Z6076,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u102 Z2058 102),Z6512,(R u102 Z2058 102),(R u102 Z2058 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11852 ok11852)
