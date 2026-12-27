import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s25477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 196619) (lf 90117) (lf 90117)) (node (lf 125355869642884) (lf 123156845821996) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 1130493677161185312) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960495) (lf 8560145024297365651492) (lf 7449960495) (lf 7449960495))) (node (node (lf 112710479126669) (lf 102261695397899) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 126450951569460) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 84672461881366) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056413)) (node (node (lf 10000416900) (lf 918820090991050776) (lf 10000416900) (lf 10000416900)) (node (lf 12685107373) (lf 109958277005384) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195679) (lf 12752191550) (lf 123710025195679) (lf 123710025195679)) (lf 3375405)) (node (node (lf 6375612447) (lf 1026906483658752028) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 136354743648356) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 972878683977744396) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 1204359) (lf 1035913685531148316) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 12482723892) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 1130500274902138922) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 7674728333653995716650) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 109956800512011) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 96767358402586) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249018049)) (node (node (lf 50031738724379) (lf 426008) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 1008918473160163404) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212113) (lf 108864805060676) (lf 123710025212113) (lf 123710025212113)) (lf 3440955)) (node (node (lf 8191210140627843104918) (lf 1035913683047972892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007486189767) (lf 137999716098084) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 8781370836397368541204) (lf 131407143297191) (lf 131407143297191)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 1116987273641295883) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1117002666804314164) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1130517868430622782) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 972885284000301124) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 125351037141003) (lf 5436088337) (lf 5436088337)) (node (lf 483379) (lf 8412634137495366893632) (lf 483379) (lf 483379)) (node (lf 136354476007624) (lf 96768029491236) (lf 136354476007624) (lf 136354476007624)) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 1008916274136809496) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171361) (lf 9150611993433217990732) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 6272559594774731063308) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 8265006124671624773776) (lf 981879282806980652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57730333745221) (lf 13288513606) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 972878684648833046) (lf 7047258185) (lf 7047258185)) (lf 3506553))) (node (node (node (lf 614411) (lf 125351036878859) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 15033172020) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 127552744914956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456473) (lf 7969930296323065118788) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 1117012562409111563) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 9150566950839874437184) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 118758396592166) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 121506572230797) (lf 16643981336) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 123152416637012) (lf 13356277955) (lf 13356277955)) (node (lf 107598678058756990325784612) (lf 828750301761896460) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539285)) (node (node (lf 15235113123) (lf 9150449846254446313516) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874766045380) (lf 1130491477466808342) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61030076604459) (lf 8191327230915257237530) (lf 61030076604459) (lf 61030076604459)) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 136347495104523) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104516) (lf 1130514567882424352) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407076245678) (lf 1071957877524906022) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552835717) (lf 918839882200645643) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 8043645209526441345082) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 93468555034646) (lf 1728595) (lf 1728595)) (lf 2105565)) (node (node (lf 10256524826167014998022) (lf 1026906483658555416) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12684992669) (lf 125357748158536) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 13960151120) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522861)) (node (node (lf 4228112407) (lf 837755298235498524) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 1008926170412744794) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 7674755338759085572108) (lf 61029808136231) (lf 61029808136231)) (lf 3359079))) (node (node (node (lf 1335435) (lf 94567328546860) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 105558753935412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 1130525563669954602) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 1071957878195994672) (lf 2056437) (lf 2056437))) (node (node (lf 1302663) (lf 13691347020) (lf 1302663) (lf 1302663)) (node (lf 532529) (lf 136351925076026) (lf 532529) (lf 532529)) (node (lf 1777753) (lf 118757591285786) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 7113965592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 119860458373196) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 130855037943876) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 53330676293661) (lf 123155772080156) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035937878814244998) (lf 16845553686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8781695141208057757862) (lf 7453223277486374420500) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506545))) (node (node (node (lf 13221666949) (lf 112155286732811) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 1008918473160097844) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 1130534361910591562) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 1044943977549987910) (lf 958549) (lf 958549))) (node (node (lf 14026940557) (lf 14630838362) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703204) (lf 1008911876090396736) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 111061680865316) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 18143888236565) (lf 1008918473160097816) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 14630469716) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181459523) (lf 7453151215494289850380) (lf 7181459523) (lf 7181459523)) (lf 3342667)) (node (node (lf 2885984291) (lf 7084387488397454164012) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 16846094424) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 828750302701420570) (lf 8121032777) (lf 8121032777)) (lf 3375485))) (node (node (node (lf 1663115) (lf 9329000500) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 16643981364) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 90169885884436) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185273) (lf 8781623065464292442182) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 1117015860944044039) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814563866) (lf 1035933474525855808) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224362949183415074970) (lf 12349423658) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375389)) (node (node (lf 121506840682637) (lf 123152416636952) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 136347495776340) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425541) (lf 8191102043237306908684) (lf 128108474425541) (lf 128108474425541)) (lf 3473755)) (node (node (lf 3557138469) (lf 900814490588217388) (lf 3557138469) (lf 3557138469)) (node (lf 99739700883462732043010058) (lf 1130500273559961622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 999900283084193824) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85763786211339)))) (node (node (node (node (lf 548899) (lf 864776894657298443) (lf 548899) (lf 548899)) (node (lf 3288653861) (lf 8412724198492798189612) (lf 3288653861) (lf 3288653861)) (node (lf 114912724082885) (lf 138001058660388) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449747505) (lf 8781587019075087368230) (lf 7449747505) (lf 7449747505))) (node (node (lf 7527046280383705464964) (lf 981890277923356683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 9150449853951027707962) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 107762206408726) (lf 6107586627) (lf 6107586627)) (lf 1810621)) (node (node (lf 10604437638) (lf 94561490010136) (lf 10604437638) (lf 10604437638)) (node (lf 532543) (lf 8265123239698251857992) (lf 532543) (lf 532543)) (node (lf 53332690018385) (lf 15973417070) (lf 53332690018385) (lf 53332690018385)) (lf 3473717)) (node (node (lf 12819112095) (lf 864776895999770652) (lf 12819112095) (lf 12819112095)) (node (lf 1026930679425286276) (lf 1117012562409242714) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608643239) (lf 6051207677487115059220) (lf 128108608643239) (lf 128108608643239)) (lf 3359083))) (node (node (node (lf 1597603) (lf 94563637493771) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 105560230330420) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 1130511270421233712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 882809992917844030) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 1117004867103031372) (lf 1695903) (lf 1695903)) (node (lf 105564995961004) (lf 1035930175990972474) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865737) (lf 12349341728) (lf 66526426865737) (lf 66526426865737)) (lf 3260675)) (node (node (lf 102814874558611) (lf 102261695397912) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421857) (lf 13691076684) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709622460577) (lf 127556637229126) (lf 123709622460577) (lf 123709622460577)) (lf 3473729)) (node (node (lf 106113677910173) (lf 136349911810076) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 11141029926) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 7674611227969055965204) (lf 1908841) (lf 1908841)) (lf 3473779))) (node (node (node (lf 581639) (lf 9328820276) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 688180) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966989007) (lf 87970325725196) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 999913478834339920) (lf 16712130791) (lf 16712130791))) (node (node (lf 936845490254913676) (lf 15436177510) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4228177943) (lf 119859653066816) (lf 4228177943) (lf 4228177943)) (node (lf 1558297154224275530) (lf 93469628776486) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260687)) (node (node (lf 10477894764999764770828) (lf 126450682986520) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602264933595545760) (lf 868436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 6051225687487578062860) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 11208532131) (lf 8043618180232095678508) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013061) (lf 1130493675819008012) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608659657) (lf 7674638252865355120666) (lf 128108608659657) (lf 128108608659657)) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 918836583665713163) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 119853881704500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 12349243412) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445854497302812229816) (lf 8781623070961850581072) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004497941) (lf 126450951569419) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 8043699260418551283784) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853149) (lf 127554758180906) (lf 14832853149) (lf 14832853149)) (lf 3522845)) (node (node (lf 8117414157133615939732) (lf 774704903452196892) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 14630600794) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132933) (lf 7674611223571009454092) (lf 130307766132933) (lf 130307766132933)) (lf 3375457)) (node (node (lf 55528894341157) (lf 8486421102795223040044) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1130493676758532122) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307430383788) (lf 828755800930730020) (lf 130307430383788) (lf 130307430383788)) (lf 9328558104)))) (node (node (node (node (lf 1204357) (lf 10469212171) (lf 1204357) (lf 1204357)) (node (lf 1333122667527847972) (lf 9150611975841031946284) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 130305886871749) (lf 138001058676774) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317522141232) (lf 7453277332776530870314) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1187979) (lf 1035933476740448320) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 8486421110491804434490) (lf 16040452267) (lf 16040452267)) (node (lf 119860928987282) (lf 118757322850326) (lf 119860928987282) (lf 119860928987282)) (lf 25636487230)) (node (node (lf 48930482233367) (lf 1008900880973791256) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144299262110) (lf 9150593976835685220424) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315872) (lf 114361960628286) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408183)) (node (node (lf 14966579355) (lf 918820091528314908) (lf 14966579355) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 1035953265735155812) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805324288199) (lf 8781343814799604269076) (lf 135805324288199) (lf 135805324288199)) (lf 3506539))) (node (node (node (lf 2483134469) (lf 981879286095626284) (lf 2483134469) (lf 2483134469)) (node (lf 837765199746654346) (lf 13422362676) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465227) (lf 1130525564072607792) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 1044939579503476798) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 119852807913483) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 918839882737614912) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287234073) (lf 118757993938976) (lf 53332287234073) (lf 53332287234073)) (lf 3416479)) (node (node (lf 120409073901723) (lf 1026926274868150296) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 9150566957436944203852) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005191840) (lf 127557308317776) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178821)) (node (node (lf 123708011454621) (lf 1116978477548781596) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874311) (lf 2007224) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274569) (lf 7453367392674450538516) (lf 7047274569) (lf 7047274569)) (lf 3408249))) (node (node (node (lf 1138699) (lf 119852807651339) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 126450682986548) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 96766418878476) (lf 16040714443) (lf 16040714443)) (node (lf 206716307144808) (lf 1071978769453793374) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10134659219) (lf 16644137080) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 8265123235300205346880) (lf 16644571321) (lf 16644571321)) (node (lf 12765570287405265141786) (lf 107763280150566) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227927)) (node (node (lf 88521223397525) (lf 15033171992) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 119853881704532) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 11476983971) (lf 105564659515436) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211819716) (lf 1130488178797658132) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 128108541542600) (lf 8560172040397571784730) (lf 128108541542600) (lf 128108541542600)) (lf 3383707))) (node (node (node (lf 81000834017453136398098442) (lf 12483387450) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 123152416636980) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 114359142055956) (lf 114912724066449) (lf 114912724066449)) (lf 2056379)) (node (node (lf 46732801122309) (lf 136348770959466) (lf 46732801122309) (lf 46732801122309)) (node (lf 9224227824150619963546) (lf 9150503904843137646664) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 111062486171696) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 1302559) (lf 864776894657495068) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 15033253984) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 855785093665898508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3514795)) (node (node (lf 125355869642914) (lf 1008900880974118956) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 138001058578458) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 909415) (lf 855785095276511268) (lf 909415) (lf 909415)) (lf 112155286503435))))) (node (node (node (node (node (lf 155653) (lf 119852807421963) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1130496975696117792) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040902862) (lf 891813892429758502) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552868493) (lf 102263910383674) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 136347495776308) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 87970996813846) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056381)) (node (node (lf 85771907383428) (lf 85767544340504) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 1117002666804412488) (lf 12685107357) (lf 12685107357)) (node (lf 123160269373646) (lf 13154844740) (lf 123160269373646) (lf 123160269373646)) (lf 3391789)) (node (node (lf 2080595991) (lf 1035913683047710748) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 15435907174) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 1071957875780075532) (lf 61029942616135) (lf 61029942616135)) (lf 3457381))) (node (node (node (lf 1335431) (lf 85769020735499) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 102261695397940) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301325) (lf 1130507971483648042) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 855785096081817648) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 13422911560) (lf 1302667) (lf 1302667)) (node (lf 4362477613) (lf 125356808634426) (lf 4362477613) (lf 4362477613)) (node (lf 102762974708232082422267924) (lf 12349292570) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17248821441)) (node (node (lf 50031738740763) (lf 119852807651352) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844126878) (lf 1035940071327039564) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025179345) (lf 114362363281476) (lf 123710025179345) (lf 123710025179345)) (lf 3473723)) (node (node (lf 1318945) (lf 85769021194268) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 138001460928574) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 6125057704176870785044) (lf 135805189808295) (lf 135805189808295)) (lf 3441009))) (node (node (node (lf 11074117765) (lf 102263909990452) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 112155823800372) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1130525565012131902) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 999906881764573252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 126450682986507) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 8486421113790339317824) (lf 12550824099) (lf 12550824099)) (node (lf 15034163400) (lf 12349374500) (lf 15034163400) (lf 15034163400)) (lf 3178765)) (node (node (lf 8043618171440365453450) (lf 1026930672914726936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557105825) (lf 1035940071595622476) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040483) (lf 828743704692031500) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 1008911880453079184) (lf 1008900880973856812) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57730333810761) (lf 16845946950) (lf 57730333810761) (lf 57730333810761)) (node (lf 860261) (lf 999900282413105174) (lf 860261) (lf 860261)) (lf 3539321))) (node (node (node (lf 1155211) (lf 125353654517812) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 15301640244) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 82473304375316) (lf 1712209) (lf 1712209)) (node (lf 136905775456441) (lf 8560226106682844512324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 8486511185782886891584) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 127554489745446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244315)) (node (node (lf 88521223348365) (lf 1008926169741606936) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 1117015860944044116) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 7453205258689818394636) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359067)) (node (node (lf 8338730055520019054755) (lf 7527172396562072010796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1130493676490096662) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 882806692772347936) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 774704907143184412) (lf 548875) (lf 548875)) (node (lf 126455045701766) (lf 8265123224305089069100) (lf 126455045701766) (lf 126455045701766)) (node (lf 1495239061920104460) (lf 1130525562998865952) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407076245678) (lf 8560172046994641551398) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552966797) (lf 105558753935371) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 8265006138411358617658) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 96767089967126) (lf 6107603027) (lf 6107603027)) (lf 2105533)) (node (node (lf 86871553228934) (lf 1035913683047514136) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 126457259802696) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 14497022040) (lf 123160269275294) (lf 123160269275294)) (lf 3375413)) (node (node (lf 6375596055) (lf 102265050841116) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 9150593986731289870426) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208364209916567371814) (lf 8191264172823892541452) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3408231))) (node (node (node (lf 1597579) (lf 837764092583575563) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 12885426228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132676) (lf 1130534359763107882) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007267) (lf 8781587024572645507120) (lf 2007267) (lf 2007267))) (node (node (lf 1433735) (lf 981896874993221643) (lf 1433735) (lf 1433735)) (node (lf 401425) (lf 8265123232001670463546) (lf 401425) (lf 401425)) (node (lf 53332287332425) (lf 90170691190816) (lf 53332287332425) (lf 53332287332425)) (lf 3219847)) (node (node (lf 85232590957989897410068490) (lf 136347495333912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 123158993305676) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490593) (lf 111063962566726) (lf 141302345490593) (lf 141302345490593)) (lf 3375425)) (node (node (lf 53330676293657) (lf 125354795368476) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177416278150) (lf 16845586458) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076843046387410583718) (lf 7674584206371291693076) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 112159514787892) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 1026932871938015284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1130534363252768862) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 1071965575314260038) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 14630469643) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461703188) (lf 1035933474257272896) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909905995) (lf 118758262374436) (lf 52232909905995) (lf 52232909905995)) (lf 3162383)) (node (node (lf 18143888236557) (lf 688152) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 15033172052) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181459491) (lf 7674512144379207122956) (lf 7181459491) (lf 7181459491)) (lf 3375437)) (node (node (lf 2886000675) (lf 7527109346167288709164) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013063) (lf 16846143582) (lf 119311039013063) (lf 119311039013063)) (node (lf 991337) (lf 6272631660065350516762) (lf 991337) (lf 991337)) (lf 3391869))) (node (node (node (lf 1155085) (lf 136347495333899) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1008926169741606964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448785) (lf 91269397528596) (lf 5436448785) (lf 5436448785)) (node (lf 136904835801273) (lf 8781623067663315697738) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 1117015860944044043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414162721943142426) (lf 1116998268758081600) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956382669815962) (lf 104465013653546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440925)) (node (node (lf 121506572181645) (lf 1117015860944044056) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 123159932829786) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 828755799320117260) (lf 128108474425509) (lf 128108474425509)) (lf 3490139)) (node (node (lf 6778363941) (lf 918828887621337132) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 1130514567211335702) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 8191327234213792120864) (lf 15906676941) (lf 15906676941)) (lf 85771235328024)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820090991050763) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 8486511174787770613804) (lf 7046750245) (lf 7046750245)) (node (lf 130306155323595) (lf 1130514568150859812) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047094321) (lf 8560289140584953397286) (lf 7047094321) (lf 7047094321))) (node (node (lf 7527046286980976582794) (lf 1008911878707740736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 7527172404258653405242) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 108861718052886) (lf 6107586579) (lf 6107586579)) (lf 9445858999802391134396)) (node (node (lf 86871553228934) (lf 918828887084204056) (lf 86871553228934) (lf 86871553228934)) (node (lf 516155) (lf 981894677043822664) (lf 516155) (lf 516155)) (node (lf 53332689952801) (lf 107764890763326) (lf 53332689952801) (lf 53332689952801)) (lf 3506485)) (node (node (lf 14966595743) (lf 105563585773596) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878649892996) (lf 8486529217773582450784) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805726957799) (lf 5903651739295679725588) (lf 135805726957799) (lf 135805726957799)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 94567328809004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649251) (lf 1116998268757737524) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 1130512369932877872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 936853188446388286) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 1106004) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 7527172407557188288576) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972287513) (lf 107762877497376) (lf 48933972287513) (lf 48933972287513)) (lf 3285391)) (node (node (lf 120407060603027) (lf 105558753935384) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 136353133035596) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345375905) (lf 130855172161606) (lf 141302345375905) (lf 141302345375905)) (lf 3506497)) (node (node (lf 123705863954589) (lf 1008892085552283676) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964805) (lf 16845684774) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274597) (lf 855785094202769428) (lf 7047274597) (lf 7047274597)) (lf 3506547))) (node (node (node (lf 1237127) (lf 1105972) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 119852807913524) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 90169349013516) (lf 16040730831) (lf 16040730831)) (node (lf 16645021926) (lf 1071971072872398928) (lf 16645021926) (lf 16645021926))) (node (node (lf 1543675923) (lf 1106026) (lf 1543675923) (lf 1543675923)) (node (lf 170428463464486) (lf 126456722931776) (lf 170428463464486) (lf 170428463464486)) (node (lf 1558297154224275482) (lf 96768163708966) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293455)) (node (node (lf 1279039888305635340) (lf 7114227736) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933595480224) (lf 16643981396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 11476967587) (lf 837764095804915756) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906181) (lf 1130496974353940492) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 936849887898239002) (lf 136904835915977) (lf 136904835915977)) (lf 3506557))) (node (node (node (lf 80999653353768227677749252) (lf 102260219002891) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1117012562409111604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 104463537258516) (lf 123709085573325) (lf 123709085573325)) (node (lf 9187586568371679461560) (lf 8781650092559614853200) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46731190542357) (lf 126453166194790) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 8265060189303468556360) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 130853293113386) (lf 15101305037) (lf 15101305037)) (lf 3178785)) (node (node (lf 8117414157133615939724) (lf 8043555121041219354652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8338874188302428700867) (lf 136354072559706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 8191120057635816423436) (lf 130307766132901) (lf 130307766132901)) (lf 3408225)) (node (node (lf 125905692565667) (lf 9150503889449974857772) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 1130494776270176282) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 7010528450110397169700) (lf 1957999) (lf 1957999)) (lf 102258473893899)))) (node (node (node (node (lf 1335429) (lf 981870486713761803) (lf 1335429) (lf 1335429)) (node (lf 162734700544036) (lf 1035922479409578028) (lf 162734700544036) (lf 162734700544036)) (node (lf 112713566560397) (lf 1130507971215212582) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317119488048) (lf 7674638261661448142890) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1187975) (lf 105560230330379) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 12482936890) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 127553416003606) (lf 46734814781461) (lf 46734814781461)) (lf 25636356158)) (node (node (lf 48930482233365) (lf 1026915279751708696) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565935583406) (lf 9150611991234194735176) (lf 105565935583406) (lf 105565935583406)) (node (lf 1585320401457250336) (lf 118760007204926) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424567)) (node (node (lf 12819095703) (lf 9150503880653881835548) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 6272613642368306118676) (lf 135805324288167) (lf 135805324288167)) (lf 3539307))) (node (node (node (lf 4630618117) (lf 1008900883859898412) (lf 4630618117) (lf 4630618117)) (node (lf 837764100167843978) (lf 981894675969933364) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 1071953476190060592) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1071961177267748926) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 119856096297044) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 127554087092256) (lf 66526963769369) (lf 66526963769369)) (lf 3449251)) (node (node (lf 120409073868947) (lf 918844280247222296) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744817) (lf 8412724216084984234060) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397716005126304) (lf 130855843250256) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342661)) (node (node (lf 123708011454609) (lf 900814488306352172) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745223) (lf 2056376) (lf 57730333745223) (lf 57730333745223)) (node (lf 860263) (lf 7674728321559367811092) (lf 860263) (lf 860263)) (lf 3424633))) (node (node (node (lf 106507) (lf 119856096297012) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 7114227764) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 12349177868) (lf 14966972615) (lf 14966972615)) (node (lf 206716307144792) (lf 1071984267011932264) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10403094675) (lf 1008926169741606923) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 8412697187890150195264) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350171) (lf 108862791794726) (lf 122610379350171) (lf 122610379350171)) (lf 3408153)) (node (node (lf 88521223397517) (lf 15301640216) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 1117012562409111636) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 8191048000041778364428) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 12013854883) (lf 8043645201829859950636) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747652) (lf 1130494775867523092) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 7674755346455666966554) (lf 136355080093896) (lf 136355080093896)) (lf 3408255))) (node (node (node (lf 95117487743109) (lf 981886979388424203) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 1117015860944044084) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 118757188632596) (lf 123709085556881) (lf 123709085556881)) (lf 3113076)) (node (node (lf 83418980840614172431630340) (lf 774704900767711256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 13422461000) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338139) (lf 118759067680816) (lf 6510338139) (lf 6510338139)) (lf 3522857)) (node (node (lf 2214846491) (lf 918820090991247388) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 136354475212896) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003056068993060733092) (lf 882806691430170636) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539297)) (node (node (lf 1026915284114751620) (lf 94565114216492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 1130512368456482842) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909359) (lf 882806693040783396) (lf 909359) (lf 909359)) (lf 5637341195))))) (node (node (node (node (node (lf 286725) (lf 119856096296984) (lf 286725) (lf 286725)) (node (lf 843815) (lf 126455380754476) (lf 843815) (lf 843815)) (node (lf 42336231399437) (lf 1130500274231050272) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902830) (lf 999900283486847014) (lf 16040902830) (lf 16040902830))) (node (node (lf 95118293049477) (lf 1116994970222805003) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 7379562422871689527354) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 90170020102166) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2105589)) (node (node (lf 10470203524) (lf 10469212184) (lf 10470203524) (lf 10470203524)) (node (lf 12953559213) (lf 119860189937736) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 13289062470) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440941)) (node (node (lf 4228112411) (lf 85769020932124) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 136354877866086) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 7453340366678639755276) (lf 61029942616103) (lf 61029942616103)) (lf 3506533))) (node (node (node (lf 1597575) (lf 1116978477548142603) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 900825483422728244) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323533) (lf 1130514568553513002) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 882806693846089776) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 1026930672914726923) (lf 1433739) (lf 1433739)) (node (lf 401453) (lf 126456320278586) (lf 401453) (lf 401453)) (node (lf 12544308434414017740820) (lf 104463939911706) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141303889002688)) (node (node (lf 50031738707987) (lf 125351036878872) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 112157300260940) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 118760409858116) (lf 123710025179297) (lf 123710025179297)) (lf 3506491)) (node (node (lf 35736342732825) (lf 1116978477548601372) (lf 35736342732825) (lf 35736342732825)) (node (lf 927851487757353094) (lf 16845471756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266394310) (lf 828752501322055700) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 105557411659787) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 13690830900) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1130534361105285182) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 1071964475802632260) (lf 991349) (lf 991349))) (node (node (lf 10805715085) (lf 7114227723) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 12885590080) (lf 12550824083) (lf 12550824083)) (node (lf 16644776136) (lf 104464611000356) (lf 16644776136) (lf 16644776136)) (lf 3195149)) (node (node (lf 8043618172539877081226) (lf 112155823800344) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 9150621000632472748108) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 7231790286609372577804) (lf 7181475939) (lf 7181475939)) (lf 3260747)) (node (node (lf 1335331) (lf 94565113954348) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 16845979722) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032805) (lf 8191327228716233981974) (lf 8121032805) (lf 8121032805)) (lf 3187075))) (node (node (node (lf 1269899) (lf 9060565044) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 15435874356) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 84672327663636) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775325369) (lf 8560289157077627813956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161207443) (lf 123154362876000) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1008911876761583680) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 130853024677926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277083)) (node (node (lf 121506840682645) (lf 119853881704472) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 1117018059967332436) (lf 14161584323) (lf 14161584323)) (node (lf 13134604255219358924836) (lf 8781370831999322030092) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3391835)) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1130494776001740822) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 891813892027105312) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 136348770959367)))) (node (node (node (node (lf 286739) (lf 85765396856843) (lf 286739) (lf 286739)) (node (lf 126455515504774) (lf 981879283881033772) (lf 126455515504774) (lf 126455515504774)) (node (lf 1495237412451287052) (lf 1130496975964553252) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449944145) (lf 7969930279830390702118) (lf 7449944145) (lf 7449944145))) (node (node (lf 6346382602072256233604) (lf 12885426187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8486367067296275890234) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 12349259798) (lf 5704933443) (lf 5704933443)) (lf 1941725)) (node (node (lf 86871553228934) (lf 85769020735512) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592315) (lf 13422641224) (lf 4362592315) (lf 4362592315)) (node (lf 122610177917086) (lf 14899675230) (lf 122610177917086) (lf 122610177917086)) (lf 3391797)) (node (node (lf 10805829787) (lf 837755299711893532) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878649893058) (lf 1026940568922259546) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407277777123) (lf 8781559983183671934988) (lf 131407277777123) (lf 131407277777123)) (lf 3424615))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 981890277923356724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8117504253868195217548) (lf 138001058758704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 8781623053369664536624) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 112157300195339) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 981886980462428218) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 91270202834976) (lf 66526963769429) (lf 66526963769429)) (lf 3227907)) (node (node (lf 87421711769747) (lf 102260219002904) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 125358016593996) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 114362497499206) (lf 123709890961569) (lf 123709890961569)) (lf 3408193)) (node (node (lf 87045020344130017658339344) (lf 126454307012636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 16845635616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 7969741118750436147220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391859))) (node (node (node (lf 188423) (lf 9060384820) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 112157300195380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448523) (lf 81373255860236) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 936859785516154954) (lf 2040053) (lf 2040053))) (node (node (lf 14027071633) (lf 15033171979) (lf 14027071633) (lf 14027071633)) (node (lf 11363716796102272647188) (lf 105560230494272) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 127554355527716) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 15944730714125) (lf 123151745450008) (lf 15944730714125) (lf 15944730714125)) (node (lf 7121298999747529801888) (lf 15301640276) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 8191020978444014092300) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 3422904355) (lf 837764094328520748) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035271) (lf 16846225512) (lf 128107132035271) (lf 128107132035271)) (node (lf 860233) (lf 6493992588950267789338) (lf 860233) (lf 860233)) (lf 3416479))) (node (node (node (lf 42334217707533) (lf 136348770959412) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 1026940568519524404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 93468420816916) (lf 6510223433) (lf 6510223433)) (node (lf 9445854497302812360920) (lf 8560289160376162697290) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1220629) (lf 1117018059967332363) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 918844280784126024) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 108863060230186) (lf 15101305051) (lf 15101305051)) (lf 3473693)) (node (node (lf 6936696433977169445004) (lf 126450951569432) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235342531) (lf 125358956118106) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681093) (lf 7010528436916257636364) (lf 130307497681093) (lf 130307497681093)) (lf 3539291)) (node (node (lf 6778429477) (lf 112161729380396) (lf 6778429477) (lf 6778429477)) (node (lf 99740291233317385855918090) (lf 1130525562327777302) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 6272640672762163413028) (lf 15906676909) (lf 15906676909)) (lf 94560952975371)))) (node (node (node (node (lf 1106053) (lf 85767544340491) (lf 1106053) (lf 1106053)) (node (lf 7046832167) (lf 1008900881645305900) (lf 7046832167) (lf 7046832167)) (node (lf 114912724082829) (lf 1130525563267301412) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522337872) (lf 8781695105466144456742) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 7527046286980775231620) (lf 1008911876090232843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 109963645616186) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 111060741341206) (lf 14698569923) (lf 14698569923)) (lf 7449862207)) (node (node (lf 18143619768341) (lf 94563637493784) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405487) (lf 9150566955237920948296) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287299617) (lf 108864402407486) (lf 53332287299617) (lf 53332287299617)) (lf 3522869)) (node (node (lf 10671579287) (lf 9150449837458353291292) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1035951066711900256) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 6272586620770541846548) (lf 131407277777095) (lf 131407277777095)) (lf 3441003))) (node (node (node (lf 1089541) (lf 11543085067) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 918844280247222324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1130514568956166192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 972881985465417790) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 688139) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 109964048269376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865689) (lf 108862389141536) (lf 66526426865689) (lf 66526426865689)) (lf 3293443)) (node (node (lf 120409073885339) (lf 12885426200) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389089) (lf 8265123241897275113548) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746397716005191888) (lf 127556905664586) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522881)) (node (node (lf 106113677893777) (lf 9150593952646429409308) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259987013) (lf 16845717546) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274597) (lf 999900282278887444) (lf 7047274597) (lf 7047274597)) (lf 3252619))) (node (node (node (lf 1368199) (lf 425995) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 123151745450036) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 91268860657676) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 999917876880851032) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 868363) (lf 1812111379) (lf 1812111379)) (node (lf 170427658059798) (lf 12885770304) (lf 170427658059798) (lf 170427658059798)) (node (lf 1558297154224209946) (lf 12349390886) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326223)) (node (node (lf 1279038238836817932) (lf 136347495596056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602264933327044768) (lf 1008926169741606996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 828747003226963980) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 12013838499) (lf 9150422824656682041388) (lf 12013838499) (lf 12013838499)) (node (lf 128107668971721) (lf 1130500272888872972) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 972878684917268506) (lf 136904835899593) (lf 136904835899593)) (lf 3539325))) (node (node (node (lf 81000833945388945089052676) (lf 102263910203450) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 1026943867054456884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 107762072190996) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854496202495295672) (lf 8781650096957661364312) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 46732801155093) (lf 1117019160754192486) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029098) (lf 8486421118188385828936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 12349472816) (lf 15101304989) (lf 15101304989)) (lf 3326241)) (node (node (lf 8117414155484147122316) (lf 774704904928591900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 125359358771296) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 8781415867995595816972) (lf 128108474179749) (lf 128108474179749)) (lf 3440993)) (node (node (lf 125905692565637) (lf 11543412780) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1130496975293464602) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960551) (lf 828759099465662500) (lf 7449960551) (lf 7449960551)) (lf 102263909990424)))) (node (node (node (node (lf 1597573) (lf 1008892084880637963) (lf 1597573) (lf 1597573)) (node (lf 162734700625956) (lf 1116987273641803820) (lf 162734700625956) (lf 162734700625956)) (node (lf 130305886871693) (lf 1130512369261789222) (lf 130305886871693) (lf 130305886871693)) (node (lf 958563) (lf 855785095679164458) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 1116998268757737483) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 102261695610938) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 130851950936086) (lf 48933972254741) (lf 48933972254741)) (lf 210014103650366)) (node (node (lf 1261056276323049492) (lf 94565113888792) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105565935583390) (lf 1035937872572366920) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585320401054597152) (lf 127556100358206) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359035)) (node (node (lf 14966579351) (lf 10469670940) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 1117019159479009382) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108608413863) (lf 828750302298767380) (lf 128108608413863) (lf 128108608413863)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 1026915282369413164) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 1008916274136809524) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 138001461477438) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 909834889216999492) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 123151745449991) (lf 5435957261) (lf 5435957261)) (node (lf 434227) (lf 8043699256020504772672) (lf 434227) (lf 434227)) (node (lf 66526426767385) (lf 91270471270436) (lf 66526426767385) (lf 66526426767385)) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 109956800512024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744801) (lf 1008918473831350348) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397715736690848) (lf 127557845188696) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3211591)) (node (node (lf 864779649745649808) (lf 94563637559340) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933703852101) (lf 16845881406) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274569) (lf 8560262109091584475156) (lf 7047274569) (lf 7047274569)) (lf 3449251))) (node (node (node (lf 221195) (lf 123154362794036) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 136347495596084) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 104463000387596) (lf 16040714439) (lf 16040714439)) (node (lf 141303956300009) (lf 8191327250706466537534) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013707411) (lf 1026940568519524363) (lf 12013707411) (lf 12013707411)) (node (lf 2031801) (lf 8486484164185122619456) (lf 2031801) (lf 2031801)) (node (lf 122610245066907) (lf 111061815083046) (lf 122610245066907) (lf 122610245066907)) (lf 3490073)) (node (node (lf 121506840682651) (lf 15435874328) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 1026943867054456916) (lf 5033730115) (lf 5033730115)) (node (lf 13134604255219359170628) (lf 8781343810401557757964) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3473749)) (node (node (lf 15235080355) (lf 8412580083304722071596) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874296258756) (lf 138001058529300) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136355080077512) (lf 8560226083593100328986) (lf 136355080077512) (lf 136355080077512)) (lf 3441023))) (node (node (node (lf 112709673787525) (lf 1008908580441292858) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 125351439925300) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 122055723565076) (lf 123709085524113) (lf 123709085524113)) (lf 2105595)) (node (node (lf 85771907383428) (lf 837755296490422296) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 981894675970031688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338079) (lf 127555160834096) (lf 6510338079) (lf 6510338079)) (lf 3195179)) (node (node (lf 2214846487) (lf 85767544537116) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 909828289194442764) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375461)) (node (node (lf 125355399856260) (lf 1116987273641623596) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 1130514567479771162) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960551) (lf 999900283352629284) (lf 7449960551) (lf 7449960551)) (lf 9328820248))))) (node (node (node (node (node (lf 548871) (lf 123151744958475) (lf 548871) (lf 548871)) (node (lf 95668720124038) (lf 11543593004) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 1130507970812559392) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040706222) (lf 1044936279760633894) (lf 16040706222) (lf 16040706222))) (node (node (lf 112710479093893) (lf 1116994971498381370) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 91269531746326) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2105581)) (node (node (lf 2080579607) (lf 1008892084880637976) (lf 2080579607) (lf 2080579607)) (node (lf 12953559197) (lf 123158724870216) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373598) (lf 13557497930) (lf 123160269373598) (lf 123160269373598)) (lf 3457325)) (node (node (lf 6375596059) (lf 1116978477548339228) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 16643981418) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273252903) (lf 8191246158425383026700) (lf 57731273252903) (lf 57731273252903)) (lf 3539301))) (node (node (node (lf 1204363) (lf 94561490010123) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 918839882200645684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 1130517867088445482) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666395640378834994) (lf 1044936280431722544) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1695883) (lf 13690830859) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 12483117114) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486509076) (lf 108861986488346) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3162371)) (node (node (lf 85231410240267290920763402) (lf 126450682724376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 1117004865827668044) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 127556503011396) (lf 141302345490641) (lf 141302345490641)) (lf 3522875)) (node (node (lf 53328528777241) (lf 119857237147676) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486430125394151096454) (lf 16845537300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 7010501419716539875348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 109960223064116) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 981896874993221684) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1130534361642156102) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 972886383511928902) (lf 958565) (lf 958565))) (node (node (lf 11879456909) (lf 136347495596043) (lf 11879456909) (lf 11879456909)) (node (lf 102266595197074) (lf 981890277923520576) (lf 102266595197074) (lf 102266595197074)) (node (lf 136354476007624) (lf 108862657576996) (lf 136354476007624) (lf 136354476007624)) (lf 3260685)) (node (node (lf 1286173) (lf 13690830872) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 1117004865827848268) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 7305577262904345001996) (lf 7181492323) (lf 7181492323)) (lf 3293515)) (node (node (lf 2617548835) (lf 1116987273641361452) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125765) (lf 16846028880) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258185) (lf 6272613645666841002010) (lf 7047258185) (lf 7047258185)) (lf 3219847))) (node (node (node (lf 1400971) (lf 7113965579) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 868404) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 87970862596116) (lf 5436448841) (lf 5436448841)) (node (lf 141303956185305) (lf 8781695121958818873412) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013756563) (lf 123152416636939) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 1026926275271098432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029609626) (lf 96768432144426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293467)) (node (node (lf 103914654638221) (lf 1026943867054456856) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235326147) (lf 126450951569492) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132963) (lf 828752500785184780) (lf 130307766132963) (lf 130307766132963)) (lf 3440987)) (node (node (lf 29140078338083) (lf 8043681230626878980140) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 1130496975025029142) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 936849888300892192) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85763786211335)))) (node (node (node (node (lf 548883) (lf 85771235524636) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 9150566939844758159404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920055308) (lf 1130500274499485732) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7449944113) (lf 8560226090190170095654) (lf 7449944113) (lf 7449944113))) (node (node (lf 7526974222789667537028) (lf 12886040640) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 864793390150582330) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 104463671476246) (lf 5704933395) (lf 5704933395)) (lf 1941693)) (node (node (lf 10134634630) (lf 1116978477548142616) (lf 10134634630) (lf 10134634630)) (node (lf 4362592315) (lf 136352864600136) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 15570763880) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 10805829783) (lf 9150422815860589019164) (lf 10805829783) (lf 10805829783)) (node (lf 918844288368394372) (lf 1035947768177016922) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643271) (lf 8781650055176219508748) (lf 128108608643271) (lf 128108608643271)) (lf 3457383))) (node (node (node (lf 1597587) (lf 864785695783780396) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 1008911876090232884) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707800064226900869260) (lf 1130507971886301232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 8781650074967428808752) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 1117004865827602443) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 1026922976736215098) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 96767761055776) (lf 53332287332377) (lf 53332287332377)) (lf 3252619)) (node (node (lf 102815008792731) (lf 12482723864) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926222913568) (lf 126457528238156) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 118760544075846) (lf 123709890896033) (lf 123709890896033)) (lf 3440961)) (node (node (lf 87046201075363972919820304) (lf 10469851164) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646665) (lf 16845668388) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 8560036929110215540756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627))) (node (node (node (lf 319495) (lf 5637570571) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 1117004865827602484) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 84671790792716) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 972891881070067792) (lf 2007269) (lf 2007269))) (node (node (lf 14027202705) (lf 15301640203) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461588500) (lf 1116998268757901376) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 130852890460196) (lf 50033349713947) (lf 50033349713947)) (lf 3244303)) (node (node (lf 18143888187405) (lf 125351037141016) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545776) (lf 15435874388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 6644129827) (lf 102266124582956) (lf 6644129827) (lf 6644129827)) (node (lf 128107668906183) (lf 16846274670) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835916005) (lf 7674611231267590848538) (lf 136904835916005) (lf 136904835916005)) (lf 3441021))) (node (node (node (lf 42333143932933) (lf 864793387331960843) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707655931444491223180) (lf 1035947767908483124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 96766955749396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854497302812360888) (lf 8191327260602071187536) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801122323) (lf 1117018061242564708) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276699) (lf 112163608428616) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 118758665027626) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 8117288054694580748428) (lf 774704901304713244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 126458467762266) (lf 14161633475) (lf 14161633475)) (node (lf 130307497681061) (lf 7453250294686092181516) (lf 130307497681061) (lf 130307497681061)) (lf 3318163)) (node (node (lf 29140078338053) (lf 8265060173910305767468) (lf 29140078338053) (lf 29140078338053)) (node (lf 120410416455883) (lf 1130491477735243802) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 7010510435711887654948) (lf 15906480301) (lf 15906480301)) (lf 94567328481304)))) (node (node (node (node (lf 1138821) (lf 85771235786780) (lf 1138821) (lf 1138821)) (node (lf 7046832165) (lf 9150593961442522431532) (lf 7046832165) (lf 7046832165)) (node (lf 121509793849541) (lf 1130500274633703462) (lf 121509793849541) (lf 121509793849541)) (node (lf 202317522337840) (lf 828759099868315690) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 81605370723245044590002182) (lf 1026926274868150283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 918836584202731578) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 114359276273686) (lf 14698569875) (lf 14698569875)) (lf 25636487262)) (node (node (lf 48929945346069) (lf 11543085080) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405471) (lf 1008916274808094792) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 111063425695806) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031)) (node (node (lf 12819095707) (lf 109961632350236) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 1117015860944126048) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777063) (lf 828747003763834900) (lf 131407277777063) (lf 131407277777063)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 109956800512052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1130517867491098672) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 999903583229689918) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 119855827861588) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 900825485704495168) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769417) (lf 114359947362336) (lf 66526963769417) (lf 66526963769417)) (lf 3350935)) (node (node (lf 102815008776339) (lf 1008911876090232856) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197744825) (lf 981896876067078220) (lf 141300197744825) (lf 141300197744825)) (node (lf 8302034753247350751392) (lf 118761215164496) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3547567)) (node (node (lf 123705863938193) (lf 1035913683316555804) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852103) (lf 16845766704) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032807) (lf 1071957876316946452) (lf 8121032807) (lf 8121032807)) (lf 3375481))) (node (node (node (lf 1630343) (lf 1138740) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 125351037141044) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 93467883945996) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988130267224) (lf 1071975470918910040) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1812127763) (lf 1138794) (lf 1812127763) (lf 1812127763)) (node (lf 1573049) (lf 136352327729216) (lf 1573049) (lf 1573049)) (node (lf 1558295504352788506) (lf 104464745218086) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326229)) (node (node (lf 1279039888305586188) (lf 14630469656) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602263833815416992) (lf 1035947767908483156) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1035953273856082082) (lf 7010456379322219577356) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375445)) (node (node (lf 15235063971) (lf 864785692092792876) (lf 15235063971) (lf 15235063971)) (node (lf 8560262142083443769540) (lf 1130514566540247052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355080093924) (lf 7674701303260138422298) (lf 136355080093924) (lf 136355080093924)) (lf 3359103))) (node (node (node (lf 81000834017446539126980612) (lf 12482723851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1035951066443415604) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 108861583835156) (lf 123709085556937) (lf 123709085556937)) (lf 2056411)) (node (node (lf 46732801187861) (lf 136347495776267) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 918844282260521032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832738461) (lf 104465416306736) (lf 14832738461) (lf 14832738461)) (lf 3424553)) (node (node (lf 8117414157133615890572) (lf 837755296490618908) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 126458870415456) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229124) (lf 828759097855049740) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490145)) (node (node (lf 94569074278532) (lf 981879282807242796) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 1130500273828397082) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909419) (lf 7969786163542802956324) (lf 909419) (lf 909419)) (lf 105557411430411)))) (node (node (node (node (lf 1138823) (lf 1026906486276390940) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 102260219002932) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1130534359494672422) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 1071957877793341482) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 1116998270033264704) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1116994970223018042) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623812) (lf 87971265249306) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17249018081)) (node (node (lf 1269787) (lf 102258474123288) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 1117002666804592712) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025212121) (lf 130854635290686) (lf 123710025212121) (lf 123710025212121)) (lf 3391803)) (node (node (lf 14966841503) (lf 1026906483659014172) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 137998105485324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 7453205263087864905748) (lf 127008828350631) (lf 127008828350631)) (lf 3375473))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 109958276907060) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1130514569895690302) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 936856486981271620) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 123151745449995) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 8265060184905422045248) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 93469494558756) (lf 136904298930377) (lf 136904298930377)) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 13422362648) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171377) (lf 9150593979034708475980) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746396616225063072) (lf 130857453863016) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227975)) (node (node (lf 1008894837821505680) (lf 11543150636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874309) (lf 16845930564) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032805) (lf 6272631657866327261206) (lf 8121032805) (lf 8121032805)) (lf 3473785))) (node (node (node (lf 352267) (lf 123154631229492) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 14630469684) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 111060070252556) (lf 16040845519) (lf 16040845519)) (node (lf 141303956299993) (lf 8781623061066245931070) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14161191059) (lf 1117012562409111559) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 981890278997311552) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 114360350015526) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 86322065875085) (lf 868376) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1035951066443415636) (lf 5033746499) (lf 5033746499)) (node (lf 13134604255219359170596) (lf 6272613637970259607564) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3490133)) (node (node (lf 12013887651) (lf 864785693569187884) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766045382) (lf 1130488178931875862) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030076801099) (lf 8781587012478017601562) (lf 61030076801099) (lf 61030076801099)) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 102261695397895) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 1117018059967332404) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 127553281785876) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056429)) (node (node (lf 10470203538) (lf 864776894657298456) (lf 10470203538) (lf 10470203538)) (node (lf 12953559227) (lf 1008916274136907848) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195727) (lf 130853695766576) (lf 123710025195727) (lf 123710025195727)) (lf 3309867)) (node (node (lf 4228128799) (lf 10469408796) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115941660810297348) (lf 15301689444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 936849886958714892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391845)) (node (node (lf 1026915284114751620) (lf 119858310889516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1130534358689366042) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 1071957877390688292) (lf 7449960527) (lf 7449960527)) (lf 1105944))))))
set_option maxRecDepth 524288 in
private def p25477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42a605c0b10c0d2fbe15f8f2097c33ccc0bc8f0918162f7c779802d003207dc7954bdf97de2f7c0bd8be098173ccc78481790cee19e4100832301662eac0c3817b0a1a302a799c2a10d553cc611480970d661bf2797c0b101660c8a50dc19f0a191aae5e786ab088a112479346ab979e3c9479780bf009e09fc0038f31176a017c04b86cd0d561bf4799827f054a072c02f86770c6e18bc11485e1178a3c9c76785890b5e286a799c1cb00be09fc11f8745045217845e2874118293cc633c8067052e08e43a282591e553cbe7848bac9e5b02ec5d24f2b84222eba794c19b0223014c0884f278cee2f147678bc29e4b001c5d94f238186025a790c2c91dbe0b9a78ac7d90e393c4e066853103853c3e05d879d0e822e92783c0b106453a3e05f8bac97df05f40c18bee98731f1c3624c1d8c4e19ec74787aa98271914607c6c10d353036740877c9803010c0464bf18f8e1bf25f6c1b906ad286e2fb8a1a97cf05ec0a5809700ea2f4636587c50d852ac633c85f715611d062268bd08d6f1d0404b86b70da91b3e367809697c7025c1cd86cf0e7f1ed439f4bd5809e014460e4bd180c619dc7874973805a08f2100c0651e0d001e5e7800717da1d14100829b00aa1a0c34086790cee3c541918207014602c40bc819f032e00c40e281d102e60ff45f18bd1180a2fdc5ea8c0f184230e461a814b099a09144b94bd1809a2f9c6008bf10482090c5e84c01809a30046094be78d061a040b9867717a630345fa8c03184a30a4123814b099a25ca5f1c19b014608045f18be6800f0a6c02a8f03000d2fb6341867d0cf22fb40c8835706351b663da86d8982b18445e34beb80ba017c5fa479d81862f1a003c0070de70a6c1f6c055040d001e341867f0536018c790826d179e19dc00d802d00623c445f6809d016205e40cf8191012202341fe83ff028e001c0cd8f22800f00b478881c50d0619fc14d8f2104da017c1428beb009a001c6008bf7187230d406b844b099a17841f686f302511b963ce86e4980309045e28bf1850a017c33b84450bc2283411486fd0d561b3404b80bf17de13346054007981e2fc46008c151826035c05f800697db0a6c7894beb8d0619fc14d8f2104da19e41918be3805a3c4401886770162067c0cd83fd17d22f8c5ef8beb17da09042f084cd14193c8e5f38c0318422fd46148c25017e09fc02e80d7000f112c26680069e4319e40ec823c9e3f19e4199831a9e3b056c78c47458d0619fc33c827104ea019c14b87449e3709d43a2c1d304791abe21d8051030e025c36786af0e7e0e62359c7c70d99001e09486e10dca1aac35986cd0e8a025c00383e89893064433c829106720c7a379c6e50f3a1d120d6c0bf035a025c62486f29e3319e433b814180ca050278bc6830cfa19e418d832305220d5a78ac67903220cd418f4f138cf20c8a788c1971de5080633c806704013c3e20a83f89e1b1f6c3c9c7cd0f253c2e14880c705653c1e33c86771e0d080614b823883f307e400d82009e1319e419a831a9e0f03840a24c498f8a1b2a623c677088e110c6238ecf18913c1602a829b1e07074410347a58c2e1af635e87a49e0313e429d4eff80ae0d841d44efd803a00c40fb47d78d321b063eb86c10f931f2433d4ef38cf219dc18ec06502890c6e18e80af0635121e25b846d0b92121a35cc2e70e3a1c7c36086b90e161edc38c82c90cb2084c1694edf9de61c720eec1db03ba190a35fc30709ee3b7a32dc4a10ebe196c35f87c08e1b1f343864efb8166142a387c67b0a361c3c3e54ef98e561c5e3ec87169def145c77ac7590e1f1f343b946bb8e1e0cac35d872e9de71f643854ef185963af633d8ebd0e1d1ebe3d786268eb71ef43ad46dd8d7e1b72777c7570ec71f643b14eed837214fa775c67905ee0be416182369dd31bac773c7bd0e1d3b96016802f0aad3b8e27b8081036e05ca770c1e1053208da76fc1b5010205ca74bc6370c563a5a76ec3070d253b6e14b82349db30a5411b47758d2e18543eb87d90f3d121e32b85170f761ef43ba447f88fe02842434ed786220b4a76ac019005e0e3a769c1d503a63b2a768c2f71d96019c0e98297046d14be1b4852e9d9f01a422a836907f90eee1dd8d37077234ba33ac69f0ce90eee7628d39077634b2766c0fd005a07f217dc67906020bea765c67905f53b2618286929d8f028405881be9d8b0f0c1db8d309d87015c1d24113833a044a760c0a7015a00ca75fc67b0f023af63de87ce9d7707540eb86429d73015c22a83a49d6f01a45e5845707f93ad602b866d0ca20eb2759c45f01693ac60c985049d5f19443394ead805e040a755c4f308693aa632686749d4f14a422884849d4b17742ec86510ce219f43214ea381960d1415b453385261822297c06908aa0fd2293c5330a5e1a4a290c5270a421a4a750c451090a02742844507978a13345e545038a0e02c42814e9f832614a422885089d3b19ec19487cb0f9a1cb274dc4bb0cb53a6627b83090d253a5e1838e9589ee1a4a749c3e509a23a4633d87631d1f1f643e44e8d87ca179a745c6450cb2157c3dc877f8f9a1dfa744c24b1d0f19ec38387a70fa13a1627986929d070f9426b447d88ea11f405a4e818fb21f5a73fc0e9027d39f6322865a9cf70a9c30d420f83b20a541074e79854e092a32bc6450cad39de233846d167d) (q (ReplayFast.packedGroup 6 0x1b865de86e1001d27460f68e8a90ff01340278be48dc308047b5439f80aa3c0a007cbab177a1b84171839f001e3d9c4a986830cee19fc33c8bb713a621fc5558a89054627441368aad83a2272a555cf5d1e7921fe7b389cb003621fa4e9cbb70cee2f3c7ba8f7090ff254c43f80c500c62edc02a86830cee19fc33c829d139607445d7826d048202344e881b11d663cf24e5c29d07d921fe5db8bc50d061a0433b867f0cf209c45d28f5f04863a7c4e989d10862272a370cf6712a62ed21cfc00f1ece032c14782b7039f0d145dd40b7851e165c302400f977a19f4341800f06a63d9c4a980b7186a3024612832705c63dba05bc67d0d06003c1a98f6712a62edc7b08f5d039d003e5de8bc515563d9c4a98beb030a254c00886770cf22f3c5da8bad088a17841718aad10fe003c3e386cd0e7a025c05b80b9174a0e7c5e18953176a0b8c2f0828f0dc216745e686790c5218dc33f82b30b86097c2bc8aae873f11141af867910fe17e41cf4aab95563d9c1478f3a9ee72ed47b28bc717862f34141843900a20d7c1dc8be295572ef45558f729ef3110c2228c4a95573d9c4a9871f155508ae22e822a95572ed41718aaa9eef30545db44cf899e30727bace9f18293c6e22d85ae8473019c341867f0cf23c6c11c41cf8cf22f3c5da8bad0bc20b8c0e74f2b9e562eca7b7c679150d3d7e33b86791e7a3d7c5d246d18da2025a7b0c6770cf22ed45db8bad1e7a0b8c7b04f2388723c8a4e5c3e513953d9e5de8f6b1ede3d9c0ce8f73979e3dc634a8bca9edf309c7b34aab8cfa1a0429d86770cf23cf45e58bc7175a144c5554f6d819e114405a4bd197a201da7b5cbb31ed30b445d44f6782222ecc5d482d117793d965d680c1178d30ae1488322984311647ad4c1f9856307c6104f63828a00b4103497380ca25cc0a24f61864e2a227afc24313a12a3e0c2817b151e31022d0c5a1179d310e04b87430d9931060c2818718851d0e3e38742980f019c14680b487f301a41fc4ba1818e02d25cfc0cb037d2a3e33b8c411d3e301a441c0c704591bf633b83fd80d20ff2370c5f91561168613f8289182d08b602a828f0169003e37086fd0e86003a115c29d0b41073e1938a8e839b028405982b2801f0b8c141818500ba19e4267800f0bc20fac116888304560ffc00681c9039e073411f8127028e01c460e8b9f1742010c04a4f5d88be3d6e14e86069eb311442864f5788be14327a9cf5307f926de2fb85f9156204844db420d80aa08327aac0a1056d3d4e01280b49ea311643034c478cf2019c14c823d006219dc22c83fc988b0a64303476f8a62121236ac41b07b50f9e36a8096802300446118285188904ae04e80af05650046141876e801f0a0c171800f002204ac1f3822c8d971b2c04b4c1f985609f46114a8b85c6144c5454287850e0a241458c1a850f307c1438c448f5b1f343d68626985f0d841c74c27816202bc3034c038d0219f402f805b00c2300c5e98c250e8214ec6138513119930ae1418279185d16862d0860a8edf0a2c61546e38896311a36cc2911e6d1ace36c86e28d53004c04b86b30d511bfe3b786fe8227014c0894a1f81e603c450f40d981b2042a087c053021d3d0e0c7810c97a32f4404b4f2183a607da78bc6cd012d254e0338952844f0b8c11346ab80aa1aaa5ecc0af17b130f602f82268cb3191432c4c2d852209b260ccef301b605da608c2a3065d300603286830d0219dc33c8019008e010c0a18145031a05da5fcc28d0479254e33c895297b3027415b4ba381960ada1d2c057089e0d841d24aa7808e0402364c6ff0ede1b22243c4fb090d261603180c704be30024a9c1d9052a08f2494c90d1252296c0798984921b243407880f5134524364a980f712191ad637f80130ede1ad2103c28f040d263632c896d8cf61ee43e687ca92631c4437cc7a70df10b065d481191759041e1608313020d1cae02980d9021d1c7e1498f3e8cb7191424584b50cb51aae1478f02858319e45534107977a0b0433c8a2306361aac38f819706460a6c148810712da306461682111821041e33c82c114460c6c355871f020e24c238fc6790d061a045fc8bd9066a05c44c680f715391aae7848baa85831cac33c82c10d56079438f831b17463c84518471f8d561c7c61e896d92da2fe40c88c491e223c7401680190e8a07da4b6cf17032e2fe238fc6ab0c6e18bc33c8bbd06661c7c191829b053e3c941028bab1e2200b400c81fd05ba041c4b687658b9e169a38fcbbd032e2eaa38ec7db0d731f343b246ab85821aac533864b05ce1c7439087d90f7a1c2c38d82c905a607b41028b870c5218dc33f8b7f1706173c2bc46ab8c8a1aac35c86590f721f3438f8f428d7318a431b867f0b6217142bc8a7c8d57191416086b8820f080433c8333032e0c8c14f8ba9020e1aac5db472b85820b9c38e87d90e560aa419447bb8f7a1eea369c6d3012d3d3e62487448eb31f343ac4f4d8c960afc1654f4b857e0b227a4c0650cf208ec11c802d015e3bca7a3c18d1e3908060ca82009e8b019433b867901b6057c0a14f4385820c4c1734f41853e3cfe229860697c32f845dd4f3d8a0e2eaa79dc45f0c0d3ce622980b49e6f065c1914f35853e181a784c0db1e212f861508be11e123c925f7c64b17dd2f865f08f09853e19e4605c323053e302a085c0530336) (ReplayFast.packedGroup 6 0x17dc34c4fe98f223f0a478c2970641230e030805f11e23f0c3c888c31fcf19243d94fe58192120a7f1c6f102a93f862ae87790f293f7e16686230ac50e4e32587b2871b0e3400e83929fbb1ecc35e861a9fb71e6c3848e789fb303240484fd7808a106c1b1838e9fab0af438a82c89fa71d7c3e74fd189f614627e7c30f05d13f3602d805f1f593f2e09a81748bcf1f243c485e69f7f3efc7e14fc989f21a5a7e3c75b093d3f163d987910bd11c863908ee71e993f0e2fb85e69f8306e41a84fbd89e23ef27dfc7890e953ef609a84e49cfb154401944d589f613523e0c75f0f8239f27ddc05d00c23e5424587671f731d6c2504fb7852e0c7a7dac5510a9e00ca7d9c4ad0942127c076837502ee10d40d184630a393ec618086929f5f06dc0d980b49f5b0a9c1264fab81ee05527d4c7910f653e9e3e482bf1e2a0baa32bc96d0cad3e9615f82ea9f47018402d8f9c9f43018402f8f969f3f25b473e4f9d88d2102a7cdc05d00b606a40a94f998ece1eec73e4f978a8a17a27cac48b09ad3cde14b82f11e6d3e4e3a686ec9f23018c06280b49f1f00640fb4f8d89de13a27c5c361078e3b0a3d5c58b0f1e1eaa7c4c045011d3e1e1fc83fd06c63aaa7c2c04703f91cf661c873c9f0713d40bb453d8bde10ca29bc53d0d1214da7c0c291056501de05e803b080e01da7bfc2b3016612027bec04102013dee34a86188fa70f543e94f75819e0aca7b9c4c90a093dc6228850a8aaf155c3214f6f85220c82131c2630d253db61b6836b0c850d0e1a583430d253dae76981fc9ecf033c15b4f6380a6066c05a4f61867e1a4a7afc29305653d6e06784809e970ce41488ba29e8706440de4319833e0c6279dc291056d3cb618b80b49e470a440cf8f6c9d67067c7594f1d86b60e6278cc10d005e3b0a759c29f1d653c0e22d83aa9dc3116c7614edb805a040203ac40700e93b6601881fc9da3113c7614ecd85921c34396832884cf09a413386929d733c543e44eb786c23b0a75ac29f0c113abe76981f69d5b067c2824ea786c20eb274bc44f075909be39a867a84d709bc347826a8ea31d442374e7f82ce023261fc3850bd63a5c2bb4c35805a040a601c0c9084202421b3c73506550d961b383650c852f9e14f832097a30b4c38b870a8fb31b0434b47d58eee145a3e9c66b0bb51abe02e86ae8fa3007475647cd80b62f423e5c0b917cd089e02f82268f8b13e460147bd8c9a3ad21ddc5b107751ed60238ecc8f5f19e476847a7808e07da3cbc6771d6d158632385608ac7191c2b1412780ba049a03bc05b00ed08a602f822882530174094439b80a20e6a039c05b00e50fae03083ea873301441cc439d80a20e72084c04d02110fa603083e880eb016c03a407980b601e2166c64b05990b2e32582ca859f192c16744a38c92128a253c649094d129632484a48943192425042c98c960b2224fc649093d159632385648abb191c2ae455f8c8e157a3c6c7bd0f5d1e063de878c8e371ef438d46f78f7a1bda3bcc7bd0f011cde3e687ca8e071f3438146ad8f6a1ab2365c7c50d951a9e3e286a68e6b1cdc39a47278e6e1c9a38ac7370e291c2639b87088df71cdc37d46f18e6e1bc23bbc7790eed1dae3bc876a8ebf1de43af474f8ef21d3a377c7790ddd1e463d387968f1f1e9c3c7474d8f4e1d323c1c7a70f051ac63ec86b08f131f643c847558fb21e22394c7290ea91cee394873a8cf71f5433d47cf8fa619ea3e5c7cb0cf51ece3e8867a8f631f3c33d46278f66189a3d5c7b10c4d1ac63d5862680271ac400946ad8d5a004a353c6a70025081e02a82069847192c7a54c0980ce3b825fcc0671db12fae0338eda8ceb193433a4be58c9a3aba557c0cd1d4d0fd603483f4812b018c04a409180c602422bcc64f0af10fde03483f687f701a41fd420b80aa082a104c055041108f6033823c846b019c11a423780ce08da11dc06704750bde33c82f68cdb193433644e58cee1392273c67709cd13a633b84e889c719dc27143a780ae0e9a047c063011d0236031808c8127018c049410d80a604322bbc64f0aed15fe327857e8af7193c2bd457d8c9e15f2337c64d0cdd19ce32686728ce3193433842fd8cf20bf217cc67905f10bd633c82f49557019473f413f80ca04fa09ec0650279050e032814289d719dc27543a980ae0ea21d5c05707552a261f1822a93a7019c4e94a2386d23ae2107c055041d26de2f58692921b1c44383c7a70e0d1f1e2f7830504d91d264868a228dbf063c088416f80a63d0a0b6c16f0d2205b2366c5ef04d91b160b1804102091b0e0c98525037d0eb602b83ac86ab14941a6c1930a1506261aa868b0699041e0c481068457003c78f8bba831319dc4db85f9171d02de3948748812f1b0c3e286de801f2eec05b800f04562f145de8061031a3c640ac81471e3a080433b8bb717523cb45d28ba704fa01340c48037151201cc36287c70d9a3c8c04b8bc708863a7c5e54a89847e090c370cf49176908ae33e8683016e0d4c16b40b78dc2015400780650cee19e405b818d1ec502de370800f016e30fc08f805512a6308c08382070bc200b45e78ef301623d6a0a2c273018e0ada05bc00f023e041c3708953001e2f145da80b70bc22f3a05bcbad02fe0184147895300aa019433b867904561c7c05b8f730b02182c10480b1005a05124e9c67917f1))) (q (q (ReplayFast.packedGroup 6 0x42b68568d211a5a0efc69850ada15a349c1d88d38a177109424050ad877242b285cc4f9015a02a401280210cee1bf47798f3d1191405e80b86149ec315342bb4347868e3d8285bc3110d3142d638a82cea16721f42b250b18076090c3e650af8e221be410d50ad876a348a845c54d0af1338e8458ce28f9701743e545ad8a8615722d4c70d059d109e2d686310b51098e2138262993f17bc045843498cb0c0c18f4c518e1a0b22627cc4f18ce31340a58c64989f313c628814d193d313e0a78149189d42261819088a15717b434950a981ea129a853c2d11a353b3615e8ecca14b1cb482a50a3842233ea850cff5213f21f4164509d9916045c637509b815a026c2ea8484a13302b4054850aa12f342c08c8c8ca12b32c46388053212704546465091992e045463c4015815202b428587ff004200540808c7d116603d4429508f8c0e16b23f0c5f90d2d1f5634b87d50fc1423619487350fc5422e1088cfc9ffb0c247fe508989e204d40b8508785fe0d4a842c4f10d25420e2f6857ea103015c02a907f8a9a16aa373c30105ed1b261ad83b307310e9e22e83a68d8f02c405081c2801b137418e400583ba0fb2001c2e3048600140938003001a1b22002c6e70dca1bfc3638227000a01ca83ec08d01223a561818e948d9309e4364507b86e2190a155c0610bc2072c152822917e20aac78b507987c6139a7d7cfaf20e141de3d987910bc5267e3c8876893031e24385494f930224264a7890901ea267a4a7c0f101ee253a4c0c925130203cc52b4fdf8cf20bfc3494ec98d463b2274bc3dd1d2e0f82251c37b1fbe128c31086250ac621f41654fdf8eba1d843c187151fbd41d631182cca0e715142ae507189ea14ea837c1911939401627d90050c4241b62f1906b9e1a1a5a834cbcf053e1812802c4fb200a4172833c6210936158a832c68f0d1a05cc0b8804101213f1e2a68fc6a0c71d3c3c250618f661d34207505f8bee3f862a28fe10bc5417627d84d0a0b717d42a385e2a0b30c242f7808b04e1415e1c0838900654156188832aa0a7011404a48178c96205a828c8d101fa029401483ed209f081466a504d8ef21e8a7ffc6511fc71a843374e1d8f623b9c16448d7896e3e7a41bc879106e03f41898e1d0442235a70ec0a50146019c1918e1c9f8f17442bb4d6b848e35aa7afc06900ca13c42734e1b9ebe0d3a70cc3751f8d37ce0528ded80520fb26dfd00f0a31367623b853e9b373a0434c4d9781da12926cac75f093d35460318027002e01946a1c10102e935063228f9e998b13dc218496d9b3a365c0a58d42917716fc745487d8f061c4243ac2bd01e20b2a434c2bd05952016183806300ca2012431c0ed02e91f0e15e87c30591216e7f1867a90a313b40df48179d7a308a3e1c7150f86205a07ec0fd05b9212e2a2855e9087019c6ca8843029605346cd48439b2a018c0338d410292357a41cc64512da205e2e58658900b13d40dc81728fdf1914241c4ad1f3d03f682580a500d2018c00b80670052193435083ed01fa0c1c6e58345066a06e400787ef1086205c0fb8829100a07ac43188690442120c34984f709e2212c42d83e51ade091c70c448390be029c04c80670bd6212c2418469054a386a402c0671009205e19a8345060e019c40b8ffe8fdf0c1c6e5833503720d143f74817802e00a482685ed03f920166a8880505c63312402cdf31b7e0b446f647f58b86157a3f7c063004e005c033802900ca04040ba868d09e209c40fb87ef1176201441c80f503d236446d182d11b4d1fbe15e87ef0fea21d443e80f5059637343fe47ef857a205c7a682c910a203d40f487ee90a307a441948178c963af23fec4af0fe3122c25040fd81fa1fae3f588170fe203dc3fe481781e603c442847eb8fd6203c07a881681fb21e4013801701fa02940518323062631ca6e6c7150ec1372e0318027002e0194080816c9aa3018c03380651aa2372c1218dcca09b0c1c031806700ca09ac13983450d1a05ca825c0a3004e0432824c4f909a516362c686429b8f1ecc35e861485d7088417585e50f221c8a3d2c7a50f653656031806700ca354c6e3814f1b29411e0528099056d411600b802903f9410e7d485e4a0831ecc35e8618a07f16fc2af503d890a10c281dc2bf1de140e627d84d2a06f17dc72c5035814a026415950338d7a1eca7dccfb90f613f4e7e9849ea06317f43eb41df83be078432146d380be09e4369502f813a120a816c041018e0954048502b819640a60c880b4883313cc20c8692a04f064c05a502588ba0eaa811c28d0565408624584d2a03f15142b1501d880610046a2501b854e3a7280cc617202f1af43df501585ae19c2809c4cd07d11b2612180730d9230f21f5c5e107d540460c180d7024d403e3bb87ce993b019c14b80b4992b039c18e46b3993a178464a41098306049c3598108a01b028404f8606a01715f42f585ed01290e6e2248583073506560ca80e102192fae1788beaa0131794803c30b043e0bd2802c76b0fc2400e2fb8696a003099415cc0c701210ac615c809f05611cbe773872e9fff09b4138816902b6099c5d58bb505c62ef27fec4f7011605da791cf2306ad3fee20085169ff317e47fbc46d0ee93c8e791853e9feb150c2af4ff38b163fc63aa877c9fdf14647f6c7770fc10416350869281ff041400c80fe9fd7) (ReplayFast.packedGroup 6 0x154489d4f998c923e648ae51c586fa3f4a8e1c3ed0b553a5633c8e94a36f1d8c3c491b6a38317f434b51bf89163f4a8dec1eb1d15419e8338c1c8d7706a435d51bb83e2463a8dcc6951d3946de82d8a6f222229da8dac21f1f2d39f62bf8579071639f28cbc87d059d41be84690b69a870c0c277919707de04d487f84e50c7a19043d782f70afa0a5c20d838b046e05cc6a1802320dd304631f87ae8e6b1cd460851b389622c1a7e9c6491fa5350e0408d42a363401c34c51af8bfa29da1ebc64b0e6e1ee48c98659095216c41eb51ad895a464a8d5c1f123530af416450df86fa19243e787b121821d3c3bc840d048a437a87fc4f1060643fa83dc36f20f542d685a867aa34f43e43d951a585fe0412883c4ad16e94416882910719f20c0c09a8d429fab3f5433d5105805a00bc88251a380e21f3c3a7840ca343010c047519f90fa0b328cdc7850f0e1c543af919b05991aee18886baa33b0a841384ebd81ee1f3c75e82cb0ebe466e31284a4a33303240474da183ca0b226cccd991b42052c6a75197892e04ec2725195889a0fda8c9c64b1f3d46461b4845507ed1f8e059832086cf0d9c3f1518f8a8a3afe75f855ea0ef151483b518d81ee3eea7d8c6791f61462e2268484a3130ff42268434a30f02c41905185805e0ff28c1c305020946063ca877920e545fe146823ca2fb00b4017823d01660ff28b3c0af0162459a8bdc197063d45e6017801d020145de5678ac722e602f4564517588da173430a447988f202d27d9c0f5059500960128fb2a2e7193434f8692a2e318f42d2465b81ea196a8b7cf9501da047c0ba516d825e05ca7d9c0ad07f91ae624584f722221d9c35c875b0ee63eca81dc64b207545ae3af8784a2d3116414c9166a207440c30e861f0bd2267c26b51038f923f143b1910283c307840e98578a2cf08f401883fca29f294c8a78a5a9f3312b47cc9110a2cb12b42588b16a2c71e441858db6a2c30e147e3515f819a121235dc6bb10d145768ac8b90a2b7173c2a691489ec3173c7b051599d2244428abc79322ab1e8430a51538cd632c28a8c46d0c29452e2e7914aa29f02f452a514d8a8a1fd25facbf50c2e08442c5514b87da109a8a4c6510b492ba62fc8ae8a28f17e45b351459dce0b3a8a1c4fb169144262579108a28313ec2368e72a223122c82e4ec5a22229821ddc3bb1d893bbe2458f951dde127a47fc0f701ea23fa397c8690e5e0cba89fce8117e527462e289d0a27b00740fe4fa5831a0d4a196c023015608f2082c64d020909be137832c9dbf3e9476f8c22a277074c2be51398b5e169c2e98ec2a26f11dc25f8534a26b012c21a513389562c32898c479225f0e1c21a512d8c96447a895cfc3225317dc3c88db78fbe1a626dac38b03ea15f26d9cdb31b6e1a546da512781ee26ba892c78d0f29448e322864914b944862fc8698a23f1ec488ecee710d1446e1c58434920f03d407b8906a23312ac2568b1ea22f0aa47ee5115851a0ada889c647218144462558a38a21b0f54886510f83b20a5411e510d8796109a885c4ab095a2c3a884c4ab127d440686e894aa1f31e4482d50d18942189416550c18a8a3f1242dc64901ee216a850c4ab095a290283ec4ad095e24aa815c5b32141000e13e8002a00b19e483e4ff38b663fca364c4470d91302631f8c0890a3063442840bd8bee401203ac0bd00e90a0e148902a8213035c08442278506089a7fac4f12201327e0ed820a988f06648684bff833243025fec4f7193d2fee1498ea297eb16cc7fa4bf386221a6a0a1c05d0cee01845fe8ecf17f6017c5fa895317e6311c5ff86370c5e43e20a0c6770cf2050c017814101620ff40cb800ea17302a433b80ad217214345e54e9b8c8a3a6a006c199001933e667c8091220f006c00e9105846e02cc1fb51038c42135a880c13509cd43fe09a90fd89ca190476550fb80ba017c7d24cf9813e028411b803107ed3326664821119f143e62c485af118543de22d8f8aa1eb3ba416548a5914a179a462c15501ee2312879c4690a2d43c67438fcca1df0a841a948a5914a23527d4c1b920e12296030805f1f86192c7d448a1897e22941be88a0a1d71ecc3a6840a9f433ea47e148679f5243b2424c7790feb07b43fa45e7a1d6179c42485ef21dd179e2f390f110c2018402d840b0e961e247d045e7a1e2218487586110c8e018402f85e710cd43c687585ed21df0a944134fa19f42219a875c8670bee43ac413805b00be43b43cd8709049943b6030805f1f8543ae2f6886110ce3e842e187930f42185a874c5b503d63fd2873c28f04194396016801903f9302617b82fd0602302273fc0c51cfd438e0e8820aa1c318fc2d540938192024a756c45f1d59437e1be901ea1bb323408c8cb0a1b717e42fb8b1c9d8b34e47628d3ca1b317342e58b1aa09b413430b400d81d2003286bc0bd087e1f321b2c64306ca43562aa8032a1a70c8c19082ff1d950e9e2ca83a697f307645fc50d188ae137c28450cf81c2042a428c15d10a204fa302c19b0641180e30180b30c0943362fc86990fba1c6c3c082d30c46162a7f9c5431fea17e47f946c980ba01440c386b70d91432e15e8c1ca193084464250c789ee05da862c211190d430e245849ea01f403c28e50c189be04fa85fc1f70af91b4e61e86ff0da5059e0b38692a17b341468183b11a11)) (q (ReplayFast.packedGroup 6 0x2ac30385ae89772dec88584bb16a52dee5a591b316f508de11b918892d71a943df409b80ca00a48ed40258136009225ec4f70bd60c0c25e8d45217e449c90180870ca625ac80b802102020b740fb857d0c7e476c0ad90950ffd25ae27b85eb224e480c0318087202e462225ec4bd0bd642fa25ec4bd0f7e1a9427b85eb0606449c0318087010244ec012918922de00b417a810f066e0cf44b5910b220125ae2f584f7224e018c0438081004a44ec181916f0f7e1a9417a83370983130468544bd8bd642fc3df86a5098213dc2f58303224e018c0438081227600948c4916f005a481417a810f097a0cdc19e90dd12d500960568025090a10aa902c6a505860bd419b8d0aa27744ec05582332311480e181863d0c8212642be81310f5d42fe018801d0a9e42fa900c85f10ba46228ffc46908da28d28fec5470bea17928fdc9c114e228b451d8a6f054e11b42fa8e2aa3f3115c28551f78bee1dd28faca3909722482739c5f71ce647ce27d8a5e846f02ac11b51f18606476c0b88175003606d404851df8606450417b819102e1475e17b82f900ce45ba8d2c06500ce0be225dc4bb096e24fa8d1c0990146070c6e55189860645bc01991778262476a25ec959097a2c1a8b7c2c3058a00ca8b0c06500c605d2778c64b1de145662368e7aa297257c1f28946a28305c40ba80c50385449e8c48432a233032424250f9942a406c57250eb8f921d8c741508d8bee1f5282ec36307ed40661f289b2a02f193c33c82c30aa2190a7ccc3e5017919ce2e786729ef706d41a94ebd8bee0f947468feb0bc6087c185862105f2047c7414abfa16e2afa608c577182215fa6a7d0190cb135360f482c896af3a048e04b1d8b56169c3dcc45d1d8517261e184088b6f02bc0cf8eea84df09bc1f191ef0b6e27dc05e89f88b6f09bc3dc85b71d9e0c0c32583e3136617dc5af8ac70d421efc58e83f9006202cc22c914b0f6643e45ab45b784de1ee4181864b07c626cc5ad85f70b6e15342e48afd0ba2351458e8031003a0d8c0fb857a9a8b17ac8b045c988da172480b86588b6f2d5c2db898c8f7f193c2f58e948f730c0c325867907c617dc3df85eb09ee1ee4082865522ee2d7e15390b7062242323dfc5f716aa01a41f183f9164202cc3d987c90f223a043b185e31fd6188418591df1d051ee65b185f70c9617ac15e91a716be458457f85c90cb21ee43df870d0f261af41648fc30482185a4d9c7c90ec61ecc3c884fb09aa417408f86210bd2303c10f91d6935f4514382426f940e09bc32591eb16fd218e38887830fe91b26278817502e233e41f78f90890f192c3d887b31dce1c1c1668487049d1ae60358174890f01ac431441781da068c0b843d783e23b9c8d4426f890e0f5c1ba864b07c609bc4d78a151366468c59e426f890e0f5c1ba85eb082e0e1435c826f2266192c3d8875b06ea449c253426f8c9619e44fd89a3160211b43e787370eee1e8446b8b691a8a192c0d482a704de3dec28d46b98c962d8475e89b28caf07a48d4448787ae0d8c58e85eb1a861b241b183fd08b23b3c32785eb1d2a106c1c283030c960f8c2438d4d0d4244648ae86b90cae17245894d4d86c60ff422c8ecf0c9e17ac74a8411070a0f8c352915b156e35348ac4ab795be2adc57491409a9b106c1ba864b07c60a9c6a680ed0f621f243ad8763094e44442558b129a9b0c0c86381a30c961cdc396832e890f2c048fa848716b11b261eb8363163a192c3644b1d87f613c488290fe8d932d84181837507c617ac20b841b1a862e2424587b10f921d6c3b1916f09490f5e7cc864b07c61b241eb89af963a192c3d88ee708d626ba58ec9fb164a268c234807121d50f5e1eb86c909de17ac58e86791a9a0bfc0828b869a9b1b247cc83d709de2c745a8864b0e6e1e843e786ef0bd62e1c7b09127135e2b540d4815700d610d45c18a0708c6351e2fc82a70c3135168d28acc8d933e645b089b30bf7192c3d88ee708d703dc43443d79f323b3c8f983f907f602842268459005e0074046810308d60f5c8f8446b8c962d845c48a1513662cf424580f700e21ec46a2885b1a9635346a78d470eb611ac2fd86c9094147ce2f58b7907c62c7432591f723e645728fbd1f316d13e667cc91ef89e243fc88285eb1a853e665bc91ef1f320fe422c91f0a3eb192c36091f4a3e33b3c1f1864b0f923a048fa915d22b647c28facb6922b647a27cccb790606193c33c85eb09ee1a4c1f191f50d422da47cc8b90a3eb0f8c35291f39ec247c632587c91d021d8c8f4911116e147a65ac91e916cd47be5bc8b1d07af3b3c32583d707f12c7632585eb131a3e7c2db8b1d095a45845b343d7889a0f5c7cf43658cf200cc16183649d1716fc7454b1d8b6217242db85770a9a2c728f6c36307f547a627d87e087af0f5c8f44b8d95be28345c68ecd854e07c47664e8b8cb23a2c3dc862318a147ae0f88fd4a3d312dc5864b6d89f62db283acee720e9479e1888ae0a3cb13ec5f951e383e247528f0c4fb16f5477e08f8eeaa3bb0c4460751db9d960bdc14b8236a3b318d417b51d786160be287ac2bd01e243d40aa51d58c963f528e9c3111d3944ee89d8236a3a318d42d551cf8c961cda8e6c1f106223b328e5d05b1e1a47026cad0731b2a1e128e4c6490e6d05860b08272a2b3192450691591429471e07a84a0a277) (ReplayFast.packedGroup 6 0x30441c2838b00ae3b4a137c021026a09bc35087bf16f22d2c08f84b7099f0af477880f512c512de32587cf0ed6133a137c135023e09bc5bc84b71695133e2458e83165512de325867b0e2a1cdc38c84b715b20af418891a91dae084474e44b78c961f3c3b587370fb6122c7ca8e8309fa2afa137c13500421efc13784cf0bee12dc2a4454ba16e2b622a4c5f70c9604d418185eb0e6e1f6c7eb8065216e224c84a86990af20c2c62344b78c961f3c3b587b10eb61cdc3d0811f096e122c7ca83e30a9112c62fb84f7060603bc15384b10a9a238c84a454989ee17ac2d886170c2a118c2158375094a03d449b82a3123113f62ef90ca899f13dc09a8fd7023e01943258b89142a2394572848b212a0a9c39b867b0f9e1e84384876b09ae134c1f191b9096317ac30c861708c616c4218857900d60794128426f8c9627e45b08ac904de0a9c2fb9033096112de5058ad9054e173c33482b10c0638a2258c4f70bd612c20f3c1e70f3d12c630c861708c610ac1c285cd15fd008601080130926448c2588a4f14ba29ec234907d092112c625880130926448c24184f90fde07bc52d44b194c2124e009848309f2124c32587370fb6400c5c344938026120c27c802109620c0c09a84f1235a12dc3258469057a124c38744b7964a400c3ee87bb1d362512258c0130c96120c27c81ef16f1124e20b8ef089231cdc3b9813509e20c0c8078517034613e40b990fd19f2139a247c3211dd5123622b83f6890704d427891ef09cd0b5627c8ff48027004c5348013224629842418a5083df17dc3ec41e79d021a5a093ca79149201b63e787c90ed63a043c48ebc806f03d43fe4013804200dc009864b01aa283a009c64b0f9e1d3c5a9848b00da2e1c009812707ca3a4c2888409093a44b2093c64b0f623b9c32b89f280272d4c5c3848b0c961ec477387cf0ed6051c1708b3f11d623a450b91a9057a07bc0f380131de101b65a9864b0f9e1f243c48e810ed60c0c03682d52072444409342d59d7a2cfa036d1bf0f9e1ddc5cb8b4722ba13ec7fd4037806e2dac8d6806c81f303bc56e406d8c9603544fb4037804200dc03691ad01f104262a6857a81f32de407c8a010c961f3c3b5848b1d0601743d88ee70f921c5c0a382e10cb6042415e8c1d05923bc416a854b03de013c00940f98c961ec4773865713dd03be81885fd0a8e4022036c0ef00da12341f280f8891b192c06a89fa81f3192c18189b281df192c4f580d58f623b9c32b40ad89f6400a036c64b075e051c2ac82e1117e22f44fc8b6116420f943e787b10e9e1dac77382bd05960b240f781e70026188424884931f8a1a9c122873906fe1032009ce930f1a3a0c0c3854901aa004a01bc021006e02b403680f9149e290452e8a731506122c1f280ee86cb122c07783e514cd03e601b80ad22463e7a036c0ad149228f453d8a5500da29aa01bc021006d03be1bb8465093e10243a6875c80db0ddc0774037860612dc01b864b060646b43e7867b0f921d3c3af87770e2a1e241b28b151722237c4708a0f167212ac1bb8465057a3f4c25390610a2e1024310848d091e03e4036844309fa0b240f382450d5a179430086ce86cb192c3e48e810f9e1dac81c812706ca12ac8a74365a2222c7a093c64b168e26cc27d82bd099e177c34b4037860612dc0a3803681df1f0486140378c960b843e7874f0ebe1dac2588b3f163223ac474859917162e5c88582bd06ee3a4c60e83e5081a0d940c3854b0a9200dc0778013824e1b9400944b18c961f243c48e810f9e1dac8c984b122ca2bcc75e8b10896f192c2e484b715fa235c5ad44b78c9612dc5b49019164d17263258b2116c62bfc5aa8b6107ca3e7c3e7898d0e9e0f042e450219d224082888c3e52221453e1bb91bea277290c529911b94b60f948a7510b967e16645c58e83172d44060b88175018a024286ec4891fa542862fb86149603006c018838e8f5f2fe43d78578896f3e7c25b8aed15fa40645805039891640e284ac5510a9e4622769c30317f217ac2bb857907063b4c8c4503d94aa454451b501789ee17ac043911a9faf13dc2f5801d010e0e2c8934f218bee45d26a1c2a50495311e79081f705860bd2137cc4704dd2fe631f855123b52dee2fe8aca846f0c0c17b82f904660b0c11b496b89ee17ac32786790c86405c1628ec107fa10c4031916f0152176e05583208b6f04048ef432985460ca22cccb8b09162d8a1b2c4a516c502b653480ad214212dc51b40ad947a12c452a40218606008409a8337097a13dc2f5850b014e02b41f7845b08be0d947c68383070a0e2c319863d0c82125c0198ecb17f207842d785da897b028c2db436588a20d261f7842a866f17ac6a18ff480af018c0348099014e40f2010c4bd00ae0082119c065003e475a02bc38b0606015c11991db02620402119c2c50201015e1c58eda804317ac25e838307160c0c27b9161004201544b587bf06ca0cdc17a863f058607dc2bc405583c208da010c30309ee45844b58503097a0e2c1c283830f7e15a42ba805706920cdc0b8817700aa04bc0408fd70842008431a86530b26166417a8461046608da010c5690042176a02bc365097900865bd91890042126402b4b7b805a126480b405580aa2fe4260d16f05e90d961c284bb098108ce01181e3046602d202bc64f202e0d94760805500ae)))) (q (q (ReplayFast.packedGroup 6 0x4402126c493092209342a48b51082e2dc22a4c549049a192c18187c90cf63a043b187890e2a1ea475e87388f5344443bbc65713fd1ce632b89f68a93124c02a84910a9209322dbc46d15d9152635087bf0a922c9459b8417857a13ec245864b0606307460787c90a820c2c3b19039023e476420b45498d421efc2fb8b290c961f2474084fb0d2d124601080550d421efc126864b0b6217542e78549090613e42db84910e6e1e84356449188d212447ee82a513f516de32587390e6e1e843ed85b7092211b48e08af489231cdc3d084910c2a12ac86d473995ee3fe45a145c98eee1ea22a4c6a10f7e17542e785b10c961cdc3d087db0a921724356c4692141172632587b10eb61cdc3ed87a123d211a430a90db09560ddc8df84a701ea25922a4c5490b9211b485045c9815a2bc22dbc5f722ea2bb22a4caf70b922d0a25bc13509e20c0c25b426f808a05d2077c7370f4203bc13789e30d5a27c2137c2a71cf6185c23685f515e903be234911680ab0c0c077805509e204d42418bf909f212f400a84fd01f2190416284e908ae0fdc00e836304de440202ac0ef049a152402a87390c961cdc3ed87a10b6e17dc85b89db157a11a415286188f5f27dc563870f8bee2d7a2dbc64b01531cdc3ed80ac80ab152412680550c961f243c487370fb60c0c054870f0bfa151c34c85e50616087c17c811f0b6d1cb682b85768e1f2b742edc5f7216d02a64d984fb07ca47045f98ac280ab03bc18185eb1fae02a4032812f0e1e0e1485f857700aa18fc84a85db05e91c3e7eb80a900ca00941c18131025e17ac396863f0e1e15e2396c5eb1fae015418182f5064202ac73e870f83ca4752012cfd709ee17ac01290950aed16de32587cf0ed61cdc3ed85b715a242dc2fe8b6e8cb70c4481845b7936640e427d83e517e62ae22a4c0ef049a008432d864b0f9e1dac33d87150e6e1f6c39686510a9a0c0c2db870f023e105c56f85491419105e32587b10eb619ec38a8303091613ec3d786870d1a19b425484a1082e36fa3d7c7af0af20aec6d0473980421944840854d060617ac27b8fd71a8a13f42bc857700ae04bc1c19189188e07445f385a68cb7192c39c87370cf61f3c39687a10fb61c543b591e906061f0432d811f15be28345fc8549854e152232dc4fb0cb51ce62f58fd70152047c03287bb0e7102a62f5830301511f0681c8b37171e2b7c50684691a8d1eee1c2857711a6425239cc7370f9e1e843ed876b23d240e45c78adf162628342dc86008e1f16dc81c8b708b6f2d648f28acc8a9703e43208237a3f213a2077c02101de152c2e785d50b62093432587370f4217dc30a846908da2acc30089e281df00842ea83030bd613dc02b80ef026a0cdc5fc84bd213208dc757857d070645bc07c423789ee021c80b8aaf02e503e676588f105ed03be07c864b0f9e1dac07740f99fae00843df865d09ee17542f5805706062fe4757857d070608dc07c864122de426c4b540f989ee0c0c2db91da81df09340778fd7004213dc2ea85eb00ae152c2e785b10606047c07c90390c7e0b0c0fb857d070623248b740ef9fae008427b85d50bd6015c2a585cf0b62093418180ef0c7e0b0c0fb857d070645bc00a84fb116d03e632580ef0e6e1f3c3d0876b01f240e479089e681f3192c07c46ad8bea45d2300c2a71cf6185c23690da81f31f243c487cf0ed61cdc3d0903901f217dc30040ef8c961cdc3d080ef13ae17dc154861681df1f243c487370f4203bc2fb86011595152e01085cf0c96152c24184f90e1d152e01085d50a9611fc2e785b1049a192c39b86ac8e33006c2dbc02d0b6d1ab63ed86ad0c06196c27c8311156d152e010864b0a960cdc38bc4f90b9e1c3e39b87db0cb72fcc57486968a97093401085cf0f7e19a42a585eb0baa16c432583031fae196c08f8bf91d5e15f41c1823706161cdc356c7db0d5a28348f289de8d5b1f6c3d0869915d2456486d46a7805a00c424c465b8c961cdc3e787a10ed640e45c78b130b9317e48ba454b8c060ac456689fb16ce0a9c2fc8e28899f0e242bd40d58c96035225bc641092e476c00d85b684df2a9c2bd424d8606008412686a10f7e152c32587370f9e1f243ed876b0f1217dc1378ebd096e3f2424144b78c961f243c487cf0ed61cdc3ed84cf0cb509be181802104de093435087bf0a9617dc32587370fb62c84801869909f20c2c24182f9166a087c25b84cd1f41152e32580d51429152615e91a9065e0b2c0f281a301da15e43468170849b1524325824d0e6e1f3c3e487db0ed61e242a585c90905152e18185f7157e3af42a5465b96423af45aa459980420c0c2d885cf0bee1cdc3e787c90f421f6c3b587890b32120c27c91c115c6284c300c2a30c2d16662fb8617054a27bc75e8a0a849b1524137864b0042285459e8ae50e6e19ec3d887db0e121d6c1538599049a120c2efc4f917e5093650a8ae5054e2d841818bf90c962e2424585df043e3a2412681e500d615e42bd868d06ea365c0ba45df8c960be418590f88b3316c42ea8fdd08ce2c5a2a4c0210c9609bc2a487370fb6166419b85c989f2400a054cc1109fa0e0c05480ab064208da2cccfd7004209bc3258549060617ac39b87db17f23abc2fb857d070608dc18586988a9328544728ae5054e13f42d885cf0e6e2e543d085f90c2d13f627b85eb0606) (q (ReplayFast.packedGroup 6 0x12de7f7869a83df0c0c17b91db066a00b40104163896e004c0b181ef117e238c5b688d723ba192c7cc8a7c91af235c52548e396da29b446bc64b23b922fe5738ac11f322b6a13bc3e521bd07be25b827703de13ec32391dc83df12dc13b864711ae22fc0f748d78c8e235c2fb91e314e1235e39b88d38fb642da13bc64704ee234c0548ad48fab11a480740a98c8e02a23d4c3e3054e191c33d870904a201ac73c87b30f06407c2f083750faa1ea20b1c163096e004c5bf88c99192298a0b1c163023e12dc46b864711c622fc8ee41ef83de2832471c64711c613ec39b87c90fb61d8c81c86970bee2d42471c64709ee1cdc3ed8bf30c8e1ecc3838783054e47cc5b881f10bee094480f90770f52237e035837507c61f5246bc64704ee234c3e4876320722b12469c6c120062b7a464c64b16da07ba45fc4fb13fd14160f8848682c7058c28284f7234622fc07682bb1de117fe27d895684ef13ec5684163860614148d182c509ee232425b850523e613dc18191a3117e0b1408786350a06051c1708a6702c6234c8fa88d71b8a39746f0848f009a40440c1829f00ba027c05982770dca39d40e184850bfe37ac73780c10da1234e27b8101003a021c1c391270d0e40520b1c4b70a0a299c16283032346058c46988d794ce140c057809d01620ad4242860711be238c46b89ba91c747cc2fb82a71c5d237e51288d788da39ca469d1f30a06123c46982d71c6d234e14f82d7206d23261858eeb013e02bc0e18020917f0c0c0b888bf2281058e18191a309ee058c01088bf815e0644775450589ee141245ec5450bc922de2fb85e4849f07c44d7824e912707b4423486587c6444a25bc4b7026a0c0c42e86411d96219425e80f890cb13c409a910509cd2176278813506063ef427484bd23f112de25b813506063e347de83ef097a142a426c41d02e5211e8d4887d10951ff60f887efa13e212a3eac46308591f0607a89348e73151c2fa8719840a162a0b1c4f7004245040e18f130202058c050801d070e0ff4216450586061c648ed447988ae1412238c47108f11cd67ca899f0bc51c5e0f88e1c88130f94204466793d247ac51f465b86f646fa251cb1312ca283407a81f10945180607a912c8b330f941be90c31dde1d7408f8791236a3b2a2a5c1ed057a40aa27ec6472375127e33c91db1d9600b424f44ab9eda0eb224fc0310932077a241c647231d105e1be90c322d615921b2c37d1b29015600d802d082d00860b88f7d02e5005614e800480270054009813500aa00844268a5b0906127c27c84fd0bee16c42e785d5207a29645ab879e866f0d9457d4015802604d402a8649002a008453c885d093e1efc27e86a10b9e28bc32d8a7681df1ce458340158c92004c09a8055002a0084432854b0f7e0cdc27e86a10e2d0056009813500aa00842a587bf066e1a8427c801509fa16c433485cf0cce175430180ef095617dc72b454b8026127e181813509e2120c25e854b090600842788679060604143508135097a142c05380b30142115c775906509d20cd4319866f0ce21754261412781ca043a012c46d1a6d004e009805514cd004e02a801314d6009402a8599002601545298a470bee11a449191f3095e1f52009c02500aa127c0938fd7002617ac1c285d50aee15442a79200824f127c02a830314aa1924093449f804a015424f8599870a3f5c2f5801306061754608857700ca42548f9801489631cd433d449f80aa44ec32480a88927115c1fc4025804a004a232c2a50c2d079e22683f880db17dc6a7402580aa00942d885cf00da1a843df847f2276079c5248a7914d628f41f291af08ce46dc3cf861483cf299c30181e7148e28ec4e08a6f08ca17dc15282051c56439c70841e78bee13ec7fb8f99146901b601285cf0b62015403687bf0cce079c53c8a2f14aa270c8d78649049b0a9c3d241e78562180c0f38a29137a296c51b85f708da0a9c61d8fdc83cf0ac430181e7147628b453889c1095617dc1538e2c83cf0ac430184fb03ce271451f8a31150212ac15385f91c59079e30185f701de12ac73a8ea108da39c2077c64913762894819860080db00942e785b100aa0c0c0368a7914aa19242cc406d88fe0ac430191fb049a289c5218a4d0c9203ba012c055092601b427b8fd70bd6015c012838303ce29e45178a5513862174535864909fa45bc3e487370cf6047c3b187890f421c247ca83e30961079e2498055093e26f452d8a3714a628a423685f7054e13ec0f38618893f124c03685eb09ee015c012837500aa192424f8a71138228ec516846d0bee1ea61539040893f122c3d484ab093e1d5c3b184fb2072005408f84fc8f53192402a884709fa13ec08f902080db01b402a87a914911eee3b184d28f5301b402a8a4300da0154523864900da124c02a8a2709f64772036c055060601b239cc4b312b10d9625c894a80db0d9453c8a5514d61924036436594be093688d8365049a28fa249c05506061a843df8493147a292452a8a6b06ee3b1453c90c30eba1d5c3c88e810ec63af2249c493146a291c5218a4d09f612ac236908c8927297c249911b06cb12ac1b244939f3228fa248c4c31d5109361f2864913650156181849300aa1a843df824d026a13c4241849123b647c42a4c01b1db5124627881350606190416284e908ae0fdc00e84178202) (ReplayFast.packedGroup 6 0x1d5c35e876309a613e47d484630b82186a2ccc5c5002618d43d7865b14ce1f8c2cc871795be0c445c6465b959a27ec52d82a72399166624585988b8b004c27a82c5057617140dc87a913d204d432d871703da15143bb47178e6a297a32dca510e2e27d22e2c013057617143dd89c50cb51ebe34f84bf2029196e52f865b13fe07c442385c1160917162a280130c6a191c3f187af14a221742e289d711c617dc3ee90b690bb294434f89e709f91f8e00987bb8d3e0c0c27a867922e618d432081351f7a13a420e81730a4a40523a9c77f22a91d0e2e086678bee25922ccc6471fa60dec3334055802613d4181805523b5026e04d878d06062d4c3a18b73095a2ccc2cc885c8e870c0c09a91db002613d402a42d583d626f204dc2d501351c0e181812f0979026e5c3809b00261a8c0dc87030c8e13d41818743095a2d4c5058b0f08ee3ea427c8021023e1eec3e4474393be1afe4d98a0e81372e1c00984f516a6026c35f84ad0bee28243a18ad68d7f004c27a830315c2283c15385f714e607c435f869906160bd410f8fdb11791d0e4648fd30ab6259204dc013060604d417b8ecb0616087c14b809b0a023fd41f191291f2d0d9e1888367216d196e2fb869f09ea44dc4f481930a1a116c22f8457086e11dc25f83af07fe143c32d8e6b1ce239a4061835f08de0fa43a187528cb71a7c27a84bf226e27a40c981b70a1a02cc22f82b51c59127e32889f885ab004c27a89db05aa06e44f4849f0cb62d4224fc01313b60b540dc84f513d2127a3d4c01303720c0c27a8020893f127c39ac48b141628e4300893e893f17dc4fa8afb0b82259216ac9db05aa004c5a8849f0cb7196c58642d585aa276a24fc48b09921a7c27a830308ee44dc4f484f9032603e4286811f02b6115c269842d1c321d9a16ac9f109161324009869f09ea282c24f86510c0617dc16a89d913ca12fc89b89e90622064c72f87e30a190b5634f864705aa2c2c56991370622235a24fc9f10916282c2a284c90c9a004c27a8303093e047c097896b0bee1cd455a89e50f5225942ad91be92d71a7c27a84bf08ee44dc4f4866d0a1a056c2d8845712d63652505c37b0b8236524fcc69f097e27de2e9866c93e327c432889f505aa2d3a4f8c0130d3e17dc4fa896513cf16c42e0866d097e2bea4edc9db13be279a4f4c69f097e36724f3cb71136627fa4f1c7950fba46c445e49df860604d417b8315062e026a4edc9d10c8e276c4ef8a0d0622406a4efc9d113b6191c39b87db0bb5276e56f89b313b5026e181809b002604d48ed8ee3004602d41f784ff1fe92746381801309ea0c0c09a80f9036600824cfc37b15f121765b491c5168d1e36181801309ea19e42f891728b8b122c4fa44ad89162d4a16ac5b30bea2592056c47b08e602d2009c01305aa02b46a0910716990b5625682d513a229e216ac5c5015a12b416a89c2895b217405684ad05761c5c3c691928e2f191c38b485d815a02a442e8d408a0b154c86a44ad8a0a12b44cf89d1942a07c474580ac91e307c43d88ee70ef223c24cfc5050b8b267c0564505895a29e425689c305aa12b40548a7a895b02b42e28505095a0c0c27d878d0c8e07c460787b10f9e0c2c773876b05ee0b2408f862509a51716282919301590b562a282d48a0b1414054885c8a0b23a405644ad815a14142568d408a0b02b4181813505ee3b2c2e28505140e267e2a289d08a0b087c28245c5826a087c2e2485da0fa29422e2c30b09e21712256c4ad16911e3625689f48a0b07c427881350c8e0c0c28287b10c461de481f45c58c8e1ecc609879109f2299c83c8f9685ab17148de40ad815a02a40098b80815b02a40568a1723c629ea056c0ad01522822056c99f05aa0aec32086470e2e02a43238a830a8a2174539848b0f1a1f7405642d5933e02a4323830305aa277c5c884fb0e6e1f243ed87632072047c17b830b0d35277e2a2864713be07c433d87b30e2a1e0c15e90670599277e0548a68890f087c4d742d58c8e0c0c09a82f706160b5454181f1090d0b5618181351d96087c17b830b0c8e1cdc86087db07c60b5434d49c58c8e122c4e0c545183926ee152821c936717dc2e18964890f13c409a82bd0606121c607821f09f243f24d7c5f720063c342f2499f815229748f189fc92d70dd421649658c8e1cdc3e4918f0f421e2430b82411179258e8c088bc8da7072c13cc2790da5248e32390ca91e3407c24e82ce91d3191c7cf48df8c8e3a42431cdcd094902a643180a900262d7443180a90026237c50848e59b361e7a46fc6490f623b9c32b8a7490c702a44318a7923c62852464c6470f5241da431c0a9140202a42a28a61057a07c43bbc86305911c0e181802d22ed1afe2a287db0fbe1dfc38187930d7a407c12885e311be18620f7c0691ea5058e15e8fb28153004c0548b7f002602a40f788c881531afc0b180a90c8e1ec4773875b0eee2d4401b895e8eef46ac50640a98c8e1ec40548ee70eed238e15e878c8d7f058c8f986470e6e1f6c34b85f714cd058e0b18013060604d442e864105ee3b2c8ed8023062e0c2c32686a109e23f7c09a86470be21afc64e83ef1fea235e27c8c0e917f047c0b846c98d7e0aca0f7c16310ba18cc3208497060604d48ed802300360bdc18a831706163b2c27886a1004207bc08081a30ce21b242548ff509f2))) (q (q (ReplayFast.packedGroup 6 0x10fc28b4a53853a0832526c0f3094d292e2fb8753109529262008614931b1e3c3ef46458c8a2632517c5450f061e44517855e948f455c2f143e9809622ea070c4151fc9014e02991d701c200ca1f3c5890b0a39220b4c30305ee18b417c80671d2a17bc7754167845e004a05bc16902cd01e61af844100a201840c183e71e2e02dc5f88c3907d230f40908078916717bc15841dd83ba082a429c44d082a023c00e83f686630cf419886928fff1ffc42988b3225a214a520c1350c820bda51fc135147b0c0c17b42e7857e0b9a459c0f5116528ee08a8cba946333542c48d04945f22f40f2821f04d91f762a187db0fba1f7c3bf87810d7a2fd225ac08b0969132e27884ca945b1a8c7d449ff8bde36d223dc4f108f51ebe2f689fe885f19e43d7442d885e1a342164a29855e0ab405a45538aa63b0a513ced50a51289607b8f4c871f01241c74a1d84ea09cc156823c942f13ec34d4a1580c601a421940eb8c6618d407542338606028c05283210465000e05d8002942731240074a0f860e06e47c14a0d9f6e06440cb817294170fec00749ff8aa207cc2bc41e183c208f24fcc18d063927c60bb817313d3036c55349e781620fe400749df806604c48eb424b8442092a4c0ccb1212631c22f2c9810bc9276e5f08bb6933f0afc4cf49d78d2a37e24e8c06500ce3b2a4e2c68b02ed270670b8d6b1be126be7188e430d2a391245dc0691175267e18782e692d72edc5f0800e92cb3dc4273447b826611ea49fc693183205ca478ce231af2091c6fc48e983a608ea471c2211d11237e0cb831c91af00b47c748c9a17205cc0bb80650f5e036c7848049001e22ee1b1803290bb0fec2a783630af9213675a829f1e0d211e63d8c990fc7045465c47bb852e08f23d7c031005a19dc18e8f1101621ea637e800e8f4b192c891412d825a05c40c780ea894313c4250478d9c6a1dde72a86951cad128624b81330942123427444a189e2128427283f702663b0235fc3110d7d1d760f48ede8c4f189c661475783d208623a1c1e918451cd6567830f153d039607286428e2f027c04e831e8d0b1a147284703808a300a313c62719e90aae14482aa8d7f0c4c54846b1a2862d2a342ce530d2a38ca313c21119a9025e04b8ad68bff022c66245c58c963e9a2d4c5ff12b10cde88483368a53012408045258e361f72290c4f522e5037606e80df0c8512f616b866e8833106467a44b589ee14f2250c4f109c5123e3358e3e890f01fc0b9447b892e139220ec5a90f41106610a8cd486cf0aa43d242db862a3cb204bcac5096a24d203ac49507ed015603a8097002613d425486a3037214e4381853f08e611ec181850d026a01540b9862d010e1094802427796a212d44af41f18a4a2d4204bc09700ea07c44fa84b5122d07c613b81f10a8a2d420f8c1f114a109de25a895f124216fc27e41f183e222ea04bc07504ee12a400983030cf2025c1b386870d0a0b6c29089d10c823ef21b3c097002613d4181867906ce2744320862d0996104c34940978942151453482bd012d0b6e00984f5060604d420c80f90c823ef429582da8833004c18184bd036614da1b3c4a9002613d4181853509f21c0c1b3850d16e6029c05984ad091e047c20c4367802613d41818679026a03e432082bb0c5a132c5348693083a05d40768ef084ef09dc03a8a0706ce121c29489f4890f1514009869f09ea0c0c3d789e9226e18d40d984f90a1a02cc190848705e90d9e009869f0952274431a866d0f5e16c429485c484ef01d432383670c4e1494009869f09ea19343d791370c6a13e413b89d1023e299c81087168c4f0d9c313864711e228e432dc4b31241189e009869f060613d43d789e9226e18d40d984f913a21434059832105ea087c2a289ae86cf0d9c32d874315f50d9e32d80130d3e0c0c27a864d08ee1ebc4f491370c6a19440d181b304ee27440ad850d0166115c190842d05ea0dd410f836703e2407c3be87870f121c2445e8e7916f50d9e51485f706cd171644989bc8a4b14944af4599825e1432294c91709662792292c4b31619134e85982c8899704d427444a195d60c4425044a3813e027419044a1943a2a0c7668aea84ef004c27a83030cf203e425e81b304ed07be22c81ee8833237c2694055826a277c02a42e189f241c203ac8e900e909de20c817281370df44cf40758136128c31682bb0c8e004c27a83030cf201d42f886930d46132c250827705c2122c8df837d13822d1a13bca4f1506271c13b8a728997004c351864109ea0c0c09a8fbd09d2140427f852b00d20fdc0b9848f003a027c04844a18c8e2da45ad8545183a17dc323873720ee1f6c2659002883313d4349842520e10b865708a0f23ce3b3203ac62d0576190400984f5060619e403a81b90d461a4c5a982e1170e004c35181b90c8e13d418185450d7e12b435886270eae1dac25080ed218e05c4212811f20923ea2170c303026a213427442db858a0c0c055c135004101d615d8075012e15145c340978c8e2dcc2568c1c80eb0b143168641002613d418181470cf20b8409a8fbd09d2140403483f1021a123c055916f05b6008401a80870a5614942948d810832393c6e08dd51c8201d404b901089471e34009869f060613d416285c50b3206e43d489e9023e0bbc09a835305422d4453384a309162c341bd90c30eba) (ReplayFast.packedGroup 6 0x1a244e243eb86ba0faa40fc0c704aa408a405c481101612142f78ec88d57076435582728e5f0a34397476f819a114c3b7480b890213cc24245a3819e202a073c0e701d2168a407c3fd07ee13bc27245a38b3e168c321480b85263ce23f5c3b11e391f960ef823c8f7b1674104476f87aa1dba397c25305650aae22282aa81cb038c07246cb82fe09f436546e5882229aa2c9c72105cd16362c9858c829305244b646d186222a32305c3110626272224fcc6d022e3222220cacf132a03dc5194419883211044b880f512dd110607880f31379106648a88fb01ee24421cdc35b07350f166878cd50426330a186c90b134203d44c142e598c2316410a8c54856b106468741ff8426333a0c1ccab042632b2081cc6f020631fa094c0e70279040e10a8c6a81fb2b0c08180fd1982040e56182170426334a07ec2151979035e078872e81530c3c74e40a5878a15da037c4690a39007e2e588d900de029c01583ad014e00ac0378ec300de029c00f806900c600ac013801700ce00a403285b1014a1a847ff81830f7a03f476591d707963e2c080863f066a0ccc216816d115204a43f581f70af61102052c0a5061a223c05180990386005c013810100c601940b687eb015221e415f885f101e06a442182e51b2502a605180990386018c0328017004e04040b687eb1de2215a052c651061a029c015806700ca029457e80a905f618fc6f991388153028c04c806900c6009c00b8065105220bc41d80a9107e0704081880b106606a407b88431b3e17846cc40a580de16c40328017047e0294051801f013200ac15a80d70642475a06bc23f014e00ac00b80290d1e1a2c3de8f8b1f8e07fc06b444191de207a186c06f014e00ac46c8ec3093e0eb217ec64720ed08962f78e98844718d431f85a483070c1417f88368253018c00b8067005209ac09481fc80af17ac02b8385142901be2d88a7d00de40d4037806700ca16c40c19051163e0bec199860b0c6a3f8c47a4183a08e01ba094c06300ce17b459e406f825201bc46880a7014a028c031806700ca16c419090d31d6a182c31a8af711ea2cdc7f183351b9608544108c591942052c657412980de029401485b107da0294051806700ca2ce486940d780c6019c03ccb1500f2314c1208c5880f3090c1228cc080df2344034806300b2019c03285b1165222643f288f9113e0bf4436904b110e2c4c1868ca519d6317468b8cf7191e088c1108225017611041af818301ae01e436886a907ca1b94037812890db0294033806505f22bfc3478b4285fb234444f80a500ce00a403285b111ea082458888f3110e0bf417c886d0c7e1a3c2bc81e51fa923ce589830d0b0e335a44cc8d1165216c44798b470c1622625a3c0a50052153432891c296232f042c38bb091e723445aa88f30c170294053860b005208245a38b1091e70294053860b11e617dc1888d1e96ab029c052860722b52c4e033806519da2c4c6534b478b0e2cda5a1c39f21152ca60318067165220dc2f6830504e129f604c801f0146029c0528a7d0c0e109a59ec30104e12ce631a90e095ff109c033806505fa30248e8481f80c601940b680691b5236e42ad881f1a9123be031901d00d2018c216806711dd2abe27684e891df36ac6d88d4b155e36ea468c8ef15fe234459bc0a5014e18240528029041201a466e8067166e33942c188f28d671acc64448d18b0e234259bccd10bc23392477c8ef0b62194405380a51be6423a59ac0a70146142a594c06700ca2c5a58fc06700ca0c0417c4b1785fe0be2477c5c311dd2c5662b8cbf048e339a589c2e31a292bfe052802907da336c00b8afe962334cc2c28cda95ff084c0fe8cc695fb029c052860695ef019c67680691a5634cc2f088f922b623ca57ac5eb1cf92bce85782cc95e300c401782c695db17ac2bb432d84e609d41968c0695d710d4218837507c6417a574c30115d208c42604ae9806604ec8eb4ae784e62b96063808e95c32b8452e4ae388da28e2570c37d149d29fe62886230ac129d653f81eb138d270e53a81eb13852b7e0258ed9072128460f681e91421103e20790630ac92b7631182c895b7193416e8bb894e310540648a7095b306e429c43dd87ba0f7c56c84211f11261e4d280f5130d2b6606483de95ab248448280f712951d5e0c68b9e8eab24c43ab470b8eaa1c2a524c5f51492416a517c2a1145d2b4e0ec85ae95a307ac425448f891e3982566cac90b5d2b2e11882fa95930a6c0024ac78bda15e2561cce319992b06341867f04da25aa55fc04d00a2324a0d7c513035d2af6346868f02e5008e01880290046006c18184c0827f13b427a813e95731a343488270956f010c7ec414f8f520d8c007414d88be3cd20a4c14f029a0522559c5eb0afd053e0a78148951b0c4c5464aaf848a10144f64299853208f2360cdb70f22178c7f5861d0d812a0e22783aa829335840a48d54829b05346e4483d8b9620f2540c1e903d629fa41ec5c30b762e6a40fc81f107a09144214a7d9bda02d253dcc8b023233ea53ccccb0232321253bcebb1f0929ce1838172846b077c11a4a71889a1202537c141175529b604e80b1090129ae226905c94b706740884a5580be01746a949938bda15da14ac54d0b9e15e20ecc1d9052a0fb249ac45506d20eb2225c44b035606a4482444b926a069c4c9443f8896)) (q (ReplayFast.packedGroup 6 0x2cf44ed423b86220c4c54241df83be08ea45ec77d0f1222f20dec0a1016206f2203c045200110167c083508807150c5594401880a101c20184011af5101e71e84071af910166bf8e4d080a38fa61dcd110c2233d261ac2dd10f127e64fc817498470c745394a2f861228ba0a2c14504d92dee57889bc8147028c05780b1032e06445fa8c23084a2af23ffc7ff16f52d9e3ff8b66879b1ffc1e64b618ffe2d8259ec7ff167923463ff88d0913f1ffc44f49838ffe260a611c7ff1f5d14163ff850487d31ffc1f445a38ffe168a419c7ff10652ba63ff8ae8983b1ffc7da44c18ffe1302514c7ff1451277e3ff89de91771ffc45d42db8ffe0b6a056c7ff015911c63ff847098331ffc8b74c138ffe475a57ac7ff15e930463ff9056980f1ffc60342838ffe0a0a607c7ff1f2130363ff8eb2816b1ffc05a447d8ffe11f2019c7ff00651e2e3c9878a98130df449d4c03965201525fcc7ff145a168c5f14bf58ffe02c45368fae8c8b16fc3224b958bde460a3bcc5c311250496092884a8abf1de4310855e945f17bc04582728d531af45178616824b2e543c34123824604943544b1b860a0d5a581c4cd1bb129061818a410995026e581809b16352fce1818fca8f671ecc43e45c98b9221f25f8c7ff21fe3ef41188b7a93f327e40bb4bed81964452116c0cf04590396072810c97cf0b745f1c6a3060e2fb25f0ccb11a1a144c6844bc1840a16ec8664bb998d231ac1088c6e9763429c64c4a7ba192321a53cc6b714f604648628a788307060c65d43f589920fd25d0c309011617bc13a49a9861217b429049238ca219c2243c543124509be0da848684470124137412189f604844d440158c7e18d431d86410b5600541114ad9852e2b62549c46d08d22a4a5cfcdf50cd637da508c38515d9270e2a881d10af1052e50889c28007052c0014b9da3e629825cdc4ed09312e5e00387a8972b1c241254b918b8643625c7c007001d2e361208d6686b70ec41ad4b8b80b601846ac46c18bee1b0217ac30105e90d6e1ad8b8980a211245f14b7b892e1254019488f8bde223a557caaf0a190fde1b1838507ed2dce7b380b3143d1fae02181fc8453072c14082288e7b192c07b90b480ef1fac39e80768253065c177812894fb0bfc17a43e79cb60f9c7034a6b82da05dc27888de943f033c2424931926208724c3c19908ae3bcc01786fc92ab18d431f85a6925b022c2f791269257170c535432b94fa0caa48fc5d12115243e08c8c62863f0a7c18f472d8bee371a1e6c7af0e5902961e680a491fb287c47e891e8fdf1fbc4c380f301e229723f7c955121e03dc49547cd857e07b43f740bb81761f3247ec92d131203d447e492d81ee03c44964ad98c6a18b431d86410fc923ce1838f7a90a7032442944a1805a12823f1c6790fc501562ac805480070614001462b8c5623ca4edc6a315b11fae21d87ea8e8b1d144ed488380c6220a070c44d01c12dc622c8c44802f00ac00b4a5580b629525b5c62f0c6e180c2d5845d0cee3b3c79a800e943b3bcc06d868302821a0485c8065005e1ea4141817705222e824efc30313bd23261828a1c8943006425047e38d062322155c04f055508ce08b87e2802f005c119407d80fa44c21d2ca23074a10c25b3c2ff23ad2ae60fc81fd03a62ae25b1c0c51f112d860cb8c9c91e718c431f863711e52d7e27985eb08ee0e142154b5b853608325acc01316af17bc74a4aad8ca2456c83f8aad2115034603f80d0865f184419743df87c23a9c1ef4b558ba63ffa5a3c54d20fe3d742d247dd8bf21f743f04b43a2f20ff259ec6a309ea0c1c7918878966f13d477648bf81da22fa454c64911512b6627a8ad8965317bc7d847198a861c6258ac64f2155090e70f8d83048638a2589c5f70bf22e72588c4ef0bd60fc41c1843295ff114c242458b8a8e17f42c54afd80e23a1c12848e58aaa08f23a9c5f70ea641ca19bc8e50c2903be19b80ef16952bde02f8f3095c7032c0e14add95e23db2567c5f9224226342c54ac38b761ce2559c1ed232e1fd2546c6491f7129f677c82d294d707b43c147b38f461e0438c47838c961ecc33d87830e2a2b742af439b80a20e6a52cc63322e128d62fb906a93930a7c0cf89c9146a067c14f845f146f143409a8322946b05cc5398c64939313c427a8eac932303c407a899089a70afc26945978b2e294a4e2c38515650fae22283ea872301248bc839080d701ac12189c0937b3db476149a1803630d24c1c02d00622c0457a8390924f28d41be8a36861b0c344c180f301ee249a4c1c95101e229624b7cc0d20e525b63518fde8887110c8094915816240ba020c173008205c247dc047008605d247cc041233123d6020808e91e73db41d448ef95c629822b0c1ed0ac20b3a35bccab195e0844656439b8736112435b41fb805a00640fd48d98bf2413487448d19f6a15ea43ec4690c2907fe69f81ff19c9133e2a685d1099d158643e8560915303cc7dc4415889a10541fc489f80d2115c81348998d0e1a3c1a7488f88ee3aaa443cd0b191a045c63848798d460c1c7e0486d8bde120242fd0971961215e124890d0591210e2f6857c907f0c240988ecb04b205b241dc37507c612d2194c311065105760d8815d022203aa41bc5ef002517fe2f785fe90670a7c814482f81fe260220dc41b23d920a618383529043) (ReplayFast.packedGroup 6 0x3bfc2bb45178a2e3fb43f04021885e0082523c4f70bd624fa4dbc4f7136d22c6324864b14ad1ab600f85f70d5a185c45882a10bde36c20abcee902ad0b560f682d490771d4c41d8a469b6f17dc425444b8896147268fcd1f08fd24460f581ed122103960728ee5021936d683d83fa92df1a1c34783568d330dec52144338bee1a642e0896e874b288c1d2843299e7191c6794db180ce018c1384dab8462008a447c089070e223a6d4c06500ce018c55e82728907120c533408789ee021c89a4da181160c2427b8ffd1b2a05ca6cfc4f7010e44ba6cec6f30c4d366e0988eca99e71ec483a8cf29b33461418e441f883e10843f18c9c9b2f3b0c768845b1459365606d85289b2745e429491269b03309c2d18f510bfd0d2605a8471069135fe018913c85cf3d3445f82e69afb065408682c51479099e13389f08dff03648678170826f066409b42298dfe08a24a2d0ef0c2d08461088ed6927b251449e47198b6a1c6250dc6771d3e003c50987451e8e3cf229fc67d0d0219dc281853f08ee079c00784751435048e02e812298b3007462c439b876a0e6a051c68701452fe64028bf891fb051c47e4d7b82ee036c46f4d79854a2bf2055c4f101552cee79b8abc8647027c191835284a30a941284b2196422cea6b5c2050619359e14f83529ac30c1c5b247b786121eda65cccb90a7d356600783331775355632785790c6e1a4a42ec85d001d308e0dc84f51982308a6a7c3890702277a6a5c5d10211352614490d69a8f1a4413a4d4188c63c0269ac9db07aa28b2678c6a318c524b67b384e10bfd22f6154892c909722f442545579d76155a5a0d0e710510ae602182b8934f0f943c5492d854a27822e4c5c913391e2e82d878b158511f623e853e8b93122c4d3406f8b9201ba3d5c5470bea1eaa47cc4f71259026e5a0809a91eb23d447c80a119e1336e08a8c909277336c49d4d15a2f60c642724c09816608224a0c94118fd250e68e8d13076a345249ec93d1812250a695cd131a360ecc68a41c18382457a68fd18b0865345e059918699f317dc8a346a98b661aa25b2c67721092a1e1898311150d2b9e573826c968333e45b2837706f62d0267cc37906f62c9a51dce77147533de286853695770c4455d4c638cee318a679c6471d7d33c61d683d899a717e43eb4b6d962641a211bc23709c92d765ae89350b662db25aec9350b662dd259dcb5d06ee2cea590c37906f62c820a7c6810cee19fc007814f19a50c8e04e832299bf337c6704ced83722eb46738679167a2edc6058f3299cf05ec0be8bab04022ea229cc53f0a72033c228848095f30a3c00243c380e209421e0cce715f20f041e18d2299d708144854ce795f2349c1de8d388147067c0514b19a1b6344257ccd251a6e0efc69e4a3b95f211a458c49419476326a49dc93b08d2250266dc46d08ce2522491c6a11245336666d83b319b1161e67385850b0e392a673ce030b06382266fccdf077a3362672c2070de60d4a671cce12146332a66ec281051233ca66bce371b860b447024cd3886a0fe20dfc09f015e06fa605c29f1815334669a8cf10bc234fa65cc4510a71300e0678f7e97ef2f1c5df83b1178527ee6848d0f077e340a19bc5f7066d25d62e78ffe91532d448998b788abf19240f587b10abe22a243ed15319711ede33b84f11629186e099803286c72e8482c8bfd0bfe074c033804b06c60fa44ef847b22f9078e3d781f30462166c0f144a592ea03dc4fd443f8626448213fc621094906b6234887d00de43cc30d843f04fe06040d646599822210a04bc5cb1a8219643db8e81012d2fd62ba8bfc93b30a944ec44a197422fb451740ab894202aa4c8c27322fe09d247fc8ff132224ca5f9cbfd117617fa4f7c46d13dd2fc62fc8e56826f02bc5fa412d821e0444071812c804f009c09b4be99ebe2fc24c1c4f7180509be182826e805300a44c141af818206ba57acaed15e92cde3518b36971713c45f944a1805e12823f1c6810fc52bb62a78aec963f01745c54ad985da2b620b2c16501fd2ba60bd8bf702fa08045f449d38d0619fc13a89d304e505760b2815c897b1a7c25e4aad8b9e2ab23eec5c30fb920fe162883e80d70a8403549838036260a365c0bf0d9506be0c081ae80a746940294655963e2ba213bc01d0112012489340978caa09dc2ed8096928b0dec1bc8944998f02048634cc1837213d450780db14e532fe1898a208a4b14947f54cbd8d0e1a2c13642b984be0ae20c7c1111e52063c1a84caf8c1e38ea49cc3111271329e6f38d611bc601dc6f249558c8218d4002895498272db45ba462d8512072c260c5e115ed04de180802f00321304609822f026e02d200ac62d002924d65b784fb16ed0f8649a83da8127024c1f04ca5819209c2650c30916292bb61c18aec808f010c023817686c3153483f83611639327627a86a31db932262f68ec8968f422c3468687021214fc5a3853a879b17b41e64b47a1ee2d1a57fd00d15fd0f7e05083de98df007c2d88c11183a15da636c09f011d0c7e0cb831e8383028405881c087c3414c1f04c6587ca469a631c4ed0d253176115874498b30fec1c38089224d154e21385a708b6154a62bc26d0fd609c2628c44f1379218e24588631e99312658284fb160d311e1848c3d811613dc0b94b3d8d4606e44144ab38bee1aa2542c1b9100a))))) (q (q (q (ReplayFast.packedGroup 6 0x78400c88c90afe35544ef833d1b410cc60348099014e201411c41e195da0c246e081e11ffa036c61e41e189ee193c2f681b103c24164156834306960d145148d810c5e18dc5e68bcf142619bc22a85a508ed07860d881b501162bb46e08cc103ea1ebc27b85ed04a60784059823907fa1ffc0998de0847317fc25a838509090786327823903c20cc44ef46478c92447a2f2c5ef08e2367c5f9456389f647da1b3c4710bfd0b4e0d382d282af03c443a81a702ad0c8e166919b0e26158c13fc75f04fd094632b81e90e221c1c12842678a720d9c1918480808f193c2be867f0c850086872804704ce00840fe426784ce07e2292ca4f03d227ca28ec6471161136e0d3851c88ef172c589445f981a018c4e444518992140a155c5a308be14ea14ec7e11689091e6ff8e29048e360a11dc1b50169042e02381f680230044085420782563e920b7c4db0a05042e5408a18802307b453a40039776004400e86770cf200bc018810b02de180c5b58c0b0532309c8068595177a003c5da8ef303de2f0c45d8bab05262efc5fb8bb7076629c45e48ba50ede000c5d6416f8216004400e86770c6e18bc0178031040e08ac5448ecf11763c9c2d78bf7177e0ed40b7420782162ecc5e78289009e004433c8031176e081c0078bc506361eec19a8445176a2b045d68e8f0396178477e8ce7047e2bda103cbcf0cee18dc317801d005e00c41f18ecf11763c9c2d78bf7177e183c0b7c3b3179a1f4c5e4410b8022007433b802f0062254c10386f307da2ed45db8c1f177a003c05780b3053a3c3c1f18ecf11763bcc1fc8bcf1e4e2fdc5df8bab07fe01442248a71030a42c45d240118d0619dc33e867906b200bc01884510216254c1058597040e1bcc1f6859d176a00442c08bcf176e2e3c5de80af1786017c3088f0f04763bcc5e38b8919ca2eac74f8c4082171a0c33b867d0cf200bc5d9810b1816309c8068bbd001e07bc11d829306a605bc7b4410b97662eec33b86370c5e19e40178031179e436c2d7839506d23c9c007822b06361eec46f833502162edc5da8bdf0555114631b862f179a11445b58bcf0b4e436a228c20707da2edc14e860f179d0f5e3288672873f08bc1188fd7015a2fca1b3c1b909ea1a7c59b89db0a7211445368f5910520b6c09a80c914e50d8659e81b90a710bae3288dcc85a712bc23b42cb8a9a173c3288b1d073e02cc14e8ec322b50afe3868759059501b60368a38843316ec0edc2a5040a1d5432b406d87ae086429289e500da2c3400981da80db13d41b08ab503722794350830700da2c2c2fc82d31612192c5868547057e2a543df8aef18ca2c1484480ed0e150afe15f8367117e0baa292c21907ae01b458585f905a62c2429289a90c062f3a292c361156a086435082d316120f5c3db8b0500da2c2c2fc864f160e3124281852515de3e6458645258d4208943018c4a87af2bec4cb806d161603dc3858b0c85970b2c31291c686cf08842f28f4c81af069406b4361961a01b458585f50c9616ec1b342d383da01b4585824b840a3fca036c06d161224ac51c41db952a0a94125406d80da279406a8a3880db01b42e7821880db17b42a6806d158e15dc3d781e514721f0c587865113960d82073c1ed1a860f5c382406d8e862ad45868a3901ce01b415289e503b6224c58441db83b6086641c8b0e83b717b42a686a10ca2456c2e78d1d1ec219b42d3839f01663e2a036c0e7161a28e40ed85f700da185c58787a10ca21dfc8a68b090a9a1d920edc0e70e862ad451c820303b20af458685f700da0b4c30b8b0f06160c4c3d087a3152a1dfc38686f714fa453432b82190c7e2c244f281e51a39039e3a18ab5161a28e445185b10b96170c5878b090c9a1a84328854d22b619b42d382bd040607642fb8bcf05a60c2c1898a9505fe2c5c53e80e703b62554672809f016621447618f8b162a007477e88d085a714941694743855228e432591d280db172c036424b83d2092c48687429927128c79d49dd8552277263bc3b718ee045c64949dd854a27726f2c1f503e600ca6e4c0c5234115ae2b590e490531a844144cf789da33da69ec68b0d0e0ac45ec8c0704e534762e78ac68863018c03484309947341c68684cd194523a600988e8996b32cc1da8cb49a33192c2fb86c10e6e1f243ed8f150d3a13344cf4c8383d2205a354c5f50d51319e351890e96f72dec761490f8c9e3792385cac30e1621a2423c595204908ce423890f0466046c641490f921e319a689c311126d29e653c8ce298a3347468c83bf1a2526f64de8c511b91276615489d89a370ac47b380cf1bd9323e0598f549917346c6398117191d06360bb818d02e92b8e57180af174508560818c9b1a7a045c6458215190d34f6670821519f5326e69e8117193537b6059886c9bd70764873826a9bcf0a4417a4de58bd63a126f1ceb71c8d27be23389ee9bc313c411b4dd988be3c6a6eac5f9061920f602782808baf175c41e8bcc9b9b173c3374dc988b614ea6e2cf6720b10a060e5828115ed2fb61398bed04e9370e2f689909b831ebc01981f515e915462f6855103e615f23f8c4fb1dee1fc25afc67709de2e5223bc4771fa106360c68ae28eeb13e43ba44779dea1fc21f0cd4508ee2d7c1c283e09b7f151c8214dbb89f241b26dcc5bb0bf236c6819846494af13ec28b462b8c56) (q (ReplayFast.packedGroup 6 0x2aaa13dc64f1911094e17f822f062a0be211cc4f322e508de5188d10845b17b4025cf61052a2ab40258c2e84573d84114c3c7155907be1e48efe836f07ac4df4011802219140db41e1923607a449241b793ba0ac416f8cf480230ac445e81f900220b646fa419d8f06120a0c9c0971179064667f8d3f042e333a0c3c68f0d0e10144b7418585e21eea0bdc42510da3f620bcc73b0dad053e8a58956824b1b6c08e40df9386272a066c94d0352240a061c54501162bac231883a817f193c4db40bb854a2362041c2a503d6170c09240678d42175461f404f8aa21ebc2ea8b00808f169c2d5845d188900ee32884c480730c3c68c40078c6e015c2f6800715da2b1c2bb8385007226142108bb7178e184c5e640398cee18dc3178bcd00720f8c767841107fa3c9c5e384590772169486d8bce8073317400740078d0219dc33c805707fe17b411f8007221e00e40f982530aea09643dd82990a7a10d414383e31d9e118c7938bd5177e29bc5db8ba5179e112401d8a8f017500e633c8007221e015c0a081430d0619dc31d86370c5e18e41ff85ed047e011c1c2838314de2ebc5d9804f00ce09d45d2822b007210448b48797178e2f3c0c38d4880cf19e48878bb3009e019c33b83ff0836020c2108255001e2f145e38bb70872030c13d8611179e0e9c6068bc317960d7c22181871885001e31b89ff0d0619dc02b85ed000e09cc80586cd083608aa003c6830d0219dc31b862f00ae17b42ba8a15019a001c138853d086a1c7c767844d019e2f3c5e180b5045a29bc5da8291176616bc5de858905c62ac2003c5750cee015c1ff823f130a02fc06f87411d3e003c5df8a6f176a2f145e58f41000e0d742218bcf17661d1c2f0822881bf02fc0418057130a17b43408575142a08fc21580df02f219dc7678bd507c629bc5da8bb7178e3c9c3ce8bb3179e10ec0e5845910662ef4171818504f1037e02b814e817f041c02b89850bda0334041823f017e037c33b86810aea10ac76783e3029e05e45ea8bb714de2ed45de8bc71eca3c9c5d982e308761b4a0bccc21179d053e4c28f7681bf19dc340857508563b3c4c281410286037c5e780070b42053c6198c37180a2ba46188c170b1203041ad414f982a2f3a083cce71759037e33b829f03dd02fe4c28741001e29bc5da8bb7175a2f147a0817b017e2f3c00385e1088a20f45d940cd8bda1a042ba8a1500ae05040a1867707fe02bc04e80b102f2033401791270f520ff44c2819f1ec606442158f41177e2ed45db8bad17522f2c5e28bcf172e16841f580bf009a1b8c62140cd8bda1a042ba8a1503e6015c341823f1bca03344c280df0326053c1a980031a8a41a42fb8106832705e4058809d015e18dc31c874106e6003c5e28bb5176e2eb43de819f1ec63d047bc80bf179e21fc3168bb2829f15d44c280df016202740578681142a05040a1867908560f8c1b4814f032606747b18a6f176a2edc5de8bcb178e2eb41938a8a833b05040c98679063606820c9c6770a05053e05786810cf20ffc287853b033a0c647938bb7177a2afc5fb8bc7175a3d9421d86cb0ea1037e1ac86770322003c1b484150326064400783e3183e3c9c5378bb717962fdc5e3879d0d5d033605785750d061a0402b83ff0bda09c429e84350e3e0f8c5e78ba51e4e2efc5378bb500a2112401d82850f962eb47518bba80af193c184808b01be015c7fe8c3d01b603345ab82250f6e291c46f842f015e02c40a7823d1b89033602b8ffd061230f406d80cd154e28ba066c0cd0cfa015c7fe8309187a036c032808b0c9e06dc6f28383162212d483d82f322ce32520dbc0571ffa0c2461e80db00ca037c5d081b71fae30744218383006608c40f041b797420a341848057187a033433e80df0c9e04d449687e4819b015c7fe8309187a036c03280df0c6227fc06681b715ea210c32e8383006608c479b80970d7e0b6468041e197b20c720dbc0cd00ae3ff41848c3d01b601940458de507062c4425a81b722ce0c720dbc0571ffa0c2461e80db00ca3794576865d01162c4406680df025e0e7c35240cd8c6227fc31a80571ffa0c2461e80db00ca037c0458a2f20b207cc6f28bd917e62c447b38de70639015e04584f7061217b43278057019a00c4017801d16222fcc293867903c1033602b808b061217b432780cd08e6149c7a787a8819b022c2f68cc500ae405c27b8431019a115c05981b301be323c1908362819b06dc0d983090bda193c7c38b650a5611ec5f48de50659015e06f86c7019a13dc04583090c9e015c3528b59044a1edc37e8fd7005e078608089f880af037c36380cd06622bb402b40cd8bfe033411c405789ee015c11b80df0d8e07841fe433181be17548af8bf5094108de06f8de50941078606f86c7069a11ea06fc08b09ee0c2419881e1069607d40f98575096a2ff42268657036a06c451480b520b208bc30d817501be00bc08040df861213dc0458331069607d40f981e10aea12d45fe844d0cae06c45149059036a02d4117861b02ea06e401988f901be08da30dcd991622186a32bc34b06123ff44f48c3c88ef19e48b38ef2869713dc0458ba106963ff41848c3d01b6022c27b85ed1b42364c2a881351b850d2e18485ed0c9e0d0c31c862f0c6e18ec4e9842f008e00b4294817483c30cc404584f7061217b43d78aed1b82) (ReplayFast.packedGroup 6 0x12d419987a881cf00940dc864d166e107c35084f71972276c1218307025a198c036867f0bde17ac14f8425082617640cc8a0f1982143426e813502022dec0ef801b19ca0b1c339858d01ce0ccc69582d117621acc0f841199242245c4ad84fd12bd039e036867303f2338c53c8cc90b2e07c42f080e6804b0c1c3508119004a13d40dc89db166e32e48b98539053e1204414809f053100962d880bb02b6173c23f806d0d4219340af8d6101de0e34123802516423492123c921128e256c4ab83851295057e183847f00da1a34096815f1242256c49d895f03da292a0afc02514c22dd4595837908ce34dc64b81170809009625c802482b711fc036895d165e2ddc23382c0817716040ad806d017608640af85d884330c1c350864d0cda18bc11281db08fe13d40dc88051972099a0edc3bb1dfe0f020afc0bb02b6160432680570bda046464e80ef009e082c1028ce08177056c05d8581060e1a842fe82190c6618e4093866d0bb202fc0ed84f5037245cc29c815f0ae629e20edc2190c720c1c350815b0b0218cc33685d9017e01b405d85fd08fe076c50089ef0581076e2de81da8433056c12180bb0bfa091c10c806d0b7a160432689f5040a12cc07a8bc91b7a36b433181dc848f056c0368243017617f42de8581060e1a840768247057a081406c8af303da280c1b080bf179212cc4fa43618d421abc27a83608d5f01b44f68467140211fc160c4b91a6d091e0f482cf0e221be44dd415f96b62d020adc0bb0582056c2ea82190b15056e16080bb0d4219b431a85fd048e08642dd8bc106160c4c4e78a3d025e35f40ad815f1281162e2a58a02848f090c16085810d5e162c123834501fa294c10786ca8d5f090c05d85fd0b021abc1a286df042a294c10790e30d97064403c814e8d5f05b40ca82328bfb086448b4247858216042c585fd0b020b040e68533048d17f607e8b5b1051162e46b8aa68a8709d459d826a873f12bc23487f0858302ec16085b10baa086c1cf854716fd0e7e05d85f90d4219345e0821b06262a8c5ab8b2d07920e7a10dc2050a8607b43fa87870df6086a1cfc4a116e90b062c08603048f16ec2fc8d3e829f17f45034119860e090c33b86810006120c5e483fb025a0cd45e282c1029d02ee05d86a10cda18d410285810b7617e45e0830b0626288453e8a3d147e083c0978e151eae276c5ce8e12817708142c085b10176083c64f8b5b14fa32fc86640bb848608142c082470baa298c05d8679023232fc60d40bb8b6202ec4df86a10c9a089452285f90b620e7c1be8a50848f248418386a10bb201b45d980bf148a119c12385710ce62a0c66f4247860e14842c5847f1c19090e123824312461a848278517041631c418389a0883b1074232467399b233822cbcd29076634ca252c3a9075600c46044405857a10121f3c93518f9091e123824322590f0e15283c2848f248c53242438486248c5a789230486299407a895c8487090c1f386a10ce218d47548923028e413c2cb820f16b6438c10590e70a2e29f400d8189060a39fc25285fd1c76091c32bc313139912965338749094a0c4c478424387ce1a844918ea90cae413c2cb820f16b6082c8738517003606241828e7f12e2268c2fe82428caf1a8449183070c9f413c28bcb5b21ce0d3a1f3c3e7150a145c07b80f51209145e1f38a8512fe126e079892087cf1a841f382051d5216c42fc849b0baa298c2a187dd159e33541cf84f90b2e12743bb449b8d4217e453086491d5216c433886310c6a18cc491864d11de47d4752851723e6126c6d889be89372d7c23f804f041638321f3c3e701de1a84754820519aa165c5f843e781ea1a8475485b10c9e121c24d83e68c9f1a8475485d512b5039e48b892101ce256a322c5f71c8918b60f48a028c5314b413d45bf8b7e2e12282cbb9213a045c53d40a7814e14146ec415982b203fa30dd091077e336c63a40cd819a24ca0b0c3090d1a0582309c2bd17a221a22b0c65113ed09fe1bd80f703da0b3c2b0827f0e2517fe116850e8b5b035449045a18efe07b453f458b897212cc5a54587929e0ebc1bc837b127a26640788a4284231ec438d821123a5159627a8ca08aab18c45084551996a32ea29ec68717da208208ccf1f023111de33b847681bf165c06f42d381e60b4a293d0e31bd5078e16181e28a1f153468e44e1861236a212ec629028219fc34186810cfa10bc085825f127e065c33b8c0103fa09744f344b599da2f8a250c5bb0f65078e2aa81e28213173c08444838cee000c505422d8b9e0b2c576822d1df9001e33e800688e7192c3d881e92289084615e821123a9046633c884d1e49036619a8b5b195a338408d811918d6036464344498c063852222c12b0221110e1c08fc6887747244694439991e3d6a218c2a503d224c46a644058b8607b48cf856487ff33d43358cfc87fb03d45a543eb91fe25e21f3c5f9073d02a615480a887932cdc4ed84630ee90e9e2798b28873f1c647f885ac870b171c0f6841686ef1b7c794835286e742a41b1c37700d90d7e1098c5484bb09740038b1486bb153c2be435b93ae37f21a5c317210d0cc62c383e6865b47044c6858a83c324440f04319860209d465e8089046200ca061c5f709ee17bc061412d8e56049c09642df877e31d214fc173008205ee064817a8533067c51b428789c2))) (q (q (ReplayFast.packedGroup 6 0x64639090fa82c71d8438a816282af064440086a10c9a22946b081bf1032016c0ab8854837f017402d8a6121ea20720c8c06100be21ac47b8191110a43ec7f48722832323dc09e8825060e23ac009813500ba018402d805f0bee053c89588af0616022c52082f916e235720a7c06100b6017c7df8f9c827b21ac463805d00b6216a08dc08b1a3e2ff208cc6031631040e067847f0bde347a073d091196d00ce0198c1915950366514896e8187009416e40bb83a21faa05bc2db05ed0296630835f18a502560ff90e70321024e635821318d101e620c81eb129d01c60ec90e704d9013e07f8aa711ae43940038224808b09a405b403d837e0832012c03d0d42194433685d3009e0864022806d0b6200940388905133a03d40f8407180da01c413f894a80e307b40788cf2809f0864022803d0d42194433685cf004a256c4d580f10d42194433685cf12b6174c0368c7b09662d32022c02501fe011401e86a10ca219b42e9806d14a2196c63d4045804a25fc0528920807b013c022820521c601c408d803d012901c60278025007a011410290e30f6a31aa027c03d004a024c4d68a6512ba2cbc5be80f1057a039c5a74045804a03fc1218025008a024c01e809500f20d141a0804f12fe291403880a581e62942038c97f189a01c409e89be809f090c0128045012600f4027809500f20cd40528341068a152c4d58b2d01e2081443a8c4d0e2201c43c78a030a4e09d45ed868d023102964d68a65165e2df407881ed189a36446d3807105a228142938da280f30094022803d012a08cc027cf29032a1cac08786df005a0064017820b16ce313c4c5897f135a26ac10281ed062637ba01ec03d0d4217543368631009e2b1c2bc868f00f20444095837680f300f435085d50cda18c4027860304862b1c061802501fe01140528345017606441078079029e2812052c03d0d4217543368631009e2b1c061802501fe08ca027c243009e030c46b810f21c6009401e80ff0baa024c02280a5068a08ca061c9210bfa2572052c0ff02060b9410a8419120a01c44a3404f804a013c49089050bf6252a027c24321c6009401e80ff0baa013c1a286df0429013e01e86a10baa19b431885ed0aee0e041ba81f50126013c18290e30c66009407f82331e5206540888a5b00a602bc058860907ee13ac052830d1baa16ec1028e14814b31ac1028a65169e2dbc4318aa4812700f435080930baa15543364093804a02943da90e5021e086c12180a503f22d7c2f78305007a00943da81e5008a024c1a2827103a607f44478ec701b23ac40e283e6814b090c022802501860c142f78b5f04ea0d1405281950e56313c4bf89ad1356172424340c3808a024c061844503b9030e0228093012a029439586df0185029602281dd0127083c87190e70a4e01e4502858b137d011601e80250d42024c022820f0416438c10690e70036027c04787c70119024e2ea866d07ba18c450880930bda2b1c05283df23410116012804503ca1ed40fc90e51afe261402181fd021e07540eb81df1b92086e119809483bf090c08780250c9a2d7c24c8095042a198c06c8ba70c8502564ae895b0b6a086a022c03d004a011404a81dd804a090c07f80bb124224144ae895b129608140f680f71b4502ee119834501750256350864d1e52043c0888019005e0274058808d075a1ea418285ef172a0ddc131842307b1011601286a1008a043c1138019060a0252022c02503ba2d8c0228ae501fa29e412041dd848600f401281dd03be0d146718505048203f20efc1dd03be08cc74b82418b62086a113c10f06ee0064572421b9242257410d895a83bf00bc00e810f15ca08cc56a8bb883bb1f4447a41c5840a31aa09ecbb9041e082c10685270d9a006c6364117841e327c5ad8a7c81df0c4c5e040d9861a092c4a740c381861ada01ec03d1242036443487110f1e03bc03685bd0e72257a06cc03d004a2b52069c313125d00f603680ef0b7a00940ef820501da01b4121864d01b2046c1078c9f0416438c10690e7094a29f40168031038a027c05780b3027a043c3d482331936322c55f8341037e198c0ee8b9b020a045c6978c9919f633bc6658ca9072e034c02f8241007a1ad4113411781da01b408b849f213a31dc6408c850482325c171886d139d046e670811b022e32b436f8c8683bf03bc12181df040a036410c8c6b18e6083c64f8a7d197d086601280fe83e331ec259899c83bf01b40778025048603fc63d84b3040a03643098c6b041e327c53e815b86262a6a08cc6a1162a2b0c5bf40ef804a29944ae89ad01e201b407f8b4f096631ea073c1ed06fa0c8a061cce302362ee205dc50519c5009605d86a1004a030c2b08a648187009405d80e701de16c42ea85d316fa07b408c8b2f01862e0a077c0e701761a84326866d0c5e1944112895d165e03bc5be85c303da04665c185f714960f242348b7681df19341128b2f13521edc5a78b7716de03d41cf40e781761a84073866d0ca2035450240e7804a02ec2d885d50ba62df450282bd0ffa2e0a012c0bb0d4201b4012866d0ca2299410c82bd0b9a10c4502402580da16c401280e701de17bc2f581f90232056c25c8ccb036f057c0db8a6282bf07b4316415b94c22de44498b7481df0c1c27b810501de2f22073c243060e009427b86a1037232e407382390006) (ReplayFast.packedGroup 6 0x17c08180e1026a23dc08d8d53163e2dc42fb8d5c82370124081803701c223dc87687910fbe227404285df17d1038602488e101c207143b441038092221402481d703a50386024805d00c2055a024c037027a0122043c31100ba018426a871d142d01260248013009220d443b80e100ba017c17487230f221c1c393808700b6017c7d6889a810f018402f80758bd2187433d4049823601d40438b1f00b6018402f8d6f0092040c6c2871716c1040e030808700b601d40988d8d02060862098c07500b601840438049163e0c7c0708d84823706340248075010e2c7c030805b00be35bc05980b112e5021e0248075010e046c52a805b00be0c7c0708d6c8237012418d805b00ea017c6ba81030429021e024818d22d2046c7db8163020601d402e805b1ab6021c6ae411b809206348b34103831a140a024c18d00ea05bc0c2810308f20122081c309030a13dc058812f168605d2024c075031a05bc0c2805d00b6017c0248d531ab608bc5b88d5d0642021e34a8d56809305bc02482f11ede4162024cdab026201d40c6816f030a015c27b88370092027c0b38a2f07d207f462c811a809304c403a818d02de0c243268b59106e040c5fe8bf3010e012429e410380b204c42f28679030a13dc3268b5900b61044081905905e623e483d86510cba083c1724185906e0164030805b00be33146b78b1f046208bc09781851e7e0d9c6c28d8d1d4208620b7c16f03ba063403a805b00be124c0c8821b1ae60fe403a805b189a017c22686c71ae2357c2898b4b100e03d4530421b85e205b436383f8832301d40c6816f092614bc02d81dd189a19e432683f908b21b1c0b6821b05e636d432888c3041e06442d486b101ea2e7210dc05b00be35d410acd730d2a35b20b7c07500b607740c6830900c2017c6b78b1f05e2361410a86c702ee358c10d816f1b15086e02e806100b6017c34a8d8d08a6362428988db2206239a10ac07500b6018458f805f1ade0bc46c2812f031a086a0eec1dd0429086e02d806100be35bc62285091b1a086634a8d8a842b01d4030805b18bd07760c6917907f5063603a830909e2063409a81730d8e016409a8b1f042a01645c58135163e22948bc848d03b908562788309026a05cc41b83ef069a07762788309026a05cc5c5847b09ca2a9c320827505061b9a0c6c18d00ae1474433805d00be22042e28a66831b13c403a830900ba016c02f8233031a08546a98a0d1aae07741204215846608640c6c05d00be2a845a58fcf0c923ae20a1c30904e609c4553818c81c322341878876817b21bc87d884480eb01d404588cd00c2086c45580bd115901d60a1808b09e2085407084f1010a022c02e806100be089c119823d0486376c6e78dd7052e3edc68a80b100e9090e23488a6847b022c11e846904830c3c438423d8612193402e806100be376c6e7825b04aa2dc45b28dd11bbe183c6e986691bb90386070891512c908ce02e805f10de1714422422797d213e41138889029e226a113c06100be089c0f888ac844f3e8c89f874a8287022c10a81430437053c46a4219828604d40ee421580c2017c44a88e703e33f0c3c887df0bb5077602e806100b6017c7ce874b1e2a053c4408fcf1135050e02e806100be22244568fc3017a1e6c4558727026a3f3c438413d827a050c1848214832335a46c785891b0d058e8b3917d0639050e030805b00be19e433b814302c62f4c0ee8bd682c7050c21786770cf2022c7a38163030a08f400780b307f1058e0a1806100be30943e28987185104f634f806100b6017c09e81431e922f4c6128f470e82261c838413d806e04f442288270322213a09ec2150606058c181813c83bf07e40f48b9e82c7058c422882703231924878416380c2016c02f816301ea0644415886f1f5a1c043c48fc31101058e02d805f0fee1fb43f990fb0e461c1c7d6413d80ba017c418875d10e500de01b813d02c60c1c030805f042a19e433b8143176a2f140eed17d08ed058e01b813d02c6009425481dd0282077c2f38921101a209c8c180f309da3eec42c41df8282058c01284bf09521a8c41a830503be07c445341418282050a0f8c64d114a318c0f887e9231a200a0f8c05d00b603d47dd837310361d843788faa83bf13cc5ca41dd80ba016c42781df0ff5058e02e805b02c6213c3fd81dd03bf43d440a41dd847e08620b1c23f004a12a432681dd02c6179c40681f11939058e01284a903ba08fc0b182190fd1058e01284a903ba016c02f80f5049e058c0ef4219860e07c410ac8a50a41077e01284a901ea3eec25f864d0d460dcc0ef41f180be1b840a141df9196233c40c88a70bd635820eec1dd0dd63b9c3ad885501ee43420eec05d00b63eac24d8154827b077409e882483bb23dc0ee830b00c2017c89541dd90d600dc27a805f03ba221433c81df04f623b42e181ed1b6e23da0efc1dd110a00dc59e82a103721a8c02e806100b6017c42081e90492215c380862505761d8c53e8a3f051a23847ba82e109b1077687d81d78e4607163c8805f00c23f0c47b41579f2a231a01bc157119a00dc0e2880883a743ec43541c5919a055c01b88e110d6231c07a84af1f7500de4658037116906fe2618024806f2154030805d1f2a1db439387690e9a1d9c3ad802509523eec350864d00b600dc07b90fb0fe61fa45ac8f9d0ff1)) (q (ReplayFast.packedGroup 6 0x7b46614149811e05221a3c6610cd6147c1d7869f01d6288c770845b06d62eec1728af106870c0c26591790b3205c2073c94101ce186c1df8cb283ef0d0c0fb8108868707e407f82df129e01e42e38ccc865f1a9c13b4309861227c2196c94f0b0e24a42e08fe11606399216fcc7f05be31e2194c4bf00da0074191cee101d50c863468d46863f28ac56287c10c8d0c5e41c8ad682172b6c085404f95b6013a174cadb15b9011656d804480432b6c01042e595b626f2171cadb16f5039656d80e485c32b6c6b042d195b6155a160cadb15f10afe56d895485772b6c64e42b995b6260a157cadb16b10a8e56d8b28853f2b6c4b6429795b6202a146cadb159909fe56d8a76846b2b6c11a427795b62b22112cadb044909c656d893e81bb2b6c06e426995b612aa133cadb068d098e56d8ec8800b2b6c002425b95b63db2128cadb0685093e56d869284972b6c321424991fa262407a8976848f0e942279118848b13bc09241498292100448041fd95b632740dc8008806f2b6c27a81b90d460c142f7821b006e08940458c4719e209dc21781fd1321090e85e806c848316e4036423d8cd62f320a9cc3902a508ce18181b122d908a6233806c844f0dec036415d8952057210dcadb074d049652f8b490c02255a05ec0bd024908662f680251ec208a42ff42159696241c5304211877a01b2107c5b30b7d07c62fb8b68812f025c35f41eb85ba26020eec5f71731075e55389f882cb13d40b241ab835602f485241d38b02193a0e2c205209e19ac6d741658cf205920e0c35b1bfd06b68ff8a60835317dc4f141a58c9608420c8c1550d461edc2b28b3d057204620c7c307017d063607f8dfb0b0e36920c2c4f51aa103ae07590ac82fb24ec684406b938201ac5c68d7682f30c1c6bd8a7282eb0a4c6b3413d827a28a20b7c92112f603cc521416997763c7c24140538c0a014a0b3c16714ca25745a780f51de1059e15e8a6482cb0c0c8b941638b9e194425e415d9de218945464157840a29920aac4f3000e09ea085c1b9060e32740b8842f0215000600081ac82a7000478b415180021b3a0a7ca9315410166325846900b101c6871807082830a6c1478188827b41142704131840a0cb208dc71d09a104662f6800710b9040e49383790d3103ee0f483c281d719ac85e40e187fe33ea05ec0f5057d021e0d484b080d7270403582451be901f61b483710b5d01d67ff8d0f004a01d425f85cd023101d60008fff1a1e01d418286a106ae0abc0c790e719aa00941e2872f04be32c462d8c8d0c0633740be80b91a2212443068d0907960f44682839b1a0501d67ff86a1060a145c15a8d0f1ffe180c18286a10a2e335403a85851a2101d635080251fc618bc03a82610c9a0d0c2968491060a1a847f18025055e343c03a82610c5e19341a1852d00fa063c3188fff0c060ce428b801f010e0f340b2815d0eae03aa043c0250a5a1a84326830502ca36cc1868b6516ba335a03ec64d0a062d943614075860a1a847ff8517078901861028b9280bf06ac5a5405d860e02bc18b812f069605c40b98169205a2c5a02dc5f71371016640b91cf1b8e1e8410b8618809306e427a86a314e604dc61140378116283a005c6490cf500263478429157a36540bb40019072002401b8845000220b402d825080130004004882700120164000805d00b61fb40d280f102a21bbc39990548013038400481e503d207ac03085e710c20a54461878b14cd0026151805b00be0924383873106510006005800100b200245a588db00ba018402d8f950eda1bc47d58a6080030174030805f11aa0004881800900c2017c88988dc8003002402c80e10d3e01d43cc88d50e9e1e6c39386f10f2201240a0803700ba017c03e88911f9e000443d88ab0602243a03ec0750f321dac3c4805d00c2135c30f87c880eb018402f8fc311a90166024881880170024024803700162044043881a8017002402e806100163e6c374876309aa216445c80f70d75002e004803700ba018402d8845112213543b686f11f56222a004c00b00b2018402f8fc30f361c9c00480370179016601b800b0092017402d805f1046220444d8fcf0e4a1bbc4628a668017038402481410602016403e80750012239c27688a522e50026030805f03e10006005800900020174030805b00be10347f3840b0726444c0aa815308ce06941bf817901f501d6081814f00ea204a081c823115a3e6c7c98fa280eb018402f8f9b0dda1bc43c8807480fb016418080371136222401b804901c20504030805b00be3f0c2fb814f0f3222543a7869f09da102c2068b1508c6119c45088970a6a15146dd4059806e018402f805911363f0c3c883931089016602c863d092a2354030805f1f861e2436091130f920c2c324865513fe230202cc05909f20384277804902820c042f791730092018402f807d146a3f0a03ec82311ce06a47cd86e90de21bbc740877b0e661a5c197851a80b313bc272813909c623541f884ef060217bc02c806100be3f0c89585f70f261e2418587a10caa0224081838700fa10d41a48463045e467430c410381c201240a083010bde45cc044803700b6040c21a838b0a3a1f22081c46303822bfc30c83271ac9038647b806100be3e84325886a8093038438380491fce231a070c04901c2210401b8fcd11390386024805d00b6) (ReplayFast.packedGroup 6 0x139c092435b89d204921a5c4eb02490d1e1f78124827304e4092434387e6049219fc3f102490cbe27f8124865b1404092432389be049209dc13b024904d609a81248613125409242ed892e0492174c4f102490b8e276812485c319dc09240b785fe02da02ec1b100b90a26181828885bf170c2af4207832e081a15fc55912790aae31d82be853f0dd48df429d89b63bd45264297916e401c7f5428b8b8201b2109c37900d9060e2a8806c8127060c4a08093022a32141098c8683b7076c0364289858a366a0a4c285109605244b14133826604920f8c83903e10a1641c8b8080b720e402d42819072258213cc8391709097641c829c84b720e4292425590721ab210bc8391551080641c8a3a83ff20e43f741fd90722c4a0fbc8390881079e41c873483bb20e425641d7907247820e7c83916a5072e41c8a68839320e454841c790722c9a0d6c839149d068641c8b32832320e459f41819072266a0bfc839136905e641c8a3282eb20e452e4169907227f20a9c83913c1053e41c89d4827b20e454f413790722652091c839131d046641c8a08820f20e44e340e7907226c206cc8391349015641c80550f7e2e02068c839170d02e661382ab0c0d02ae2f5838306b9029623d8124814717e40ee402383b2082c5ad802281370c0c47d8eae81170b84092407389c60492028c02500da1a3433f81b9100a07f443c8be30146039c14880ac809307347978898807f17340364037806e19fc183803f04da254c7958bb6807f00dc183803f039e012201fc2ad006e00840458255176a073c0528bcb175e19dc5d6803f1e8a08045d38ba9022a16a201fcbad1796072433b81250cf22eac79e84cd07f2105420d8f5107f63c9c21b8bc71eca2efc5e7835900a2144c01f828502462a82024c6810cfe19e44c8842f02e500de5dd8307006e003c0248681060e0d1412f825d02e5012633b8bb70092079c1fc8bc708b218445e740498d0219dc33c808b20b245f40eb4037806e1a0433b8679004208fc183833502f20ccc78286ff020e01fc12c8bb717662ed47998e8f08be2f2c0e5887f0cee3cd45b584370b620a0413c8c130f9a2e7201bc1e500ae00dc024800f066a0ccc7828107176e3ccc30185d116d5012633b81e7232247b41ed85d505b900de33c802108fe2f1c0d6814f090619dc092867d060e0c2c19a833317de041c0688bb71e6605d422f8f510a0d008627a802104f617b402b8037053e201435187b7009206445dd8333096900de35180210f6e13d413d85ed006a00dc48f883916da046201bc02109ea09ec0dc830904be01ca010c021006e00d45f3407397c62cf40dc86a3060e2eb46738745176e01fc799817508be3cfc5164037804200d401b82ad00e618bc31b85d7013602945168d3507963cfc2d240a58cee124c6ac409b837214fc4ed4073804213d4131826504c200d401b8073141e33042948cc30292340a039c02105ba00d625f8024804300dc27a8307006a026c010826502d20412010c30709ea06e4351809b004200d403980250cd602945db8bcd042e2eba052cb3d013600940dc84f5060e01b401b838d01ce1a8c010803500e61994335807f052e3cbc05580fd065e3392039c4f517c62eec1328262806b1a8c0dc8307141e3304080801b19ca00dc27a8307141e45e404d80251b2e201435181b902e604dc660810d157e01b41c680e7232a148c0108271047e00d45f18cc318b603645fc8cb11a1a344466a8257017210dc0c08289038e33a42608d06806b00dc27a8307141e45e404d80251b2e201435181b902e604dc660810d157e01b41c680e7020200d4010823f028e19ac2a880fd014a04f42d18333017210dc0ff894300e60a2c0bf8152813700dc41c838d1722177404d8d26831b172c2e18b80829320e45c081ed15c104fe8448124822717bc279826281d716442cd824a81cf03ac073866b0d3e044c29d84f320e20ebc42380ff027e173c6388dd51a2104fe1d788470291039e34f81130a761a040c690ad01ce068485683af07521ee409f41a185d242b20c6c6610cca27ea073c3af0d3e044c29d84f30d1a41c407383a90f723d8409f866b029303fc63889290b0e191209fc69f022614ec3468f6109e641c407f82df1252253c2c385c10bee399a073c69f022614ec27986910d021a3483887d106da096c073830b05da04a409f82df0aee24a44a78587086504fe017810f0fa200743358981027e3d846bf8c71031a2b9c03c413f8fa200741d78a23075602840a440e7805e1a7c08990710fa200c429d84ed024a13cc34680e7016602c41d18209027e06843358c71209e0c320d0c3af0c560b7c6ea832c81cf00bc087869f022641c43e8801d005600c429d84f30d221a341d783ab1ec2068409f82e305be039c6288921062223fc8438a2903ed0b8e335835113023dac4908d01031a07b449c41a18d1a3d84017810f003a1a4404e81a1011e0bcc171866b0b3a0d445ec8ab90c4d0b8e7b0801d006207dc6bf827282270ebc34f851f02260d1c4fd90ad0cca3c0c5118ee108b60dac8bc80310056007416f80e712420c8c17282e306860d2c628831111fe421c19f81f719ca28a461385528697067c0948aae86472f1c5e683bf177d044e1d78113005e0c8a1a3c66b075e0d1c0758f031dc2173c3e8898118e235fc490894f0693)))) (q (q (q (ReplayFast.packedGroup 6 0x15ec6a58e250f221af42d88a4904f104c606a81ac825f073c0688679003e004c15d86490f923a042ed8316823707f46df406980d20d6a020c0410109042e04e81b3025e4192020c04100aa007c2f840418cf20aec02040558d0e007c02a41079dfa02aa052c01f012a054c0d28106812b0254042c01f002501fe0d8823a8083004400fc0d10396007c3bc8284806721941ad401f8066007c0688057060617dc0e585ed03420f9432587b10f9e1f24773876b0f12178c74686210c46087c74182c9023e079417c8c2d028900ce00f801701a20c0c33c813505d2029458a84f90d4a0cb4197852b008205cc03f80b5045e0a2476582f90066190431a814d05360d6c1f1807d239609e200fc3030cf2008400f813505d2029458a8b350216115c1ad864106120bb417b8de500660cf419d80850a85042e052802105d204d4129826f166a0c0c05a80b705b60d3411986410c7e0b1416182f9008209641ad88bb1085007e01084510042015c0e580d10606007c31a89d1021604c409981e303ba06846a783e50616075c08d869a8267034413c8547134e192c0c881c7057a122c27d87ad0fb60972098c0570042042c2f68fc70ca5042e31880d10402042c4c985b1031a04cc1b18188821708040ea80d0803f007c01080d100ae269c0c8804789f616ec098401f8042034402b85ed04f205bc0f981f50216080422185d106be06841f2801f03ae39b200fc5d11f8e153400f8c6f1a9e0a2478280468217008402b80d10bda042c7e381d586ea06360d081dd07ca10243a5876303ae1342085c02100ae11fc08541898ac62d2a0b7c2790042015c2f6891f08fe080408541338ac60642085c2dd0976131c72740a585d204d41818103014a0494034863d06de17b40198de5044615f2070c257054217dc07086170f42473c0e54103826a0ba41ae40e18b62422c0c640c385c20b8c13140ad850a09e40068403039502560e58043a25a00360068043006a07fa03cc92b0509010e006804300f202b420c81ff004a14b4061810504a20d0404a40c3801a010c03c80ad08320a940ff803f004a14c4254868f0186319c49485f708ca1e8c37b810303d205bc11480e11a122fec69d4103854a00fc10e40c3801a00fc0218079015a10644a78667125102b600681ff004a044c314894f125200fc05687530452224c0b740ad844e040c15f821301e2266203cc00d12520034056841903fe01e417f803f00861a8c2fb84650f421e8c3cf877f0f023a0456887391fd6253c186830b0b9e08b4633865106a6300c5a340ad801a07fc03c82ff007e009435180ad061a37541028bc106160d4c1a890e70cd61122056c043022600340ff807905fe1a8c2ff894f018624a401f85f70a8a2acc05687df0efe3fac3d0830b1289030e01f868d125217dc2a280ad0efa1dfc74087a12006350430a40ad807e1fd4081855c80f3003401f81ff008601e4089809301de0c4c18685ff129e24a419b87cd045205ba049c249125d01e60068093007e07fc0128419039a04ac0888c2b00f2030c4ba80ac818700340ff802501da19ac4a085ac80f307fc076807903f2030c335894101a63802061c82f01a637e2056cdd50a66344204ac2a519e9024e006803f03fe009425486a30126062458d830b1e5210645e0882f054a0c344908e2705d6077a049c00d007e07fc01280ed0d4619ac049830b1e522f044a0830d1242035420c892b0bfe253a049c353060a10641528cfc808700340218028812307fc4a7802517760a2c11e4043806a00340ff402983fe00945dd803f0479003607686a309ea283c0dc8307100a00840b8800d0a76032410380290cfe3d243a08ef3001e006404880ad0522042c560402981da003401086a3037213d41838a0f0a7603244ed82bb030e10940488ab7003600a401a866b1806339407e40298d4613d40dc800d0a7603b450780210576109455b80c901220c1c3818171008634d40ca8281128200a414284cf0b7609e2021c6a309ea06e429d80c900420aec212809100362adc381846314e2300c2408b3d08a60c2c5f585f101a2010c2bd85b1066d00a601481151966156c6554029990a156c648400d81da06e427a830702e2283c351800d013e0284063829911e5003607681b909ea0c1c0b8800d005206540f5828080870e1c1324029860e06e450784f50d4600a45dd8186805300d427a80c3037220146068021141e1a8c199866b0cca12d415d802901fa2d6c13b829b055618f41729148805307e402185eb0121003607680c3037213d418381710332008440286a310f20d4c0ca81cd056628741478293057630d43358665006a154c1278367001a04cc01481d5012600fc04a41d58ade07e204ac66b0a4633340f08c1d0ada0ca2014c03501da008440281b904960b1c00d81d50052234404a8093007e33e4051892103c224bc11384d282eb05d40f4816884cb17c4068856719a1093e0cc83670269030e0618a84830f0d5c12780c704ca061a1c3c2411722153413c438597860ddc5e34383850a07b40e5403b898a00ec337438182ea03540b4437f875e11ba1bdc3af07310de61d7839c80db0ec40364377877201b21b9c3b700d90dc61df806c86db0ed4036436b88da01b21b4c3b300d90d9e264850c86c3132424c435f89920fea18ec4c906390496272812486bb) (ReplayFast.packedGroup 6 0xdb45df87030dca286c3f1402981fe00a45d3408581222e9a001c0050c5e3f8c04b8395000600dc0428f27089e0f8c3d48f1f12d5025e002839505c2009487b8f2717960f8c266800f14de3c7c01b896a810f01e477f8d0480db01b469c8d2306da34b2036c06d06e20ddc690406d9a4e01b46984085979a2efc1b88bc680ef0e145e640698756090a032c1770012101a02fc0f50179016e2dd805b02ce00142d8803f0b862f9402b84a914c6170c18f81ab1699016e00285b114c216ec5a580f502ce05745f24057800a1944337868717ca15347b083c70b56037c8a44055861626bc34286951c9601dc6c14043846e059a020cac500be033201cc36b14ad00ce27d8958803f01940344011913e002e0578efa800b072c005801f000a015401c40058082002c325867b0e2a00145a5846b02fd0016068864b0cf61c5439b87a10022010c17f8033057a09542fb81cf0fb203dc27d82cd03ca0012021c0d5023101060218010803f002c0ff903a8017015c020800b003e021409e4057802201040058021102e0e0c02b805b010b03d4140405b969607c402c81c68083002c00f8039a076085a005c0110072021402080a5001a00fc0f482cf083a1c5400581f0807300e406a814e8073320c08c4011810e004404b813702f207dc324867b0e2a11cc5128153025e0722008c0970136021c00881cb0c9219ec39387370fb617ec068812300b60604187899f00721b0434e811f048a0f8c08d401181a217dc04b80e7010e192409787370f4200440c98617007e16c404d80a7034100460978010814f27140f2873d0395021e04d80d1012e2b1406c81c70bee029c097816913660a143d2824d010e16c401f83e11695026e068809b158a17dc053812f02d20a9c04b80d90f4a05d457e40a7958a079c154906e8137026c06885f70875026e04d8097039204dc097815300161c2407d81788137025c32487b11dce02a409b8a2502f1025e04b80d1014a1c3c18f4097812e026c32587d70bee034204dc09b02f10266074836081130dac0a5407f8142027c04c830700fe331a03ecc5703a232f203dc24708fd01e668783771a1101ce681806d1a0900ce00f80e6800b04bc002809d016204e405b864100660b8c1968124806704bc0028139013a02c405b81cb015601e2002c12f060200141568315045e01ec13640058066001403e82e3025e1a8c061807b011202b41ad807305e20cbc1358c0f014d02b609782e3001a1a8c00f83e3015a0bec135813b17fe214c29d83350d8a31c2056c12f0cf20b8c13d80d1050a00340e5821f1f2e44743ca408980660014097867905c609ec05683010226007c319863d01123d44143919115a63b2a044c12f0066030c002807d00f60b8c351800d0112403479a8c0d08a60d7429d833502b231c2044c0c300f619e4171827b015a1a8c0898089016a06ec053c2dd1635022631e863305c6007c050832f06ba0bc4135808f00360fb42d785a70742177203ec12f0cf20b8c13d80ad0d46030c5148257065e29f47a5853b017211d4227844d0bba29640394005825e19e4171827b015a044c32086350c7e001451482c1065e01cc7a891910b5d001631a8641025e19e4171827b015a030c089801f000a01ec09480c506b63d4403e407b85ba2262019c1cb060203e4055803300f61a340a2407b8cf20c0409781cb01f2029c044863f0156052460c86350c82001407080330d1a0c84136807b05e602d46ec834a806704bc0e580f90c6a18fc0538089015619e4320800501c20c040a48033026602d20a4c28501a218fc31a864114520b0407081330d1a05140a485b115660e4a0a4c63f0c6a169c22e8b38828b0a1406882790d520e4a099c64b00e613e46ec814c81c30a1406883e31ea246442d781fd05f903161ad848d0249029e053801d01f21904097801f01c2051401980b5011e0d0c099826a806704bc80680d10c7e18d4320801f060219e40558285006632f413580c506a604a41ad812507c6464427c91cb051a09e2019c641043e0bcc01940e186021a34344824506422b9c0478ad9018a421a053c01d025e03e40e580ab028a0a1406882c50c6a190400f83010cf228a41a180a70d1a2b9c10f85f701c2083c0a440a78c9601cc27c80a7029b07f43ec414581f20b1431a8641025e0c0433c85ef048a022400e833f06b601cc179826d04ce28a416080a7209e09e2044c245054617bc16286410602306418c8089145209cc1a3813385e60d6a055c63f026602ac4ff8c188267034431f82c3058a19641008ac70b62072c325872c81f3072c068801f0bee03e403c864b0bda422c48f85b11b8e0dac0bf85fb169503e6068801f060209e42a38133028a0a1407c85ed0bee0c042d882410f5e2714841838918222b9c09d821f05ee458c8fe40f98bda03442fb864b0c2e0a84136821f01f1051613c8547109206a2099c7a10f3e1e4c740829682631ca41bf412f839604bc0d28ac4825f007c0e585fb034a04da08dc4f906b9042e15e832a814f02cc00280a681f309e408d80d081371e943e48e810bb6034204ac547224a416a02ac12301ee04f2020c12f01a20154052801f0f4a010408f8135026243ac2458380808304bc346801f0136025402082b103260c0c009818500aa042c06882d901f237d431f82c5058605d412d8c111fce)) (q (ReplayFast.packedGroup 6 0x17e4244863307c619bc04a85b100de2cc2008c1a30a3212dc3b8830b1d021f840088e5108d22cba008c01108a20ba409a82f70c820d6a005c005001206e40d180070c960094254800b0be600cc3ea8045154100ce00585f3006600240d180070c96012401b8045125d0126003864b152e011618987d6806f001400380250952017a019c005001600240da83070d4200a46058e1a801700546848005006600dc0338009004a0144350830716aa145c005804907a60f3c03080451e9630ea022c005177600243508045047e00540dc8307069e3404130803908a201546864061800a1a84183851719aa00240038627067234041a48005001206e418386a100c211a40e983131531002e00481b50372001c0fc862706720acc005806880930014350830700a22d5428b8033001200945dd803700ce001c27b8029020a07e4024862706aa0ce4034c15f038101460198009006e019c00a81b91a12014401481f90112330a033c005060e1a842ea8bbb017e01460028015001206e40d18007004a12a4684805f169611a42db4037800a00cc00a800903720c1c35080370baa2eec05f817c806f001400481b9034601445aa803680a30014003864b004a12a4495896706d6403a01bc00702ce00dc4a54033800a3ffc0038167006600de32587370c021f6c21f892e8067001c3258a9b0626334a00ac005004a00541ea83cb16aa0c1c35086030a2e0cc40b34015800a00240dc81be8013001400a8025001200842614009800a00540048033071a0c1c3508357180607341a88f0b004a090c2618ec322f23e0a019c0050d420c1c1a883570012005478580331daa289c7c1801314d500ce0028975000a0c1c3508357039a002400a8c0300d10056002801500a20c1c01a80090d420d441ab82910256073415980c714e605b417491791ee60fd46514015800a014418386a1006e00540c38a72802b001417483070d420d5c03a85d5004a198401b805116aa00d41a88007002a05b412f80331302066c07240338c0611440198dfd1cb207b40514015800a0ba4012807507aa0f4c1e7823f028e05ac6538005006a114401283d30baa0c9400a8d0d1a06144c06081af087a2d2c5ba86f506fa04c2028c00516aa0c1c3508351004a014433c813505de0bc403380750cc2175403681611afe0264168406d800a009403383070d420d5c03a83d5079e0d440cb8dcb145200d4028813508a219e45aa8009030e180c0bb846122f20d7a033c00500a200d40094051800a1a8418383510db20d5a004c0050d420c1c1a8835705220c2c00384f70052014401a82af1aa2019c08f819708e207341598a1d00fe020408280ed01b600242c9831d085a2a841918be080cf001418386a106a20d5c14880290d9101460028051037d00e600286a1011500562d883d500ed001e0028007148a00e401a8a6114ce00540b3854700cb17d42504015800a00541ba803914a2001c522837d14c6299c01a86491f8e04242f681e5137e0a946bc897f0026238c5104015800a00e401a8a61000e2914234802500ce01941e583d1002a298c2e18d2680cb00140128039006a29840038a4508d2019c03683c7002a298c2e18d38802b00140128039006a29840038a4508d2019c03280150ca2000c52884a90a9a4374125406d800a009401c8921006a29840038a4508d2019c0328a5109520a744bf8e630b86298c7e381090bda23a45338013137e38841108a2080cf001425483d307aa123a032c00502ce16ec01c803514c2001c5228469004a055c032811701de2882032ce0f07a2382a01cc005004a130c006803901fe0194335800e80cb001401c80ff004a130c0068c708073001449080250986001c3508307004206e427a803917c621e45dd9173180641c40cf80670486289c032406788b63b8478c9179130100e601f8005004a130c27a8307025a19ac0dc80211242001c350894122f215241c787a71b2e33940368c0301f9001e00280250d42001c18380290072130c028866b000602fc0fc803f036e3332028c005060e2eec02882388073001400386a1006a0abc033802914ce298c5108083137d00a600286a1006e0892003c005004a00a4003892101fe00e453185d5138a438c528897f02ce03cc2dd81c48073001c0148d4514c5001e0028007005200e453185eb052a041c1654039800e00a453185ff0009001e002802509520214048800702aa2e5453082450072059a048c02914c50216528864902ce36e44df4029800a021449080ff006a298401284a914a200a44bf80f317ba0b7c4df8b9505a60912014c92112fe03cc0144085851600142ac8025098613cc0428091044e024a042c00501fe02145ca409385aa0672048c005004a130c00684a914ce41cc3c2875f094e294203bc0051a1219ac69c404d87fa2982014c00501fe009433585c318fd003e01f8c7e80070014012867905c2000c25f8451001e03fc5e58a6f174e0484049400f800a1a0400186830c5e3f8c09682e1004a12fc22886a1179a2f2c5d4803300522eb408a8ba722f201340078f091e79013617086830d0219fc37e835f0162113422a86d504e100a600282e1004a12fc2288bcb0316013419a8345177a003c5db827d07c63c3c793844702a21cfc1bd837906b2160c3d48459179d000e1708bcd005200dc00180771786) (ReplayFast.packedGroup 6 0x240128cf501320026004804b002600540588085021a189c15a802121c9005600a8013032a002400d810f022200bc07180af075a1b9c3048d01046e018200acf290027012c00d8009002a01b475a801300ca0eb4021401580d6012c00d800900ea00cc1d6802b005e007403b804700a2005401086351afe04044438d0101a60bd43138063103e009a03bc075003600cc1d6801d005e3a9c0048cd500ee01fc28589af1a16022c080885f1b661274102895080ef01d400d8033075a012c0048065856a189c0108d7e806701d405080b1089e116c684878d00ca00cc42f8d0d1a021444041406588b6113c02385370a6a13d403240758012006c0214063810a01fc04f80cb019e217c6848063008e33dc23e40639a16142c0318082804f021403f8bbb0012335400d8c07004e0bd43208635002a1a1c34480470126142c13f8db3014635aa035c01b0c05018e28a85111bd1012e00d804b1a1202e4023806300fe025c04a821b00d301a468040638036012c6848a8300d6018c2ec85750012189a031c0510171012e23180b6803700f40258029002a011c03d808500ea342405680b51d6e02a2004c07d03b202f4004803d00ee005405d8cbc801301f4031820b16b6294c00d8009017e34042fc8060817f01a471d40bd80fe0214441407d83b2149c01e8077002a1a1c34586ab00f901ae0358d0a80f700f40258029002a011c03d80b8816f02dc0ed40b99a16059c30188a90bea344203dc03d002a1a24343804b0172165403d8c3b1a1102e601e80150d161a1c03b8d0b00d62b7c0548d0908fe108413a809919e902b60568de3016902de05a80ad03de341205acd0b0422340a056c3731a1501ae68283691a05017e056806b00be388a056c06b00be32bc71c40ab8c92192c00140a986e6341202dc0dd154d0006000805a8083000402040a780020faa029c00100a500160b28004814b00140008162814700040a1409b80023d0a04cc00113b1025e0008438812b00047b74093800234f2048c00113b9022e0008ae28113000468d40858002323a041c0011a2502060008aba80ff00045ec407787ae001203ac00116e501c6175800480df0004225406d8002345a034c001150d019e00088fe80cb00040de406180021b4202fc0010c15017600088b2802f000400b40598002128a02ac0011745014633a800480972f940024049897e0012023c69f000901163308004807f197c002403d8ca2001201cc001158900de000831a806b000415b40338002070a018c001126d00a62e98004804b000415840218baa001200fc66f00090056338800480270004649401180020b5a007c001063d000e001897c801b14a41c880050cc215a406e40098062306411882f4800f0014254887d0305000e0008ac50552294406b894a8003001401280090cd6000c008800f0d420c1c05f800d000e004c2f6801519420ba40008b4b003e2c940238b22803f001401280090cd6000c008800f0d420c1c05f800d000e004c2f6801519420ba4000802116a1001e0028025001219ac0018011001e1a8418380bf0002001c00f8a97153a03544e68ca10bda0ba400a8021934e059a00fc005000e000401280090cd6000c008800f0d420c1c05f881703ca0e4c3c780d5003e2c944f58ac30a1e2c8a00fc005000200345a5800701aa192c01280090cd6000c008800f0d420c1c05f867b0e4e1c5440b81e5095201643ea81a319f20054287868d0cae0b9a008c001009200044ce8005002200040068b4b004a001c25481a710ea1c4c36e811c802300044a5400f808a00045a6400d800a00d40068025001219ac008802101fe003a008c005006a00fc0008007057a10c44fa4001800a0024012866b000e00dc00680f701ea007c0148305000217b400a8071002208544808ceb121611a42dd8e0f08fe0f442bb89290a820192008c005005200042f68039000e00dc07a80ed004a12a414f80050bda0094004866b0f5e0c14003857f0aee07940fa863f0a9e205c49789d1183a277c19a883e80030044002801f000e00dc07a800d01ee00942548325042a24043f3894f06fa170c2d087730f420002008c007006e03d44ad80050052007c003803701ea003401284a903da170c40b892f0066252420b801109120d944b44033800a001c01b80f503da205c49785c300520c1400f80ed004a12a44a3837d082e11a409a82e90d72103a014c01f000e00dc07a800d0066001c0148c83007900a648c8913005200f6009892e8053001c02c85f71239007e0028009000e00dc07a80250cd6000c350801f0052063c019c00701aa1062014c005001a001c35081e1102e24bc1578032803f001401b8009000e03d407b80250cd6000c0148b95048a122c00f80339256253a00fc005000e00a415e864b043224a4675890b0b761eaa00ac00500960014115802480230014174801f0d4200a409a805d04a609bc1ad80c5068602d2004c03300120044186800d209e00cc004803d00290126003894b01e22672022c92b000d00de002800702ba0092019c011000a25d4004800712562424003401582820832008c009001703fc6384009800a00240dc8025098600240dc800700162d2c3008958801700145aa800b0d4200240dc82af002a06d40d18307000e192c01284a9057a004427c84fb02ce0ba409a81250206))) (q (q (ReplayFast.packedGroup 4 0x14c01f8f2901621ea407182090c1209a419880611a0100360008111021e007c01e80af005a082403f82b4801701e46824007943e3294242400596962984002804d034a00c2002ca6102ba0022000c009000a130c00280070052015c68780010b86256a003c00f02ce08141888cd516b63402002c0050016001c56a8005105e340402c809a801700140054007800a03fc638831100ce029c24d8038800b00240248047002a0014003800d0076004c01180890569003600280090092011c2b8838d04360ae402e809119e9001e00a8017000a00240248047000e3424121800d1446006c01080251d860eac00e80a5007616746bf862700ba40042008080804b002402482431a1202cc22e805518750086010806d1a0100860048049008e3b0c1d580a5007635fc2ce8d010506189a00dc30309ea011c838813f02e2116c0cc8366800f00541818005001213d402485310112006c0038d0100da008402c886d0a921e9c6ce402180da00242988303000a13d40248177019242ea00dced1089e00748bc817b02ed001e0048049000e33d4193800e802b00dc034401380120124023803b010d00360048bbb0092011c8bc800d00e60ea4761803d0076167405980a1006a163c02d8626801b00242a48049008e289c1c8800d009e01c410583c48013) (ReplayFast.packedGroup 3 0x43c0178019005a04440578009001a1a2c02980e31e5202c43d48127007e092c00788e50d1204b42a686070026011c343859f0006001c0054003801e000408780e3005e3ca408880b10f520024093800d007e092c2cf82030d161a240968019005a02bc0298a5b032a049402384a90156001439b877300de118c1ed8375237e00e4001815b0082042a00ac001021e00bc00c802d022202bc004800d0d16014c0718f2901621ea4093803f0496003c344812d0a9a181c009868721ca2642009c02f0032000401680af00a602c43d4809d024e04ac046823503f6017a007c001021e00bc00c802d022202bc004800d0d16)) (q (ReplayFast.packedGroup 2 0x40938f290222043c05780b1005a00bc07187a9000600140758208800b0004088810f1e52000c0048001024e02c4071802f0f520114125807f0ad6189a001c001021e00bc08880b100320274057800914b6049c0ca800d0d0e1a24345812d001e181c4078015011e000c2138ec31f16443421540038002) (ReplayFast.packedGroup 0 0x22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25477 : (runProg 6 (evenMask 217) (s25477,get4 s25477 0) p25477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h20 h27 h28 h30 h43 h46 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4015 u43 43) u76 76) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5278 u43 43) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,Z6296,Z1925,Z1925⟩,⟨(R u63 Z2840 63),Z7537,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z288,(R Z4407 u117 117),Z288,Z288⟩,⟨(R u7 Z1141 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),(R (R Z6748 u4 4) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4740 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R (R Z5668 u106 106) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2431,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2431,Z2431⟩,Z3527⟩,⟨⟨(R u7 Z714 7),(R Z4946 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,(R (R Z5805 u43 43) u107 107),Z1741,Z1741⟩,⟨Z2613,(R Z6997 u28 28),Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R (R Z5331 u43 43) u90 90) u107 107),Z1032,Z1032⟩,⟨Z1963,Z6452,Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z7662,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4475 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R Z5552 u43 43) u107 107),Z1182,Z1182⟩,⟨(R Z2159 u46 46),(R (R Z6768 u4 4) u68 68),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3303 126)⟩,⟨⟨Z609,(R (R (R (R Z4790 u43 43) u76 76) u90 90) u107 107),Z609,Z609⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5710 u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2482,(R (R Z6856 u4 4) u68 68),Z2482,Z2482⟩,Z3593⟩,⟨⟨Z754,(R Z5016 u106 106),Z754,Z754⟩,⟨Z1797,Z5898,Z1797,Z1797⟩,⟨Z2658,Z7081,Z2658,Z2658⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4247,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5361 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6584,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z7744 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4567 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5602,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6795 u4 4) u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3341⟩,⟨⟨Z649,(R Z4842 u76 76),Z649,Z649⟩,⟨Z1644,Z5741,Z1644,Z1644⟩,⟨Z2507,Z6889,Z2507,Z2507⟩,Z3651⟩,⟨⟨Z808,(R Z5200 u90 90),Z808,Z808⟩,⟨Z1832,(R (R Z6001 u4 4) u68 68),Z1832,Z1832⟩,⟨(R u56 Z2678 56),(R Z7253 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R (R (R Z5383 u43 43) u90 90) u107 107),Z1115,Z1115⟩,⟨Z2024,(R (R Z6729 u4 4) u68 68),Z2024,Z2024⟩,⟨Z3105,Z7808,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),Z4643,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5630,Z1447,Z1447⟩,⟨Z2339,(R (R Z6814 u4 4) u68 68),Z2339,Z2339⟩,Z3443⟩,⟨⟨Z687,(R (R (R Z4874 u43 43) u76 76) u107 107),Z687,Z687⟩,⟨(R u65 Z1689 65),(R (R Z5770 u106 106) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2584,(R Z6936 u28 28),Z2584,Z2584⟩,Z3715⟩,⟨⟨(R u65 Z856 65),Z5245,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u68 68),Z6176,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2735,Z7392,Z2735,Z2735⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4043 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R Z5283 u43 43) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6328,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7596 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z292,Z4427,Z292,Z292⟩,⟨(R u7 Z1148 7),Z5513,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z6752 u4 4) u68 68),Z2083,Z2083⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z515 u43 43),(R Z4745 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1546 126),(R (R Z5674 u43 43) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2451 u127 127),(R (R (R Z6843 u4 4) u28 28) u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3534⟩,⟨⟨(R u7 Z722 7),(R Z4969 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R Z5819 u117 117),Z1754,Z1754⟩,⟨Z2632,Z7022,Z2632,Z2632⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4192 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z5342 u90 90) u106 106),Z1046,Z1046⟩,⟨Z1969,Z6484,Z1969,Z1969⟩,⟨(R u121 Z2950 121),(R Z7696 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4520 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5557 u43 43) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2242,(R (R Z6775 u4 4) u68 68),Z2242,Z2242⟩,Z3319⟩,⟨⟨Z621,(R (R (R Z4795 u76 76) u90 90) u117 117),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5717 u43 43) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R (R Z6862 u4 4) u68 68),Z2489,Z2489⟩,Z3613⟩,⟨⟨Z774,(R (R Z5022 u43 43) u107 107),Z774,Z774⟩,⟨(R Z1815 u107 107),(R (R Z5964 u4 4) u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2662,Z7089,Z2662,Z2662⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4271 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),(R Z5366 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),Z6672,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7752 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4590 u43 43) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5610 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,(R (R Z6800 u4 4) u68 68),Z2295,Z2295⟩,Z3378⟩,⟨⟨Z653,(R Z4852 u76 76),Z653,Z653⟩,⟨Z1651,(R (R (R Z5753 u43 43) u106 106) u107 107),Z1651,Z1651⟩,⟨(R u57 Z2524 57),Z6895,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3670⟩,⟨⟨(R u1 Z817 1),Z5222,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,(R (R Z6016 u4 4) u68 68),Z1847,Z1847⟩,⟨(R u56 Z2683 56),(R Z7297 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4300 u90 90) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R (R Z5388 u43 43) u90 90) u107 107),Z1121,Z1121⟩,⟨(R u56 Z2044 56),(R (R Z6734 u4 4) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3115,Z7829,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z431 65),Z4665,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5643 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2346,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2346,Z2346⟩,Z3451⟩,⟨⟨Z693,(R (R Z4885 u76 76) u117 117),Z693,Z693⟩,⟨(R u65 Z1698 65),(R (R Z5784 u106 106) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2589,Z6968,Z2589,Z2589⟩,Z3738⟩,⟨⟨(R u20 Z875 20),(R Z5254 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1893,Z6192,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7450 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4071,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z971 20),Z5292,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1951,(R Z6364 u28 28),Z1951,Z1951⟩,⟨(R u56 Z2888 56),Z7626,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z296,Z4439,Z296,Z296⟩,⟨(R u71 Z1163 71),Z5519,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R (R Z6756 u4 4) u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4768 u76 76) u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5680,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2459,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2459,Z2459⟩,Z3568⟩,⟨⟨(R u71 Z739 71),(R Z4981 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1762 u106 106),(R Z5833 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2643,Z7039,Z2643,Z2643⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4215 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,(R (R Z5348 u90 90) u117 117),Z1054,Z1054⟩,⟨Z1974,Z6504,Z1974,Z1974⟩,⟨(R u121 Z2955 121),(R Z7733 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4548,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5577 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2256,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2256,Z2256⟩,Z3323⟩,⟨⟨Z631,(R (R Z4822 u76 76) u117 117),Z631,Z631⟩,⟨Z1635,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1635,Z1635⟩,⟨Z2498,(R (R Z6867 u4 4) u68 68),Z2498,Z2498⟩,Z3617⟩,⟨⟨Z787,(R (R Z5027 u43 43) u107 107),Z787,Z787⟩,⟨Z1819,(R (R Z5977 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2666,Z7113,Z2666,Z2666⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4276 u90 90) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R (R Z5373 u43 43) u90 90) u106 106) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R (R Z6716 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R Z7760 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4604 u43 43) u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u27 Z1358 27),(R (R Z5617 u43 43) u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6806 u4 4) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R Z673 u30 30),(R (R Z4863 u76 76) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1655,(R (R (R (R Z5757 u43 43) u106 106) u107 107) u117 117),Z1655,Z1655⟩,⟨(R u121 Z2542 121),Z6918,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨(R u65 Z840 65),Z5227,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1855,Z6048,Z1855,Z1855⟩,⟨Z2695,Z7348,Z2695,Z2695⟩,Z3877⟩⟩,⟨⟨⟨Z267,Z4379,Z267,Z267⟩,⟨Z1126,(R (R Z5393 u90 90) u117 117),Z1126,Z1126⟩,⟨Z2057,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2057,Z2057⟩,⟨Z3120,Z7845,Z3120,Z3120⟩⟩,⟨⟨Z452,(R Z4695 u117 117),Z452,Z452⟩,⟨Z1487,Z5655,Z1487,Z1487⟩,⟨(R u126 Z2384 126),(R (R Z6827 u4 4) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3458⟩,⟨⟨Z701,(R Z4927 u106 106),Z701,Z701⟩,⟨(R u65 Z1704 65),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2598,Z6977,Z2598,Z2598⟩,Z3758⟩,⟨⟨Z882,Z5263,Z882,Z882⟩,⟨Z1902,Z6240,Z1902,Z1902⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7502 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4087 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5301,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1956,(R Z6412 u28 28),Z1956,Z1956⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7637,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4452,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5537,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6760 u4 4) u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z553,(R Z4777 u76 76),Z553,Z553⟩,⟨(R Z1600 u91 91),Z5691,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6851 u4 4) u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3574⟩,⟨⟨(R u71 Z746 71),(R Z5002 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),(R Z5853 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2647,Z7067,Z2647,Z2647⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4224,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5354 u43 43) u90 90) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1981 7),Z6524,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R Z7739 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4559 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5598 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2260,(R (R Z6789 u4 4) u68 68),Z2260,Z2260⟩,Z3331⟩,⟨⟨Z641,(R Z4832 u76 76),Z641,Z641⟩,⟨Z1640,Z5730,Z1640,Z1640⟩,⟨Z2503,(R (R Z6876 u4 4) u68 68),Z2503,Z2503⟩,Z3632⟩,⟨⟨Z800,(R Z5052 u117 117),Z800,Z800⟩,⟨Z1824,(R (R (R Z5990 u4 4) u28 28) u68 68),Z1824,Z1824⟩,⟨(R u56 Z2672 56),Z7146,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3859⟩⟩,⟨⟨⟨Z194,(R Z4283 u90 90),Z194,Z194⟩,⟨Z1108,(R (R Z5377 u90 90) u106 106),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R (R Z6720 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7767 u28 28),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4616 u43 43) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5625,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2321 u61 61),(R (R Z6810 u4 4) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3425⟩,⟨⟨Z679,(R (R (R Z4869 u43 43) u76 76) u107 107),Z679,Z679⟩,⟨Z1659,(R (R Z5764 u106 106) u117 117),Z1659,Z1659⟩,⟨Z2560,Z6926,Z2560,Z2560⟩,Z3708⟩,⟨⟨(R u65 Z849 65),(R (R Z5238 u43 43) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u68 68),Z6108,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7375,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨Z271,(R (R Z4388 u43 43) u107 107),Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,(R (R Z6743 u4 4) u68 68),Z2069,Z2069⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z460,(R Z4716 u117 117),Z460,Z460⟩,⟨Z1497,Z5661,Z1497,Z1497⟩,⟨Z2401,(R (R Z6833 u4 4) u68 68),Z2401,Z2401⟩,Z3512⟩,⟨⟨Z705,(R Z4939 u90 90),Z705,Z705⟩,⟨Z1724,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1724,Z1724⟩,⟨Z2608,(R Z6992 u28 28),Z2608,Z2608⟩,Z3763⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5270 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z6256 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7522 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4007 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4019 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5279 u43 43) u107 107),Z917,Z917⟩,⟨Z1928,Z6304,Z1928,Z1928⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7590 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R Z4408 u117 117),Z289,Z289⟩,⟨(R u7 Z1143 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R (R Z6749 u4 4) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3199 126)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4741 u76 76) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R Z5670 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R (R Z6840 u4 4) u28 28) u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3528⟩,⟨⟨(R u7 Z716 7),(R Z4947 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1744,Z1744⟩,⟨Z2619,(R Z7000 u28 28),Z2619,Z2619⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4107 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R (R Z5336 u90 90) u117 117),Z1038,Z1038⟩,⟨Z1965,Z6460,Z1965,Z1965⟩,⟨(R u57 Z2946 57),(R Z7688 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4480 u43 43) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),(R (R Z5553 u43 43) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2160,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2160,Z2160⟩,(R u126 Z3306 126)⟩,⟨⟨Z615,(R (R Z4791 u76 76) u90 90),Z615,Z615⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5712 u106 106),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2485,(R (R Z6858 u4 4) u68 68),Z2485,Z2485⟩,Z3594⟩,⟨⟨Z758,(R (R Z5017 u106 106) u117 117),Z758,Z758⟩,⟨Z1803,Z5918,Z1803,Z1803⟩,⟨Z2659,Z7082,Z2659,Z2659⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4260 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5363 u90 90) u106 106),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6592,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),(R Z7745 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4571 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5603,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z6796 u4 4) u28 28) u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3372⟩,⟨⟨Z650,(R Z4843 u76 76),Z650,Z650⟩,⟨Z1646,(R Z5743 u117 117),Z1646,Z1646⟩,⟨(R u57 Z2509 57),(R Z6891 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨(R Z809 u76 76),(R Z5201 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1835,(R (R Z6004 u4 4) u68 68),Z1835,Z1835⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7254 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R (R (R Z5384 u43 43) u90 90) u107 107),Z1116,Z1116⟩,⟨Z2030,(R (R Z6731 u4 4) u68 68),Z2030,Z2030⟩,⟨Z3106,Z7810,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z427 65),Z4654,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,Z5633,Z1461,Z1461⟩,⟨Z2342,(R (R Z6816 u4 4) u68 68),Z2342,Z2342⟩,Z3445⟩,⟨⟨Z689,(R Z4876 u76 76),Z689,Z689⟩,⟨(R u65 Z1692 65),(R Z5772 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u54 54),Z6940,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3733⟩,⟨⟨Z859,Z5247,Z859,Z859⟩,⟨Z1871,Z6180,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7445 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4056,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z5285,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6340,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7610,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z293,(R Z4431 u106 106),Z293,Z293⟩,⟨(R u7 Z1149 7),Z5514,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R (R Z6753 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4746 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1553,(R (R Z5675 u43 43) u107 107),Z1553,Z1553⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z6844 u4 4) u28 28) u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3563⟩,⟨⟨(R u7 Z723 7),(R (R Z4970 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z5821,Z1757,Z1757⟩,⟨(R Z2635 u59 59),Z7024,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4199,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,(R (R (R Z5343 u43 43) u90 90) u107 107),Z1047,Z1047⟩,⟨Z1971,Z6492,Z1971,Z1971⟩,⟨(R u121 Z2951 121),Z7726,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4523,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5559,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2253,(R (R Z6779 u4 4) u68 68),Z2253,Z2253⟩,Z3320⟩,⟨⟨Z625,(R (R Z4797 u76 76) u90 90),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5718 u43 43) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2490,(R (R Z6863 u4 4) u68 68),Z2490,Z2490⟩,Z3614⟩,⟨⟨Z777,(R (R Z5023 u43 43) u107 107),Z777,Z777⟩,⟨(R Z1816 u107 107),(R (R Z5968 u4 4) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2663,Z7090,Z2663,Z2663⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4272 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5367 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6708,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4591 u43 43) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5612 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2306,(R (R Z6802 u4 4) u68 68),Z2306,Z2306⟩,Z3382⟩,⟨⟨Z654,(R (R (R (R Z4859 u43 43) u76 76) u106 106) u107 107),Z654,Z654⟩,⟨Z1652,(R (R (R Z5754 u43 43) u106 106) u107 107),Z1652,Z1652⟩,⟨(R u57 Z2525 57),Z6896,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3671⟩,⟨⟨(R u1 Z823 1),Z5224,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1849,(R (R Z6020 u4 4) u68 68),Z1849,Z1849⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7308,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3874⟩⟩,⟨⟨⟨Z247,(R Z4307 u90 90),Z247,Z247⟩,⟨Z1123,(R Z5390 u90 90),Z1123,Z1123⟩,⟨(R u56 Z2046 56),(R (R Z6735 u4 4) u68 68),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3117,Z7839,Z3117,Z3117⟩⟩,⟨⟨Z436,Z4667,Z436,Z436⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5648 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2347,(R (R Z6820 u4 4) u68 68),Z2347,Z2347⟩,Z3454⟩,⟨⟨Z696,(R Z4887 u76 76),Z696,Z696⟩,⟨(R u65 Z1700 65),(R (R Z5789 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,(R Z6972 u28 28),Z2590,Z2590⟩,Z3739⟩,⟨⟨(R u20 Z877 20),(R Z5258 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1894,Z6212,Z1894,Z1894⟩,⟨(R u126 Z2815 126),Z7483,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4079,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),Z5293,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1953,Z6380,Z1953,Z1953⟩,⟨(R u56 Z2897 56),Z7630,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z297,Z4442,Z297,Z297⟩,⟨(R u71 Z1165 71),Z5521,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R (R Z6757 u4 4) u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3210 126)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4773 u76 76),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5683 u117 117),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2463,(R (R Z6848 u4 4) u68 68),Z2463,Z2463⟩,Z3569⟩,⟨⟨(R u71 Z740 71),(R (R Z4982 u43 43) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u106 106),Z5838,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2644,Z7053,Z2644,Z2644⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4216 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1060,(R Z5350 u90 90),Z1060,Z1060⟩,⟨Z1975,Z6508,Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R Z7736 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4554 u43 43) u106 106) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5587,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2257,(R (R Z6785 u4 4) u68 68),Z2257,Z2257⟩,Z3324⟩,⟨⟨Z632,(R (R Z4828 u76 76) u106 106),Z632,Z632⟩,⟨Z1637,(R (R Z5723 u43 43) u107 107),Z1637,Z1637⟩,⟨Z2500,(R (R Z6868 u4 4) u68 68),Z2500,Z2500⟩,Z3618⟩,⟨⟨Z788,(R Z5038 u117 117),Z788,Z788⟩,⟨Z1820,(R (R Z5980 u4 4) u68 68),Z1820,Z1820⟩,⟨(R u56 Z2667 56),(R Z7128 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4278 u43 43) u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z5374 u90 90) u106 106),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R (R Z6717 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7762 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4606 u43 43) u107 107) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z5620 u43 43) u107 107),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6807 u4 4) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4864 u76 76) u106 106) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1656,(R (R (R Z5759 u43 43) u106 106) u107 107),Z1656,Z1656⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R u65 Z843 65),(R Z5231 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1858,Z6056,Z1858,Z1858⟩,⟨Z2700,(R Z7357 u28 28),Z2700,Z2700⟩,Z3878⟩⟩,⟨⟨⟨Z268,(R Z4383 u106 106),Z268,Z268⟩,⟨Z1127,(R Z5395 u90 90),Z1127,Z1127⟩,⟨Z2058,(R (R Z6739 u4 4) u68 68),Z2058,Z2058⟩,⟨Z3121,Z7847,Z3121,Z3121⟩⟩,⟨⟨Z453,(R Z4696 u117 117),Z453,Z453⟩,⟨Z1490,Z5656,Z1490,Z1490⟩,⟨(R u126 Z2388 126),(R (R Z6828 u4 4) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3469⟩,⟨⟨Z702,Z4929,Z702,Z702⟩,⟨Z1706,(R (R Z5794 u43 43) u107 107),Z1706,Z1706⟩,⟨Z2599,Z6979,Z2599,Z2599⟩,Z3759⟩,⟨⟨Z897,Z5266,Z897,Z897⟩,⟨Z1908,Z6244,Z1908,Z1908⟩,⟨Z2825,Z7503,Z2825,Z2825⟩,(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4091,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z5303 u117 117),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7638,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4455 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5542 u43 43) u106 106) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R (R Z6762 u4 4) u68 68),Z2145,Z2145⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z559,(R Z4778 u76 76),Z559,Z559⟩,⟨(R (R Z1601 u91 91) u127 127),Z5696,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6852 u4 4) u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3575⟩,⟨⟨(R u71 Z748 71),Z5010,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨Z2648,Z7070,Z2648,Z2648⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4228,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u117 117),(R Z5355 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1984 7),Z6529,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),(R Z7740 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4560 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5599 u43 43) u107 107),Z1235,Z1235⟩,⟨Z2261,(R (R Z6791 u4 4) u68 68),Z2261,Z2261⟩,Z3333⟩,⟨⟨Z644,(R Z4838 u76 76),Z644,Z644⟩,⟨Z1641,Z5732,Z1641,Z1641⟩,⟨Z2504,(R (R Z6877 u4 4) u68 68),Z2504,Z2504⟩,Z3641⟩,⟨⟨Z804,(R Z5196 u90 90),Z804,Z804⟩,⟨Z1826,(R (R (R Z5992 u4 4) u28 28) u68 68),Z1826,Z1826⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7147,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7768 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4623,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5626,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2325,(R (R Z6811 u4 4) u68 68),Z2325,Z2325⟩,Z3433⟩,⟨⟨Z680,(R (R (R Z4870 u43 43) u76 76) u107 107),Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z5766 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6929,Z2576,Z2576⟩,Z3710⟩,⟨⟨(R u65 Z851 65),Z5239,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u68 68),Z6120,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7383,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨Z285,Z4391,Z285,Z285⟩,⟨(R u7 Z1135 7),(R Z5401 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R (R Z6744 u4 4) u68 68),Z2071,Z2071⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z464,(R Z4734 u76 76),Z464,Z464⟩,⟨Z1498,(R (R (R Z5663 u43 43) u106 106) u107 107),Z1498,Z1498⟩,⟨(R u63 Z2404 63),(R (R Z6835 u4 4) u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3515⟩,⟨⟨(R u7 Z707 7),(R Z4941 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R (R Z5800 u43 43) u107 107),Z1726,Z1726⟩,⟨Z2610,(R Z6993 u28 28),Z2610,Z2610⟩,Z3764⟩,⟨⟨(R Z913 u84 84),(R (R Z5273 u106 106) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),Z6268,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7523 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R (R Z4011 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4020 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R Z5280 u43 43) u107 107),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1931,Z6308,Z1931,Z1931⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7594 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z290,Z4415,Z290,Z290⟩,⟨(R u7 Z1145 7),Z5509,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),(R (R Z6750 u4 4) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4742 u43 43) u76 76) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1541 126),(R (R Z5672 u43 43) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),(R (R (R Z6841 u4 4) u28 28) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3530⟩,⟨⟨(R u7 Z719 7),(R (R Z4948 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,(R (R Z5809 u43 43) u107 107),Z1750,Z1750⟩,⟨Z2620,Z7003,Z2620,Z2620⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,(R Z5340 u90 90),Z1041,Z1041⟩,⟨Z1966,Z6472,Z1966,Z1966⟩,⟨(R u57 Z2947 57),(R Z7689 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4491,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5554 u43 43) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2161 u46 46),(R (R Z6770 u4 4) u68 68),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z618,(R (R Z4793 u76 76) u90 90),Z618,Z618⟩,⟨Z1606,(R (R Z5713 u106 106) u117 117),Z1606,Z1606⟩,⟨Z2487,(R (R Z6859 u4 4) u68 68),Z2487,Z2487⟩,Z3595⟩,⟨⟨Z770,(R Z5019 u106 106),Z770,Z770⟩,⟨(R Z1813 u107 107),(R (R Z5956 u4 4) u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2660,(R Z7085 u28 28),Z2660,Z2660⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4263 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R (R Z5364 u43 43) u90 90) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6600,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7747 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4575 u106 106) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5608 u43 43) u106 106) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z6797 u4 4) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3373⟩,⟨⟨Z651,(R (R Z4849 u76 76) u106 106),Z651,Z651⟩,⟨Z1649,Z5745,Z1649,Z1649⟩,⟨(R u57 Z2512 57),Z6893,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3666⟩,⟨⟨Z811,(R (R Z5204 u90 90) u117 117),Z811,Z811⟩,⟨Z1845,(R (R Z6008 u4 4) u68 68),Z1845,Z1845⟩,⟨(R u20 Z2681 20),Z7287,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4298 u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R (R Z5385 u43 43) u90 90) u107 107),Z1118,Z1118⟩,⟨Z2041,(R (R Z6732 u4 4) u68 68),Z2041,Z2041⟩,⟨Z3107,Z7815,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z428 65),(R Z4658 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R Z5634 u117 117),Z1464,Z1464⟩,⟨Z2344,(R (R Z6817 u4 4) u68 68),Z2344,Z2344⟩,Z3446⟩,⟨⟨Z691,(R (R Z4879 u76 76) u117 117),Z691,Z691⟩,⟨(R u65 Z1694 65),(R Z5777 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u54 54),Z6945,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3735⟩,⟨⟨Z864,(R (R Z5249 u43 43) u107 107),Z864,Z864⟩,⟨Z1879,Z6184,Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7446 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4059 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5288 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6356,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2884 56),Z7623,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z294,(R (R Z4435 u43 43) u107 107),Z294,Z294⟩,⟨(R u71 Z1158 71),Z5516,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4747 u76 76) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u27 Z1554 27),(R (R (R Z5676 u43 43) u107 107) u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R (R Z6845 u4 4) u28 28) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3564⟩,⟨⟨(R u71 Z733 71),(R Z4975 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1759 u106 106),(R Z5824 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2640,Z7026,Z2640,Z2640⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z5344 u90 90),Z1049,Z1049⟩,⟨Z1972,(R Z6496 u28 28),Z1972,Z1972⟩,⟨(R u121 Z2953 121),Z7729,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4539 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5562 u117 117),Z1210,Z1210⟩,⟨Z2254,(R (R Z6780 u4 4) u68 68),Z2254,Z2254⟩,Z3321⟩,⟨⟨Z626,(R (R Z4816 u76 76) u106 106),Z626,Z626⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5719 u43 43) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2493,(R (R Z6864 u4 4) u68 68),Z2493,Z2493⟩,Z3615⟩,⟨⟨Z779,(R (R Z5024 u43 43) u107 107),Z779,Z779⟩,⟨(R Z1817 u107 107),(R (R Z5972 u4 4) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2664,Z7103,Z2664,Z2664⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4274 u90 90) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5369 u90 90) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R Z6713 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7754 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4595 u43 43) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1312 u28 28),(R (R Z5613 u106 106) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,(R (R Z6804 u4 4) u68 68),Z2310,Z2310⟩,Z3384⟩,⟨⟨Z657,(R (R Z4861 u76 76) u106 106),Z657,Z657⟩,⟨Z1653,(R (R (R Z5755 u43 43) u106 106) u107 107),Z1653,Z1653⟩,⟨(R u121 Z2535 121),Z6898,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨(R u1 Z828 1),(R Z5225 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1850,(R (R Z6024 u4 4) u68 68),Z1850,Z1850⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7309,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3875⟩⟩,⟨⟨⟨Z263,(R Z4308 u90 90),Z263,Z263⟩,⟨Z1124,(R Z5391 u90 90),Z1124,Z1124⟩,⟨(R u56 Z2047 56),(R (R Z6736 u4 4) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3118,Z7840,Z3118,Z3118⟩⟩,⟨⟨Z440,Z4687,Z440,Z440⟩,⟨Z1484,(R Z5653 u106 106),Z1484,Z1484⟩,⟨(R u126 Z2377 126),(R (R Z6822 u4 4) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3455⟩,⟨⟨Z699,(R (R Z4894 u76 76) u117 117),Z699,Z699⟩,⟨(R u65 Z1701 65),(R (R Z5790 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2592,Z6973,Z2592,Z2592⟩,Z3741⟩,⟨⟨(R u20 Z879 20),(R (R Z5259 u43 43) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1895,Z6224,Z1895,Z1895⟩,⟨(R u126 Z2816 126),Z7489,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4083 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z977 20),(R Z5294 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1954,Z6392,Z1954,Z1954⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7632,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z298,Z4443,Z298,Z298⟩,⟨(R u71 Z1167 71),(R (R Z5523 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R (R Z6758 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 Z3231 63)⟩,⟨⟨Z547,(R (R Z4774 u76 76) u106 106),Z547,Z547⟩,⟨Z1581,Z5685,Z1581,Z1581⟩,⟨Z2472,(R (R Z6849 u4 4) u68 68),Z2472,Z2472⟩,Z3570⟩,⟨⟨(R u71 Z742 71),Z4989,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5843 u117 117),Z1765,Z1765⟩,⟨Z2645,Z7056,Z2645,Z2645⟩,Z3805⟩⟩,⟨⟨⟨Z35,(R (R Z4219 u43 43) u107 107),Z35,Z35⟩,⟨Z1070,(R Z5352 u90 90),Z1070,Z1070⟩,⟨Z1976,Z6512,Z1976,Z1976⟩,⟨(R u121 Z2957 121),(R Z7737 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4555 u43 43) u106 106) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1232 u120 120),(R (R Z5589 u43 43) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2258,(R (R Z6786 u4 4) u68 68),Z2258,Z2258⟩,Z3325⟩,⟨⟨Z635,(R (R (R Z4829 u43 43) u76 76) u107 107),Z635,Z635⟩,⟨Z1638,Z5725,Z1638,Z1638⟩,⟨Z2501,(R (R Z6872 u4 4) u68 68),Z2501,Z2501⟩,Z3619⟩,⟨⟨Z798,Z5040,Z798,Z798⟩,⟨Z1821,(R (R Z5984 u4 4) u68 68),Z1821,Z1821⟩,⟨(R u20 Z2670 20),(R Z7134 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4279 u43 43) u90 90) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z5375 u90 90) u106 106),Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R (R Z6718 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R Z7763 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4607 u43 43) u107 107) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R Z5621 u43 43) u107 107) u117 117),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3390⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4866 u76 76) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1657,(R Z5761 u106 106),Z1657,Z1657⟩,⟨(R u121 Z2548 121),(R Z6922 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1861,Z6060,Z1861,Z1861⟩,⟨Z2706,(R Z7358 u28 28),Z2706,Z2706⟩,Z3879⟩⟩,⟨⟨⟨Z269,(R Z4384 u106 106),Z269,Z269⟩,⟨Z1128,(R Z5397 u90 90),Z1128,Z1128⟩,⟨Z2061,(R (R Z6740 u4 4) u68 68),Z2061,Z2061⟩,⟨Z3123,Z7850,Z3123,Z3123⟩⟩,⟨⟨Z456,Z4704,Z456,Z456⟩,⟨Z1495,Z5658,Z1495,Z1495⟩,⟨(R u126 Z2390 126),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3475⟩,⟨⟨Z703,(R Z4933 u117 117),Z703,Z703⟩,⟨Z1712,(R (R Z5796 u43 43) u107 107),Z1712,Z1712⟩,⟨Z2602,Z6981,Z2602,Z2602⟩,Z3760⟩,⟨⟨Z909,(R (R (R Z5268 u43 43) u106 106) u107 107),Z909,Z909⟩,⟨Z1919,Z6248,Z1919,Z1919⟩,⟨(R u56 Z2826 56),(R Z7512 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5308 u117 117),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1960,Z6424,Z1960,Z1960⟩,⟨(R u57 Z2935 57),(R Z7643 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4463,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5547 u106 106) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R (R Z6763 u4 4) u68 68),Z2151,Z2151⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4780 u76 76) u117 117),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5698 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6854 u4 4) u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5012 u43 43) u106 106) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),(R Z5864 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2649,(R Z7072 u28 28),Z2649,Z2649⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4232,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u117 117),(R Z5356 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),(R Z6536 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7742 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4561 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5600,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2262,(R (R Z6793 u4 4) u68 68),Z2262,Z2262⟩,Z3335⟩,⟨⟨Z646,(R (R Z4839 u76 76) u106 106),Z646,Z646⟩,⟨Z1642,(R Z5734 u117 117),Z1642,Z1642⟩,⟨Z2505,(R (R Z6879 u4 4) u68 68),Z2505,Z2505⟩,Z3644⟩,⟨⟨(R Z805 u76 76),(R (R Z5198 u90 90) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1829,(R (R Z5996 u4 4) u68 68),Z1829,Z1829⟩,⟨(R u20 Z2676 20),Z7168,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R (R Z5380 u90 90) u106 106),Z1113,Z1113⟩,⟨(R u71 Z2022 71),(R (R Z6722 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3102,Z7791,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z421 65),Z4627,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5627,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2334,(R (R Z6812 u4 4) u68 68),Z2334,Z2334⟩,Z3437⟩,⟨⟨Z682,(R (R (R Z4871 u43 43) u76 76) u107 107),Z682,Z682⟩,⟨(R u1 Z1666 1),(R Z5768 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u54 54),Z6931,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3712⟩,⟨⟨(R u65 Z853 65),Z5241,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u68 68),(R Z6132 u28 28),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7390,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3883⟩⟩,⟨⟨⟨Z286,Z4396,Z286,Z286⟩,⟨(R u7 Z1137 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,(R (R Z6745 u4 4) u68 68),Z2074,Z2074⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4737 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1499,(R Z5664 u106 106),Z1499,Z1499⟩,⟨(R u63 Z2411 63),(R (R Z6837 u4 4) u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3519⟩,⟨⟨(R u7 Z710 7),(R (R Z4942 u90 90) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R (R Z5802 u43 43) u107 107),Z1729,Z1729⟩,⟨Z2611,(R Z6995 u28 28),Z2611,Z2611⟩,Z3775⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5275 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z6272,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z2836 63),(R Z7528 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4023 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5281 u43 43) u107 107) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1937,Z6316,Z1937,Z1937⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7595 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z291,Z4416,Z291,Z291⟩,⟨(R u7 Z1146 7),(R (R Z5512 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),(R (R Z6751 u4 4) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u27 Z499 27),(R Z4744 u76 76),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u126 Z1542 126),(R (R Z5673 u43 43) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R (R Z6842 u4 4) u28 28) u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R Z4950 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1751,Z1751⟩,⟨Z2623,Z7019,Z2623,Z2623⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4191 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5341 u90 90),Z1044,Z1044⟩,⟨Z1968,Z6476,Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7695 u28 28),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4519 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2162 u46 46),(R (R Z6772 u4 4) u68 68),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3317⟩,⟨⟨Z620,(R (R Z4794 u76 76) u90 90),Z620,Z620⟩,⟨Z1614,(R Z5715 u106 106),Z1614,Z1614⟩,⟨Z2488,(R (R Z6861 u4 4) u68 68),Z2488,Z2488⟩,Z3596⟩,⟨⟨Z771,(R (R Z5021 u43 43) u107 107),Z771,Z771⟩,⟨Z1814,(R (R Z5960 u4 4) u68 68),Z1814,Z1814⟩,⟨Z2661,Z7086,Z2661,Z2661⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4266 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5365 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6652,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4583 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5609 u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6799 u4 4) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3376⟩,⟨⟨Z652,(R (R (R Z4850 u43 43) u76 76) u107 107),Z652,Z652⟩,⟨Z1650,(R Z5748 u117 117),Z1650,Z1650⟩,⟨(R u57 Z2518 57),Z6894,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668⟩,⟨⟨(R u1 Z814 1),(R Z5206 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1846,(R (R Z6012 u4 4) u68 68),Z1846,Z1846⟩,⟨(R u20 Z2682 20),Z7295,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4299 u90 90) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R (R (R Z5386 u43 43) u90 90) u107 107) u117 117),Z1119,Z1119⟩,⟨(R u56 Z2042 56),(R (R Z6733 u4 4) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3114,Z7817,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z430 65),(R Z4659 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5639 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2345,(R (R Z6818 u4 4) u68 68),Z2345,Z2345⟩,Z3447⟩,⟨⟨Z692,(R Z4883 u76 76),Z692,Z692⟩,⟨(R u65 Z1695 65),(R (R Z5779 u106 106) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2587,(R Z6949 u28 28),Z2587,Z2587⟩,Z3737⟩,⟨⟨Z869,Z5250,Z869,Z869⟩,⟨Z1888,Z6188,Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7448 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4060 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),Z5290,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6360,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u56 Z2885 56),Z7625,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z295,(R (R Z4436 u43 43) u107 107),Z295,Z295⟩,⟨(R u71 Z1161 71),(R Z5517 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),(R (R Z6755 u4 4) u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4749 u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u63 Z1557 63),(R (R Z5678 u43 43) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2454,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2454,Z2454⟩,Z3566⟩,⟨⟨(R u71 Z736 71),Z4977,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u106 106),(R Z5828 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2642,Z7035,Z2642,Z2642⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R Z5345 u90 90),Z1051,Z1051⟩,⟨Z1973,Z6500,Z1973,Z1973⟩,⟨(R u121 Z2954 121),Z7731,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4547,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5573 u117 117),Z1222,Z1222⟩,⟨Z2255,(R (R Z6782 u4 4) u68 68),Z2255,Z2255⟩,Z3322⟩,⟨⟨Z628,(R (R (R Z4817 u43 43) u76 76) u107 107),Z628,Z628⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5720 u43 43) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R (R Z6865 u4 4) u68 68),Z2495,Z2495⟩,Z3616⟩,⟨⟨Z782,(R (R (R Z5025 u43 43) u107 107) u117 117),Z782,Z782⟩,⟨Z1818,(R (R Z5976 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2665,Z7105,Z2665,Z2665⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4275 u90 90) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5371 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R (R Z6715 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7759 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4599 u43 43) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5615 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,(R (R Z6805 u4 4) u68 68),Z2313,Z2313⟩,Z3385⟩,⟨⟨Z663,(R (R Z4862 u76 76) u106 106),Z663,Z663⟩,⟨Z1654,(R (R (R Z5756 u43 43) u106 106) u107 107),Z1654,Z1654⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨(R u1 Z830 1),(R (R Z5226 u43 43) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1852,(R (R Z6028 u4 4) u68 68),Z1852,Z1852⟩,⟨Z2694,Z7338,Z2694,Z2694⟩,Z3876⟩⟩,⟨⟨⟨Z265,Z4371,Z265,Z265⟩,⟨Z1125,(R Z5392 u90 90),Z1125,Z1125⟩,⟨Z2052,(R (R Z6737 u4 4) u68 68),Z2052,Z2052⟩,⟨Z3119,Z7843,Z3119,Z3119⟩⟩,⟨⟨Z450,Z4688,Z450,Z450⟩,⟨Z1485,(R (R Z5654 u43 43) u107 107),Z1485,Z1485⟩,⟨(R u126 Z2382 126),(R (R Z6825 u4 4) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3456⟩,⟨⟨Z700,(R Z4921 u90 90),Z700,Z700⟩,⟨(R u65 Z1703 65),(R (R Z5791 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2593,Z6976,Z2593,Z2593⟩,Z3756⟩,⟨⟨Z881,Z5261,Z881,Z881⟩,⟨Z1899,Z6236,Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z7492,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z983 20),Z5296,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1955,Z6408,Z1955,Z1955⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7633 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4447,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5532 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R (R Z6759 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z550,(R (R (R Z4775 u43 43) u76 76) u107 107),Z550,Z550⟩,⟨Z1582,(R Z5689 u117 117),Z1582,Z1582⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6850 u4 4) u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),(R (R Z4993 u43 43) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,(R Z5848 u117 117),Z1768,Z1768⟩,⟨Z2646,(R Z7058 u28 28),Z2646,Z2646⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4220 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),(R (R Z5353 u90 90) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z6516,Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z7738 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R Z4558 u106 106),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5594 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2259,(R (R Z6788 u4 4) u68 68),Z2259,Z2259⟩,Z3328⟩,⟨⟨Z637,(R Z4831 u76 76),Z637,Z637⟩,⟨Z1639,(R Z5728 u117 117),Z1639,Z1639⟩,⟨Z2502,(R (R Z6874 u4 4) u68 68),Z2502,Z2502⟩,Z3620⟩,⟨⟨Z799,(R Z5047 u117 117),Z799,Z799⟩,⟨Z1823,(R (R Z5988 u4 4) u68 68),Z1823,Z1823⟩,⟨(R u56 Z2671 56),(R Z7136 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4280 u43 43) u90 90) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R (R Z5376 u90 90) u106 106),Z1106,Z1106⟩,⟨(R u71 Z2018 71),(R (R Z6719 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7765 u28 28),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4608 u43 43) u107 107) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5623 u43 43) u107 107),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6809 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3420⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4868 u43 43) u76 76) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1658,(R Z5763 u106 106),Z1658,Z1658⟩,⟨(R Z2556 u117 117),Z6923,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3707⟩,⟨⟨(R u65 Z847 65),(R Z5237 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1865,Z6080,Z1865,Z1865⟩,⟨(R (R Z2714 u84 84) u120 120),Z7365,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨Z270,(R (R Z4387 u43 43) u107 107),Z270,Z270⟩,⟨Z1129,(R Z5398 u90 90),Z1129,Z1129⟩,⟨Z2067,(R (R Z6741 u4 4) u68 68),Z2067,Z2067⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z459,(R Z4715 u117 117),Z459,Z459⟩,⟨Z1496,(R Z5659 u117 117),Z1496,Z1496⟩,⟨(R u126 Z2394 126),(R (R Z6830 u4 4) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3510⟩,⟨⟨Z704,(R Z4938 u90 90),Z704,Z704⟩,⟨Z1723,(R (R Z5797 u43 43) u107 107),Z1723,Z1723⟩,⟨Z2607,(R Z6982 u28 28),Z2607,Z2607⟩,Z3762⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5269 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6252,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7518,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5330 u90 90) u106 106),Z1023,Z1023⟩,⟨Z1962,Z6448,Z1962,Z1962⟩,⟨(R u57 Z2936 57),(R Z7651 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4464,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5549 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u46 46),(R (R Z6764 u4 4) u68 68),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3302 126)⟩,⟨⟨Z599,(R (R Z4785 u76 76) u90 90),Z599,Z599⟩,⟨(R Z1603 u127 127),(R Z5703 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2481,(R (R Z6855 u4 4) u68 68),Z2481,Z2481⟩,Z3591⟩,⟨⟨(R u71 Z751 71),(R Z5015 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),Z5878,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2655,Z7076,Z2655,Z2655⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z5359 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6580,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7743 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4563 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5601,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,(R (R Z6794 u4 4) u68 68),Z2285,Z2285⟩,Z3337⟩,⟨⟨Z647,(R (R (R Z4840 u43 43) u76 76) u107 107),Z647,Z647⟩,⟨Z1643,Z5736,Z1643,Z1643⟩,⟨Z2506,(R (R Z6883 u4 4) u68 68),Z2506,Z2506⟩,Z3645⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5199 u43 43) u90 90) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1830,(R (R Z6000 u4 4) u68 68),Z1830,Z1830⟩,⟨(R u56 Z2677 56),Z7203,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4288 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R (R Z5382 u43 43) u90 90) u107 107),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R (R Z6725 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3103,Z7793,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z422 65),Z4641,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5628 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2336,(R (R Z6813 u4 4) u68 68),Z2336,Z2336⟩,Z3441⟩,⟨⟨Z683,(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5769 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u54 54),Z6934,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3713⟩,⟨⟨(R u65 Z854 65),(R Z5243 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1869 u68 68),Z6172,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2731,Z7391,Z2731,Z2731⟩,Z3884⟩⟩,⟨⟨⟨Z287,(R Z4405 u117 117),Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z5406 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),(R (R Z6746 u4 4) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4738 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R Z5665 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2429,(R (R Z6838 u4 4) u68 68),Z2429,Z2429⟩,Z3524⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4943 u43 43) u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1736,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1736,Z1736⟩,⟨Z2612,(R Z6996 u28 28),Z2612,Z2612⟩,Z3776⟩,⟨⟨(R Z915 u90 90),(R (R Z5277 u43 43) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,Z6292,Z1924,Z1924⟩,⟨(R u63 Z2839 63),(R Z7530 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25477 ok25477)
