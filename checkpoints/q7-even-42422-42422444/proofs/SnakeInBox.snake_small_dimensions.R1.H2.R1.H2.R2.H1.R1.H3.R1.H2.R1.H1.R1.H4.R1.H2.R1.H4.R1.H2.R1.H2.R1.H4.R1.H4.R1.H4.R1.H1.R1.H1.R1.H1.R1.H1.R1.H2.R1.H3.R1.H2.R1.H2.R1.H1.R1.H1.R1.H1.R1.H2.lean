import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 855785095008075808) (lf 57349)) (node (lf 53328528793629) (lf 918820091662532636) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695665) (lf 1116992771199942710) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 138002266783818) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 11543830572) (lf 127555698212902) (lf 221195)) (node (lf 127005338427555) (lf 12483117114) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964745) (lf 1117002666804428872) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 7305649318299359805448) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 900822189384204346) (lf 130857454469230) (lf 11879587985)) (node (lf 12819226795) (lf 7379535393577343860780) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 16846143605) (lf 14966972615) (lf 14966972615)) (node (lf 3285391) (lf 7453232280287582666764) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 125351439925259) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 123151745466420) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1130494776270176282) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 6494001593950499291158) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3359091) (lf 6494001601647080685604) (lf 1204359)) (node (lf 12953329821) (lf 9150593952646429409308) (lf 12953329821) (lf 12953329821)) (node (lf 15235326147) (lf 102261695627322) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 122059079196742) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112710479126669) (lf 1106006) (lf 855785095679164458) (lf 112710479126669)) (node (lf 102816082649251) (lf 13422641224) (lf 102816082649251) (lf 102816082649251)) (node (lf 15638012041) (lf 1008918473160212556) (lf 15638012041) (lf 15638012041)) (node (lf 974903) (lf 7453277314084833198088) (lf 974903) (lf 974903))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 8781541999571487998020) (lf 14161240211)) (node (lf 864788446912544912) (lf 9150503889449974857772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1130522262853320712) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 127555697999884) (lf 3293453) (lf 3293453))) (node (node (lf 837755303000948874) (lf 125354795368476) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 9224227823600260169882) (lf 7379535399074901999670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556802080) (lf 1130500274231050272) (lf 193520556802080) (lf 193520556802080)) (node (lf 3350935) (lf 8781505945485701529622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 999895885305741348) (lf 2483134469)) (node (lf 11208532131) (lf 11543593004) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 918839882871832640) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960495) (lf 5534689829625983565832) (lf 7449960495) (lf 7449960495))) (node (node (lf 385055) (lf 900814492802809900) (lf 999903582692556848) (lf 385055)) (node (lf 97318390292621) (lf 15435874394) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 1026943867054456918) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303956185273) (lf 999906878543134728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256777031044682629126) (lf 112157300195339) (lf 127558248759384) (lf 10256777031044682629126)) (node (lf 1387172460461703204) (lf 1035922479409578028) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48934106587207) (lf 1130514566540247052) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326231) (lf 999881590580625428) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397517) (lf 85769020932124) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 864791191127326774) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181459491) (lf 138003608797220) (lf 7181459491) (lf 7181459491)) (node (lf 3457353) (lf 7305649328194964455450) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 85771235524636) (lf 127558248333348) (lf 188423)) (node (lf 125905692565667) (lf 109963377180726) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 1116998268757950528) (lf 56630687899719) (lf 56630687899719)) (node (lf 3014704) (lf 6051225685288554807304) (lf 3014704) (lf 3014704))) (node (node (lf 1695919) (lf 6040223755) (lf 122058542874686) (lf 1695919)) (node (lf 1433647) (lf 94564040212524) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 136347495776346) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754267504828) (lf 7453178237092054122508) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10805747849) (lf 126452897726554) (lf 10805747849) (lf 10805747849)) (node (lf 101717107859607) (lf 105559156588596) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 1130488178931875862) (lf 15101272265) (lf 15101272265)) (node (lf 3227943) (lf 999907978860085268) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 837755299711893532) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 1008906378532274230) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474179749) (lf 1130507971483648042) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359067) (lf 1044943975536443418) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548869) (lf 3391851) (lf 999903581618815008) (lf 548869)) (node (lf 53330676293649) (lf 8486421093999130017820) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595545760) (lf 864793389076840506) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076843046387410583718) (lf 1130512370872401982) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269899) (lf 425995) (lf 7305793449980110340134) (lf 1269899)) (node (lf 1035923583015338118) (lf 12885606464) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 8412724213885960978504) (lf 128106595147973) (lf 128106595147973)) (node (lf 1728691) (lf 1044925282630533128) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 102261695397895) (lf 7969885257028256448574) (lf 1543675923)) (node (lf 16040583343) (lf 864785692495446060) (lf 16040583343) (lf 16040583343)) (node (lf 15101190349) (lf 1130485978969063432) (lf 15101190349) (lf 15101190349)) (node (lf 3482023) (lf 7969759128750899150860) (lf 3482023) (lf 3482023))) (node (node (lf 50031738740763) (lf 136347495776267) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 123151745499188) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510321741) (lf 138001058578458) (lf 6510321741) (lf 6510321741)) (node (lf 3473717) (lf 7231916392896497319958) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3375481) (lf 828755800930730020) (lf 1335435)) (node (lf 123708011454621) (lf 1116978477548781596) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 1035930175722438714) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 122059347632202) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552835717) (lf 15033491552) (lf 7453367404769078444074) (lf 112711552835717)) (node (lf 837764100167843978) (lf 125358016593996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 50033081294923) (lf 1117004865827717196) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130743) (lf 8781442887394336833544) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465157) (lf 109957203165195) (lf 1044953873959813188) (lf 29139004465157)) (node (lf 3691421747) (lf 94565114232876) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 1130534357481406472) (lf 6107586627) (lf 6107586627)) (node (lf 3260687) (lf 1044939576550342668) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 6715389547731715719196) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 8264979114614571089974) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179297) (lf 1130512368859136032) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473729) (lf 7969885235038023893014) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 127555698196516) (lf 9463472261)) (node (lf 11476983971) (lf 12885426228) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 8486421113790339317824) (lf 112713432342661) (lf 112713432342661)) (node (lf 909359) (lf 828743704423596040) (lf 909359) (lf 909359))) (node (node (lf 1187975) (lf 94564040146955) (lf 7969885249331675054128) (lf 1187975)) (node (lf 130303739125901) (lf 126458870415456) (lf 130303739125901) (lf 130303739125901)) (node (lf 113263322349706) (lf 125351439925334) (lf 113263322349706) (lf 113263322349706)) (node (lf 1153058410315186360) (lf 999917873659576328) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 123151745466379) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 918834384642424884) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788950) (lf 1130534357749841932) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3277083) (lf 999883789603913748) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 7379517370382741323804) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 900819987072614454) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 1130500274633703462) (lf 15369789603) (lf 15369789603)) (node (lf 3375437) (lf 7453250302382673575962) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 85767678558219) (lf 828759099599880230) (lf 1237127)) (node (lf 1026915284114751620) (lf 123157516910646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 9150593972437638709312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 7010456377123196321800) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 136348770959412) (lf 972885284000301124) (lf 2214731789)) (node (lf 7449485359) (lf 1116987273641361452) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 1035951066711900256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 25636552766) (lf 828750301761896460) (lf 25636552766) (lf 25636552766))) (node (node (lf 14563844233) (lf 7114276875) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322647) (lf 1116998268757737524) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777865) (lf 1130496975025029142) (lf 1777865) (lf 1777865)) (node (lf 3195179) (lf 7305604289999667413014) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 864776896133988380) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 1026920777310224438) (lf 175926223028256) (lf 175926223028256)) (node (lf 1044961022799544484) (lf 138003608846378) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490139) (lf 6493992592248802672672) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548899) (lf 3539307) (lf 7969885240535582031904) (lf 548899)) (node (lf 10625756967207516225552) (lf 85769021210652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1597507) (lf 9150449853951027707962) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 138003609010238) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 42333143932933) (lf 12482723851) (lf 1044943976341749798) (lf 42333143932933)) (node (lf 58827831877675) (lf 126456722931776) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125705) (lf 9150611991234194735176) (lf 119310502125705) (lf 119310502125705)) (node (lf 958517) (lf 1044926382142177288) (lf 958517) (lf 958517))) (node (node (lf 82814444134824463330082835) (lf 918839882200645643) (lf 8781560010671462629438) (lf 82814444134824463330082835)) (node (lf 4362477613) (lf 900814489246040108) (lf 4362477613) (lf 4362477613)) (node (lf 15101173905) (lf 1130494775062216712) (lf 15101173905) (lf 15101173905)) (node (lf 3227913) (lf 7305703363693911605260) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 100066027552796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105016045559963) (lf 136347495645236) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160269275294) (lf 1130514567479771162) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 1044931880639922198) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3473785) (lf 7969759141945038684196) (lf 1597603)) (node (lf 1335331) (lf 105564659515436) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1035930175990972474) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 16846225630) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 1106026) (lf 882806693846089776) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 737366) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 9150593979034708475980) (lf 58829979623499) (lf 58829979623499)) (node (lf 1693419988264583256) (lf 972878683709308936) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220755) (lf 1117002667811340360) (lf 1044953874094030918) (lf 1220755)) (node (lf 3959840803) (lf 1035922479141044268) (lf 3959840803) (lf 3959840803)) (node (lf 14564352197) (lf 1130491476795719692) (lf 14564352197) (lf 14564352197)) (node (lf 3178773) (lf 1044943974596919308) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521685) (lf 9150359765465805717532) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 1130534359092019232) (lf 15101272225) (lf 15101272225)) (node (lf 3195205) (lf 1044953870872805398) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 8781532974780047196196) (lf 10000375941)) (node (lf 15235113123) (lf 737332) (lf 15235113123) (lf 15235113123)) (node (lf 13758931077) (lf 1008911876090413120) (lf 13758931077) (lf 13758931077)) (node (lf 16040902862) (lf 6051207670890045292552) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302667) (lf 94567328989228) (lf 999917876343930928) (lf 1302667)) (node (lf 103915460010125) (lf 15301689444) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688525) (lf 1035951066443415642) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056379) (lf 828743704692031500) (lf 2056379) (lf 2056379))) (node (node (lf 10134659209) (lf 7114244107) (lf 10134659209) (lf 10134659209)) (node (lf 65425170161687) (lf 1026920777309929524) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769431) (lf 1130494775867523092) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178785) (lf 6494001592850987663380) (lf 3178785) (lf 3178785))) (node (node (lf 846764701413228692) (lf 8412535038512355262492) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691372703) (lf 9150485880549023481910) (lf 106115691372703) (lf 106115691372703)) (node (lf 55531981545509) (lf 1130512369261789222) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 891813891624452122) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188959098322862084) (lf 1026906486276390940) (lf 1044931881713664038) (lf 1188959098322862084)) (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 1116998268758081600) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811059) (lf 999883788798607368) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 100061598367751) (lf 122059079745606) (lf 3288604689)) (node (lf 4228243495) (lf 819749695953223724) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1117018059967381604) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 828752500785184780) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139169) (lf 136347495645195) (lf 14564139169) (lf 14564139169)) (node (lf 9076626847213796245654) (lf 109958276907060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 1130511268676403222) (lf 16711950553) (lf 16711950553)) (node (lf 3375405) (lf 7010483406417541988374) (lf 3375405) (lf 3375405))) (node (node (lf 12819095707) (lf 8486367050803601473564) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 8412724203990356328502) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 1130507971886301232) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 7969741125347505913888) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1044953871543894048) (lf 1204357)) (node (lf 123705863954589) (lf 85769021243420) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644359235) (lf 8412634134196832010298) (lf 6644359235) (lf 6644359235)) (node (lf 136355080093924) (lf 138003609059396) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 12886040640) (lf 828759099868315690) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 13422510152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 1008918473160179788) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 828759097586614280) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1008911876090232843) (lf 1071984267414585406) (lf 14161191059)) (node (lf 106114751766673) (lf 918828887755554860) (lf 106114751766673) (lf 106114751766673)) (node (lf 113263389507728) (lf 1130507969201946632) (lf 113263389507728) (lf 113263389507728)) (node (lf 3178765) (lf 8781442889593360089100) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 112160655638556) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029098) (lf 125351439925300) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14966964382) (lf 1130534358689366042) (lf 14966964382) (lf 14966964382)) (node (lf 3506491) (lf 127555698081814) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 7231916400593078714404) (lf 1409359877)) (node (lf 3422871587) (lf 11543461932) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 8265042170506912530496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 138004683096174) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 16644137080) (lf 122058140155952) (lf 253969)) (node (lf 1351106279510458380) (lf 868438) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291179273090748661770) (lf 1117004865827848268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 141303956299993) (lf 7305766411889671651336) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1220741) (lf 112159514902604) (lf 1071984267951456326) (lf 1220741)) (node (lf 12282388627) (lf 1008900881645305900) (lf 12282388627) (lf 12282388627)) (node (lf 14497235092) (lf 1130500272888872972) (lf 14497235092) (lf 14497235092)) (node (lf 3211543) (lf 999917873928011788) (lf 3211543) (lf 3211543))) (node (node (lf 10478164982626875817996) (lf 918820090991247388) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4362592315) (lf 864791190053584950) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 138001058660388) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7010483408616565243930) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 7969903257133114802212) (lf 13221666949)) (node (lf 55528894341157) (lf 868404) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1008911876090445888) (lf 1630279) (lf 1630279)) (node (lf 131407076245678) (lf 7305586267904576503816) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 102263641554996) (lf 1071984266475061296) (lf 1433735)) (node (lf 8707655931444491223180) (lf 16643981418) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1495245658989821964) (lf 125351439925338) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 2056381) (lf 6125012663782550487052) (lf 2056381) (lf 2056381))) (node (node (lf 14563942551) (lf 123151745499147) (lf 14563942551) (lf 14563942551)) (node (lf 101717107957927) (lf 1116994970222805044) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346977352) (lf 1130512368053829652) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3195173) (lf 855785094202769428) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 7379535384781250838556) (lf 1302559) (lf 1302559)) (node (lf 864796144299327662) (lf 8486421108292781178934) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1603345245796859940) (lf 138004279902246) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3178841) (lf 7231979445490303877146) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13490069641) (lf 85771235967004) (lf 891813892429758502) (lf 13490069641)) (node (lf 10847144912192639614982) (lf 12482986042) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 8486421118188385828936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023651) (lf 1044923083607244808) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 100064887128118) (lf 122060287705176) (lf 1187981)) (node (lf 11879702695) (lf 8486322023603420708908) (lf 11879702695) (lf 11879702695)) (node (lf 1958095) (lf 137999716098084) (lf 1958095) (lf 1958095)) (node (lf 3195139) (lf 1044925282898968588) (lf 3195139) (lf 3195139))) (node (node (lf 972878685320429716) (lf 123154362876000) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 136902151184567) (lf 1008918473160097844) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558296054712647754) (lf 138004279771158) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3522861) (lf 6493992586751244533782) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 900805693421453340) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 8486529194683838267446) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 138003608895536) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375461) (lf 7305703374689027883040) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 90117) (lf 3408231) (lf 972878685319921696) (lf 90117)) (node (lf 53330676293663) (lf 918820091930968092) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 7379562422871689527354) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394310) (lf 16846143672) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 352267) (lf 11543085067) (lf 1071957877524906022) (lf 352267)) (node (lf 127005875298467) (lf 136351925076026) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 1026930672914874440) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056371) (lf 7453223270889304653832) (lf 2056371) (lf 2056371))) (node (node (lf 1319057) (lf 102263641784378) (lf 7305793463174249873470) (lf 1319057)) (node (lf 16040452267) (lf 837764095804915756) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 138004682154094) (lf 16040714439) (lf 16040714439)) (node (lf 3293443) (lf 7969741114352389636108) (lf 3293443) (lf 3293443))) (node (node (lf 32437539397651) (lf 126450951569419) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576115739) (lf 125351037157428) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321755) (lf 765696606900404250) (lf 6510321755) (lf 6510321755)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335431) (lf 3391859) (lf 828753601907441700) (lf 1335431)) (node (lf 15100813469) (lf 1026906484061798428) (lf 15100813469) (lf 15100813469)) (node (lf 13624729795) (lf 1116994970223034426) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801067) (lf 138003609075782) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112711552868493) (lf 704523) (lf 909828291207708714) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 136352864600136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107668906121) (lf 1026932871938129996) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798679) (lf 7969786148149640167432) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 918844284475113544) (lf 7969903274725300846660) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 94564040491052) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107619411) (lf 122054918447112) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 7453340366678639755276) (lf 3162383) (lf 3162383))) (node (node (lf 837756402512576650) (lf 126454307012636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559227) (lf 7527109351664846848054) (lf 12953559227) (lf 12953559227)) (node (lf 193520556769312) (lf 138001058627616) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375425) (lf 7305793441184017317910) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 1044931881579446308) (lf 4630618117)) (node (lf 11476967587) (lf 136350985551916) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 918839883140268096) (lf 15369543875) (lf 15369543875)) (node (lf 909415) (lf 5682263782215928414216) (lf 909415) (lf 909415))) (node (node (lf 647215) (lf 918828887084204043) (lf 1044939578966261808) (lf 647215)) (node (lf 130304007577771) (lf 868442) (lf 130304007577771) (lf 130304007577771)) (node (lf 927853687049044106) (lf 1035951066443415638) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303956054201) (lf 1044942874816839688) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256777044238822162438) (lf 9060434006) (lf 1071984269159415896) (lf 10256777044238822162438)) (node (lf 1387172460461703188) (lf 1116987273641803820) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48934106488855) (lf 122055186882572) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 828747003763834900) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638235) (lf 1116978477548339228) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341815) (lf 9150449851752004452406) (lf 4228341815) (lf 4228341815)) (node (lf 106993846205060452603936802) (lf 1071946879120293924) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3195211) (lf 828753601236353050) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 819740903416971292) (lf 1071978768111616036) (lf 319495)) (node (lf 125905692565637) (lf 112162400469046) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 8412724209487914467392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974965) (lf 6272586614173472079880) (lf 974965) (lf 974965))) (node (node (lf 7600842271574581133446) (lf 9328869428) (lf 127556101013566) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 1008900880973856812) (lf 3288719403) (lf 3288719403)) (node (lf 15906480325) (lf 8486529217773582450784) (lf 15906480325) (lf 15906480325)) (node (lf 7986864191) (lf 999883789067042828) (lf 7986864191) (lf 7986864191))) (node (node (lf 12416458901) (lf 126450683035659) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 1008911876090232884) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 1130491477466808342) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 999917874464882708) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 9150422815860589019164) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 1026920777310191670) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 1130511270018580522) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 999917874867535898) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3441003) (lf 1044939577892519968) (lf 155659)) (node (lf 10625612834976808796176) (lf 918820093004709916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602264933595480224) (lf 8412580091001303466042) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266164902) (lf 1130514569895690302) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 1138740) (lf 7969876236634862157862) (lf 1400971)) (node (lf 1035927981061849222) (lf 12885639232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270279) (lf 1008916274808094792) (lf 14564270279) (lf 14564270279)) (node (lf 1126035161941164210) (lf 6272640657369000624136) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1812111379) (lf 102261695397899) (lf 999907981678657598) (lf 1812111379)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 15101190345) (lf 1130488177992351752) (lf 15101190345) (lf 15101190345)) (node (lf 3383707) (lf 999892585160196108) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 136348770959466) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814563866) (lf 125351037190196) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510321693) (lf 1130507970409906202) (lf 6510321693) (lf 6510321693)) (node (lf 3522869) (lf 7305703369191469744150) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3408249) (lf 7010528450110397169700) (lf 1597579)) (node (lf 15100813457) (lf 11543150636) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 102261695660090) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 138003609108554) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552966797) (lf 15301927012) (lf 7969876238833885413418) (lf 112711552966797)) (node (lf 837765199679471754) (lf 126457528238156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829174317131) (lf 8412724216084984234060) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781943) (lf 855785093397463048) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931262867980292) (lf 109960491647048) (lf 1071984267817238596) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 1116987273641639980) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 1130484879725854732) (lf 6107586579) (lf 6107586579)) (node (lf 3293455) (lf 7305793435686459179020) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 7527046286976412385308) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 8412553067204515938358) (lf 12953559197) (lf 12953559197)) (node (lf 17248821471) (lf 1130514567882424352) (lf 17248821471) (lf 17248821471)) (node (lf 3522881) (lf 999907978994302998) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 7305766427282834440228) (lf 10000343173)) (node (lf 12013854883) (lf 13422362676) (lf 12013854883) (lf 12013854883)) (node (lf 15369576645) (lf 918839884214009920) (lf 15369576645) (lf 15369576645)) (node (lf 7449960551) (lf 7969660047360073564168) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302673) (lf 94567328858156) (lf 999907980739133488) (lf 1302673)) (node (lf 97318390243469) (lf 15033253984) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1117018059967332438) (lf 1679437) (lf 1679437)) (node (lf 1153058410315055288) (lf 1044953869933281288) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12282224791) (lf 123154631229526) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680279) (lf 100061329932340) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104419007622332438) (lf 1130485979774369812) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3375389) (lf 828750302298767380) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 7527091322972686172188) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405487) (lf 8265042165009354391606) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 138001058676774) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 7305703371390492999706) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1368199) (lf 85767946993675) (lf 7231916401692590342182) (lf 1368199)) (node (lf 125355399856260) (lf 125356540198966) (lf 125355399856260) (lf 125355399856260)) (node (lf 113812943986883) (lf 8486529200181396406336) (lf 113812943986883) (lf 113812943986883)) (node (lf 974931) (lf 7305604282303086018568) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 900819990092513334) (lf 122058945527876) (lf 3288473613)) (node (lf 3154468903) (lf 6863008545114027376684) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 9150621011627589025888) (lf 1695823) (lf 1695823)) (node (lf 25636487230) (lf 7453205258689818394636) (lf 25636487230) (lf 25636487230))) (node (node (lf 14564139157) (lf 9329000538) (lf 14564139157) (lf 14564139157)) (node (lf 7010591510958326464662) (lf 109956934729780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040025) (lf 1130500273559961622) (lf 2040025) (lf 2040025)) (node (lf 3244331) (lf 7969687076654419230742) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 864776896402423836) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 1035927976699183158) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1062975421309026468) (lf 138004279935018) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539291) (lf 7305649331493499338784) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 999907979665391648) (lf 77978150488493595035746308)) (node (lf 10625756967207516209168) (lf 1116978477548617756) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4765294659) (lf 9150485882748046737466) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 138004280098878) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217674757) (lf 12483387450) (lf 999917875672842278) (lf 42334217674757)) (node (lf 90067113590792198824411146) (lf 12885770304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147913) (lf 1035937872572366920) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023543) (lf 6494019600652427411464) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 105562176667712) (lf 999917877283455038) (lf 10134659219)) (node (lf 4362477585) (lf 900814489514475564) (lf 4362477585) (lf 4362477585)) (node (lf 15101141137) (lf 1130496974085505032) (lf 15101141137) (lf 15101141137)) (node (lf 3260681) (lf 7453277316283856453644) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 102265050841116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399583387) (lf 1026943867054456884) (lf 103916399583387) (lf 103916399583387)) (node (lf 15034212510) (lf 122056126406682) (lf 15034212510) (lf 15034212510)) (node (lf 3391803) (lf 8781442895090918227990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 1044928583044513828) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 109962706092076) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755778) (lf 1116994970223198266) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676909) (lf 130856782831726) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 1138794) (lf 891813893100847152) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 15033172054) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979639883) (lf 8486529206778466173004) (lf 58829979639883) (lf 58829979639883)) (node (lf 206716307161204) (lf 122058139828232) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312403) (lf 112159246434380) (lf 8781623065464292442182) (lf 10537312403)) (node (lf 3959840787) (lf 94565114265644) (lf 3959840787) (lf 3959840787)) (node (lf 14161584277) (lf 1130493675819008012) (lf 14161584277) (lf 14161584277)) (node (lf 3195157) (lf 7969903243938975268876) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521677) (lf 819740897712701468) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738356244535) (lf 7379562420672666271798) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821409) (lf 1130494776941264932) (lf 17248821409) (lf 17248821409)) (node (lf 3227973) (lf 127558248218646) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 15033172020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 1026926274868330560) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040902830) (lf 6124994647185017716744) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 1044953872617635888) (lf 1433739)) (node (lf 130303739076749) (lf 136354743648356) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 123152416637018) (lf 51132458639373) (lf 51132458639373)) (node (lf 25502318684) (lf 999880490532110348) (lf 25502318684) (lf 25502318684))) (node (node (lf 12416376981) (lf 9329000534) (lf 12416376981) (lf 12416376981)) (node (lf 11437512784544503578662) (lf 100062672109620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 1130496974890811412) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211553) (lf 828753600833699860) (lf 3211553) (lf 3211553))) (node (node (lf 846764701413228684) (lf 8486322014807327686684) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105015911309487) (lf 918834385582129206) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603345245797105732) (lf 1130514568285077542) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408215) (lf 972878684917268506) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205138888510980100) (lf 1035913685531148316) (lf 8781442903887011250214) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 105565599039546) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 918844280918343752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 1044919785072312328) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 100064886997046) (lf 127556637884486) (lf 9731940489)) (node (lf 7449468967) (lf 819749696221659180) (lf 7449468967) (lf 7449468967)) (node (lf 1695947) (lf 1117019159479009382) (lf 1695947) (lf 1695947)) (node (lf 141303889002688) (lf 7305649320498383061004) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14564139145) (lf 136348770959450) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651826838) (lf 1117002666804314164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 1130512368188047382) (lf 16711885001) (lf 16711885001)) (node (lf 3391789) (lf 7969714098252183502870) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 864776897476165660) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 8486511180285328752694) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 1130512369932877872) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 7453250305681208459296) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 127558248300576) (lf 1335429)) (node (lf 12953329823) (lf 1116978477548650524) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 918836585679126586) (lf 13356277955) (lf 13356277955)) (node (lf 128108541542600) (lf 1130534361507938372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 13422878792) (lf 7305703380186586021930) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 123158724870216) (lf 96218878664867) (lf 96218878664867)) (node (lf 128106595131529) (lf 1026932871938097228) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121147447) (lf 7010555456314998652936) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 1026926274868150283) (lf 7453376426261984362564) (lf 10403111059)) (node (lf 864788446912544912) (lf 918828888023990316) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159128408208) (lf 1130511267736879112) (lf 123159128408208) (lf 123159128408208)) (node (lf 3195149) (lf 855785093665898508) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 10469687324) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 1117018059967332404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 1130493677161185312) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 7305766419586253045782) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 6644097059) (lf 123156845821996) (lf 6644097059) (lf 6644097059)) (node (lf 112713432342723) (lf 8412616123096857378880) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449960551) (lf 6493884492663606050824) (lf 7449960551) (lf 7449960551))) (node (node (lf 385041) (lf 819749699509993516) (lf 127555698294832) (lf 385041)) (node (lf 1351104630041640972) (lf 16643981398) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385855918090) (lf 123151745499222) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 141303956299961) (lf 7969849198544423469064) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10537312389) (lf 1008918473160097803) (lf 999917878088761418) (lf 10537312389)) (node (lf 12550824099) (lf 9150593961442522431532) (lf 12550824099) (lf 12550824099)) (node (lf 118761350267028) (lf 138001058463756) (lf 118761350267028) (lf 118761350267028)) (node (lf 3227927) (lf 1044953870201716748) (lf 3227927) (lf 3227927))) (node (node (lf 10478164980977407000588) (lf 85767947190300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 8265006136212335362102) (lf 4362592311) (lf 4362592311)) (node (lf 7181475939) (lf 1130507971080994852) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 6272631660065350516762) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 10470121500) (lf 999910178957115428) (lf 13221798021)) (node (lf 55528894275589) (lf 16643981364) (lf 55528894275589) (lf 55528894275589)) (node (lf 47833655337027) (lf 1026926274868363328) (lf 47833655337027) (lf 47833655337027)) (node (lf 3014766) (lf 7969669054559328321544) (lf 3014766) (lf 3014766))) (node (node (lf 1695879) (lf 105562176487476) (lf 882809992917844030) (lf 1695879)) (node (lf 8707709976289488486540) (lf 819749693805723692) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980293) (lf 1117018059967332442) (lf 13758980293) (lf 13758980293)) (node (lf 2105581) (lf 6272586616372495335436) (lf 2105581) (lf 2105581))) (node (node (lf 12416376969) (lf 123154631229530) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091751) (lf 900825483422728244) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248956297302) (lf 1130514567077117972) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3227941) (lf 972878684514615316) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 7527109337371195686940) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299327646) (lf 918834386655871030) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 130307497681093) (lf 1130534359494672422) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227993) (lf 7969849208440028119066) (lf 3227993) (lf 3227993)))) (node (node (node (lf 900799099506311300) (lf 1116978478555529244) (lf 909828290939273254) (lf 900799099506311300)) (node (lf 10847144912193109417990) (lf 123157785346106) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 918844282260521032) (lf 1646665) (lf 1646665)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 1116992772206690358) (lf 127557845844056) (lf 10805715081)) (node (lf 12819243183) (lf 819749697295401004) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 138000118751274) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 8781388846397831544844) (lf 3219847) (lf 3219847))) (node (node (lf 972878684649324680) (lf 123152416636939) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622839) (lf 1026932871938015284) (lf 16711622839) (lf 16711622839)) (node (lf 1558296054712647706) (lf 1130534358420930582) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3178801) (lf 7305649325995941199894) (lf 3178801) (lf 3178801))) (node (node (lf 8191210140627843104918) (lf 8412616103305648078876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744817) (lf 1026920777712959542) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805324288199) (lf 1130534360165761072) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391845) (lf 7969786161343779700768) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 127555698163744) (lf 155653)) (node (lf 53328528777233) (lf 8265060165114212745244) (lf 53328528777233) (lf 53328528777233)) (node (lf 7121298999747529801888) (lf 7527136375461634375738) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394278) (lf 138004682702958) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 614411) (lf 11543863340) (lf 7969849215037097885734) (lf 614411)) (node (lf 127005875364007) (lf 109964048269376) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477229061188665412) (lf 109958277054536) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1859795) (lf 7969732104954111623176) (lf 1859795) (lf 1859795))) (node (node (lf 1450129) (lf 102260621656075) (lf 7969876249829001691198) (lf 1450129)) (node (lf 12819226791) (lf 9150422824656682041388) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1130480481410842632) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 828755799320117260) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 1117019160485757030) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 7114244148) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 1130496975293464602) (lf 6241869901) (lf 6241869901)) (node (lf 3391797) (lf 7969741119849947774998) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3424627) (lf 7305658340891777351716) (lf 1597575)) (node (lf 106113677893777) (lf 9150611967044938924060) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 1008908577555562554) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 138004280164422) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 737291) (lf 127555698245674) (lf 95118293049477)) (node (lf 783720904639398026) (lf 13690945612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8560262138234951729288) (lf 1035940071327088716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986667575) (lf 999895883426693128) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 109960223178824) (lf 999910181104599108) (lf 1220629)) (node (lf 105564995944592) (lf 1008900880974135340) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151171) (lf 138003608567816) (lf 5839151171) (lf 5839151171)) (node (lf 3211535) (lf 7969849200743446724620) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 10469851164) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 837769592020877366) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401323098144) (lf 1130507970812559392) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3408193) (lf 7969876227838769135638) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 8781442902787499622436) (lf 4630683653)) (node (lf 12013838499) (lf 12214255668) (lf 12013838499) (lf 12013838499)) (node (lf 13758963909) (lf 8265060184905422045248) (lf 13758963909) (lf 13758963909)) (node (lf 7449927759) (lf 5903624711100845686792) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590002182) (lf 94567060389932) (lf 7305793455477668479024) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 16643981402) (lf 95119232770189) (lf 95119232770189)) (node (lf 113263389532298) (lf 123152416637014) (lf 113263389532298) (lf 113263389532298)) (node (lf 136904835801273) (lf 999907978054778888) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777044239291965446) (lf 6040502283) (lf 130857454780526) (lf 10256777044239291965446)) (node (lf 11363716796102272647188) (lf 864791188308672564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 47834326425623) (lf 138003608600588) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 7305604288900155785236) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 6863008536317934354460) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341791) (lf 7527172402059630149686) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 1130534359360454692) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 7969741122048971030554) (lf 3244363) (lf 3244363)))) (node (node (node (lf 581639) (lf 900805696709787676) (lf 828755801064947750) (lf 581639)) (node (lf 94569074278532) (lf 12214517814) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217785703672605851654) (lf 8486511185782886891584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958563) (lf 6493947543058389352456) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 125353386082356) (lf 1071961177267748926) (lf 1187857)) (node (lf 3288719399) (lf 1026915279751774252) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 1026943867457142880) (lf 13758931085) (lf 13758931085)) (node (lf 25636552814) (lf 1044919785340747788) (lf 25636552814) (lf 25636552814))) (node (node (lf 14563942549) (lf 126453166162010) (lf 14563942549) (lf 14563942549)) (node (lf 105015642841239) (lf 1026926274868150324) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843417) (lf 1130493676490096662) (lf 1843417) (lf 1843417)) (node (lf 3309863) (lf 828747003898052630) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 7379562406379015110684) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1116992771199778870) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070778040516) (lf 1130512369530224682) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440987) (lf 1044953871141240858) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 7305793446681575456800) (lf 286739)) (node (lf 10625756950164884652048) (lf 9150503880653881835548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9445602264933327044768) (lf 8486367067296275890234) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 1130522266477199422) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 12214919222) (lf 7969885243834116915238) (lf 1663115)) (node (lf 1035927981531652230) (lf 123158187999296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012103) (lf 9150593976835685220424) (lf 15638012103) (lf 15638012103)) (node (lf 991349) (lf 6494001586253917896712) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 102263910383674) (lf 1044943977952362558) (lf 1812127763)) (node (lf 35737416622125) (lf 864785693569187884) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101173961) (lf 1130491476527284232) (lf 15101173961) (lf 15101173961)) (node (lf 3178761) (lf 1044928581433901068) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 94568469331996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 126450683035700) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241755165) (lf 1130511268944838682) (lf 6241755165) (lf 6241755165)) (node (lf 3359031) (lf 7969786155846221561878) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3424633) (lf 7305676355290286866468) (lf 1335443)) (node (lf 15101075617) (lf 100067101294636) (lf 15101075617) (lf 15101075617)) (node (lf 8338874188302428700867) (lf 1008908578226700346) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 1130534361910591562) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 6346382602072256233604) (lf 15436144742) (lf 1071984266072408106) (lf 6346382602072256233604)) (node (lf 1417261) (lf 13691076684) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 8486511192379956658252) (lf 50032947060803) (lf 50032947060803)) (node (lf 136356019617974) (lf 882806691161735176) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1243008891726479364) (lf 109960223342664) (lf 999910181238816838) (lf 1243008891726479364)) (node (lf 3557187603) (lf 1008900880974168108) (lf 3557187603) (lf 3557187603)) (node (lf 1728707) (lf 1130485979237498892) (lf 1728707) (lf 1728707)) (node (lf 3326223) (lf 7969876222341210996748) (lf 3326223) (lf 3326223))) (node (node (lf 51129237069845) (lf 774704903854850076) (lf 51129237069845) (lf 51129237069845)) (node (lf 12684992669) (lf 8486340043499488362550) (lf 12684992669) (lf 12684992669)) (node (lf 15101321377) (lf 122056529059872) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 1044943975268007958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 999903581887250468) (lf 11074084997)) (node (lf 15235080355) (lf 13690830900) (lf 15235080355) (lf 15235080355)) (node (lf 13490495621) (lf 9150503900445091135552) (lf 13490495621) (lf 13490495621)) (node (lf 61030076833871) (lf 999880490263674888) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433745) (lf 1026915279751708683) (lf 1044943977012838448) (lf 1433745)) (node (lf 103915728511117) (lf 136354475212896) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458688581) (lf 136347495776342) (lf 51132458688581) (lf 51132458688581)) (node (lf 1121531562716496056) (lf 127558248103944) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 819742003734659206) (lf 125351037157387) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 30239992635415) (lf 100061598367796) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1130488178797658132) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 999887088138846228) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 819740900128636956) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691405471) (lf 8412616117599299239990) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007331) (lf 1130507971215212582) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 7969786158045244817434) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 85771235835932) (lf 7305703377987562766374) (lf 1630343)) (node (lf 1026915284114751620) (lf 126456051843126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486189767) (lf 1026926275271098432) (lf 127007486189767) (lf 127007486189767)) (node (lf 974899) (lf 7453178234893030866952) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 100064618528822) (lf 127556503666756) (lf 2214731785)) (node (lf 4228243499) (lf 7084369473998944649260) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1117015860944126048) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 7969714092754625363980) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416458889) (lf 136347495645191) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 109957203165236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 138001058545686) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309867) (lf 999883789738131478) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 8265006121918684200988) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 100062672404534) (lf 175926222913568) (lf 175926222913568)) (node (lf 1062977070777794724) (lf 1130534359763107882) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3318163) (lf 999889287967440928) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1044943975939096608) (lf 1106053)) (node (lf 10805829789) (lf 1026906483659063324) (lf 10805829789) (lf 10805829789)) (node (lf 5033730115) (lf 918836584605384762) (lf 5033730115) (lf 5033730115)) (node (lf 136904835899593) (lf 1130534361105285182) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42334217805837) (lf 12886007872) (lf 1044953871946547238) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 136352327729216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270277) (lf 1117002666804592712) (lf 14564270277) (lf 14564270277)) (node (lf 991351) (lf 7453250292487068925960) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 105559156588551) (lf 1044953873557159998) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 900814490588217388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159128408264) (lf 1130500272620437512) (lf 123159128408264) (lf 123159128408264)) (node (lf 3293449) (lf 7969786150348663422988) (lf 3293449) (lf 3293449))) (node (node (lf 102815008792731) (lf 105563585773596) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 123152416636980) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269275294) (lf 138003608715290) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 855785094336987158) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3539321) (lf 828759099465662500) (lf 1089541)) (node (lf 2885984291) (lf 112161729380396) (lf 2885984291) (lf 2885984291)) (node (lf 11953832472922519257092) (lf 7527172407557188288576) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906480301) (lf 138004683014254) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 16644104312) (lf 909828291610361904) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 15301640278) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979607107) (lf 1026932872340865100) (lf 58829979607107) (lf 58829979607107)) (node (lf 1693419988264583256) (lf 127555697967112) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312389) (lf 112155958018059) (lf 127558248611910) (lf 10537312389)) (node (lf 12550856883) (lf 1116987273641672748) (lf 12550856883) (lf 12550856883)) (node (lf 14564237461) (lf 1130494775330652172) (lf 14564237461) (lf 14564237461)) (node (lf 3227925) (lf 999910177346502668) (lf 3227925) (lf 3227925))) (node (node (lf 51129237020685) (lf 864776894657495068) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738356244527) (lf 7527136373262611120182) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564909216) (lf 1130496975964553252) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162439) (lf 1071984264730230806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 999907979933827108) (lf 13221601413)) (node (lf 1351717) (lf 15301640244) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 105560230510656) (lf 15369543813) (lf 15369543813)) (node (lf 16040706222) (lf 6493929528659879837704) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695883) (lf 100064618266676) (lf 127558248431664) (lf 1695883)) (node (lf 6936768500368374268044) (lf 15435907174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495245658989871172) (lf 1117015860944044122) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 2105595) (lf 7305586270103599759372) (lf 2105595) (lf 2105595))) (node (node (lf 10805764233) (lf 136348502523990) (lf 10805764233) (lf 10805764233)) (node (lf 11437512784544503578646) (lf 1116992771199516724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 1130500273425743892) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 7453250299084138692628) (lf 3244321) (lf 3244321))) (node (node (lf 846763051944411276) (lf 819740901202378780) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911309471) (lf 8265060179407863906358) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603345245797105700) (lf 1130522264866586662) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3424599) (lf 122058139975706) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 85769020735495) (lf 855785095410728998) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 109963645616186) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035937878814244998) (lf 918844281186779208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13651122103079349665842) (lf 8781343808202534502408) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805715085) (lf 1008906378532012043) (lf 122059348181066) (lf 10805715085)) (node (lf 7449600047) (lf 8264961094718503436332) (lf 7449600047) (lf 7449600047)) (node (lf 1695943) (lf 137998105485324) (lf 1695943) (lf 1695943)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371))) (node (node (lf 828750302433935496) (lf 1026943869403299936) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653868811560468630) (lf 112155958018100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 1130514567211335702) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440941) (lf 999887088273063958) (lf 3440941) (lf 3440941))) (node (node (lf 12819095703) (lf 9150449837458353291292) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 1008906379203444790) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608643239) (lf 1130514568956166192) (lf 128108608643239) (lf 128108608643239)) (node (lf 3514795) (lf 999892586502373408) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1071978767843180576) (lf 1597573)) (node (lf 15100813471) (lf 8412724189696705167388) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 9150503897146556252218) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093896) (lf 1130514570432561222) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017453136398098442) (lf 13691314252) (lf 7969786166841337839658) (lf 81000834017453136398098442)) (node (lf 102816082665643) (lf 125357748158536) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638143177) (lf 112157300277324) (lf 15638143177) (lf 15638143177)) (node (lf 974951) (lf 7231916385199915925512) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 105560230330375) (lf 7969885260326791331908) (lf 12013723795)) (node (lf 105564995961004) (lf 8265060173910305767468) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159128375440) (lf 1130512367248523272) (lf 123159128375440) (lf 123159128375440)) (node (lf 3244301) (lf 909828289194442764) (lf 3244301) (lf 3244301))) (node (node (lf 711654513434574986) (lf 10469720092) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9224227824150619963546) (lf 136347495776308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556802136) (lf 1130494776672829472) (lf 193520556802136) (lf 193520556802136)) (node (lf 3244351) (lf 999903580947726358) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 7453277329477995986980) (lf 4630585349)) (node (lf 3422904355) (lf 125355869110316) (lf 3422904355) (lf 3422904355)) (node (lf 13490495683) (lf 900825485704495168) (lf 13490495683) (lf 13490495683)) (node (lf 909419) (lf 7453115184498247565320) (lf 909419) (lf 909419))) (node (node (lf 647185) (lf 837764092583575563) (lf 1071957878195994672) (lf 647185)) (node (lf 1351106279510409228) (lf 15033172058) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291233317385788735498) (lf 125351037190230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905775456441) (lf 999903580008202248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 1008918476045942860) (lf 1071978770661752906) (lf 1237015)) (node (lf 12550824083) (lf 1026915280154820652) (lf 12550824083) (lf 12550824083)) (node (lf 14094467220) (lf 1130507969470382092) (lf 14094467220) (lf 14094467220)) (node (lf 3277079) (lf 1071978766501003276) (lf 3277079) (lf 3277079))) (node (node (lf 10478164982626875768844) (lf 1008892084880834588) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4362592303) (lf 8412580088802280210486) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 1130512369127571492) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 6493992588950267789338) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 774704907143184412) (lf 999917875538624548) (lf 1105927)) (node (lf 10773348923200854310916) (lf 102266795671606) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 1035933474257322048) (lf 47834058006599) (lf 47834058006599)) (node (lf 24696963120) (lf 999881589775319048) (lf 24696963120) (lf 24696963120))) (node (node (lf 1433759) (lf 9060401204) (lf 891817192172601406) (lf 1433759)) (node (lf 8707709974640019669132) (lf 900814488306352172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480331) (lf 126450951569498) (lf 15906480331) (lf 15906480331)) (node (lf 2105533) (lf 828747003226963980) (lf 2105533) (lf 2105533))) (node (node (lf 14563860617) (lf 125351037190155) (lf 14563860617) (lf 14563860617)) (node (lf 105015777091735) (lf 918839882200645684) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248486510664) (lf 138003608666132) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162407) (lf 127555698065428) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 837755298638151708) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299262110) (lf 9150503894947532996662) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 130307766132933) (lf 1130500274902138922) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277145) (lf 999903581216161818) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1138699) (lf 1116978477548142603) (lf 972878685722574886) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 125356808634426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 9150503904843137646664) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 6272631650169745866760) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 864793387331960839) (lf 15571075256) (lf 11879456905)) (node (lf 16040468655) (lf 9150404810258172526636) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 138000521404464) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320429704) (lf 1117015861950873696) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711688377) (lf 1117004865827602484) (lf 16711688377) (lf 16711688377)) (node (lf 1558296054712582170) (lf 1130491477735243802) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3244337) (lf 7969732112650693017622) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 900805694495195164) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 9150611981338590085174) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608413863) (lf 138001461477438) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424613) (lf 999895885037305888) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 7969849211738563002400) (lf 286725)) (node (lf 53330676293661) (lf 8412634117704157593628) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 864793388808405050) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8781695141208057757862) (lf 1130511271360757822) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155211) (lf 1105972) (lf 1044939578295173158) (lf 1155211)) (node (lf 819750800901554310) (lf 112163071557696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 1117002666804461640) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 999889286356828168) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 102263910252602) (lf 999906882167013438) (lf 1204243)) (node (lf 16040452263) (lf 864785692227010604) (lf 16040452263) (lf 16040452263)) (node (lf 13893214409) (lf 1130484879457419272) (lf 13893214409) (lf 13893214409)) (node (lf 3449251) (lf 7453250294686092181516) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 136348502524010) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 136347495612468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6241869853) (lf 1130500273828397082) (lf 6241869853) (lf 6241869853)) (node (lf 3424565) (lf 7010555464011580047382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3252619) (lf 7969741127546529169444) (lf 1204363)) (node (lf 123705863938193) (lf 1035913683316555804) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 1026922976333479994) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 1130534361642156102) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479093893) (lf 1138778) (lf 7305793452179133595690) (lf 112710479093893)) (node (lf 837765199746654346) (lf 123158993305676) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 112157300310092) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 1044931879700398088) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465171) (lf 109960223211592) (lf 999917877686108228) (lf 29139004465171)) (node (lf 1466419) (lf 1026915279752052780) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 138004279656456) (lf 5839151123) (lf 5839151123)) (node (lf 3244303) (lf 999903580276637708) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 837769592289312822) (lf 12685107357) (lf 12685107357)) (node (lf 15101321433) (lf 1130511269347491872) (lf 15101321433) (lf 15101321433)) (node (lf 3440961) (lf 999906879482658838) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 972878685588357156) (lf 4630814725)) (node (lf 15235063971) (lf 12482723892) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 8412634137495366893632) (lf 125907840344261) (lf 125907840344261)) (node (lf 909391) (lf 6493920521460625080328) (lf 909391) (lf 909391))) (node (node (lf 1187979) (lf 94563771711499) (lf 7969876242132420296752) (lf 1187979)) (node (lf 130303739125925) (lf 125359358771296) (lf 130303739125925) (lf 130303739125925)) (node (lf 112163810721930) (lf 1117015860944044118) (lf 112163810721930) (lf 112163810721930)) (node (lf 1153058410315186392) (lf 1044943974328483848) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 84023517546408279781031942) (lf 123154362794070) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387172460461588500) (lf 900819985864507444) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12618104419557713788998) (lf 1071933684980760588) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3244315) (lf 7969687075554907602964) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 7084369465202851627036) (lf 103914386186389) (lf 103914386186389)) (node (lf 96111964126363120197550110) (lf 900819986804178998) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 1130496976098770982) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 828755800259641370) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 85770967367708) (lf 1044928583178731558) (lf 1122439)) (node (lf 125355869642914) (lf 12214550582) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768226848774) (lf 1008911876761583680) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958547) (lf 828747002958528520) (lf 958547) (lf 958547))) (node (node (lf 1140957193) (lf 136348502523956) (lf 891820490707484740) (lf 1140957193)) (node (lf 4228259887) (lf 94565113954348) (lf 4228259887) (lf 4228259887)) (node (lf 15906480269) (lf 9150612004428334268512) (lf 15906480269) (lf 15906480269)) (node (lf 210014640652350) (lf 8781343810401557757964) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12416360585) (lf 9060565082) (lf 12416360585) (lf 12416360585)) (node (lf 105015642742935) (lf 105560230330420) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 1130494776001740822) (lf 16711885001) (lf 16711885001)) (node (lf 3162411) (lf 7010456384819777716246) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 7527136358968959959068) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 1008906378532306998) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062977070778040484) (lf 1130514568553513002) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473755) (lf 1071978767440527386) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3506539) (lf 7969876233336327274528) (lf 548883)) (node (lf 87046201075363972919820304) (lf 85767947468828) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602263833815416992) (lf 864793390150582330) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835916005) (lf 122058542325822) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 12483354682) (lf 999907980068044838) (lf 1155085)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 1026930673317609544) (lf 13490512009) (lf 13490512009)) (node (lf 958565) (lf 828753600028393480) (lf 958565) (lf 958565))) (node (node (lf 3422740499) (lf 1116994971229945914) (lf 1044946176975650878) (lf 3422740499)) (node (lf 4362477615) (lf 9150449846254446313516) (lf 4362477615) (lf 4362477615)) (node (lf 13758963857) (lf 1130493675550572552) (lf 13758963857) (lf 13758963857)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 10469408796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 7114276916) (lf 105016045559979) (lf 105016045559979)) (node (lf 15034212558) (lf 1130512368456482842) (lf 15034212558) (lf 15034212558)) (node (lf 3424567) (lf 999895884366217238) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7453250307880231714852) (lf 1597587)) (node (lf 8265006124671624773776) (lf 102266124582956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1613893) (lf 9150611983537613340730) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 138003609223256) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7526974222789667537028) (lf 15435874315) (lf 855785096081817648) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 136353133035596) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829040083011) (lf 1008918473831350348) (lf 58829040083011) (lf 58829040083011)) (node (lf 2039929) (lf 891813890416492552) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 109960491778120) (lf 999917877820325958) (lf 10537312403)) (node (lf 3959873587) (lf 1026915279752085548) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1130488178260787212) (lf 1728659) (lf 1728659)) (node (lf 3424531) (lf 999907978323214348) (lf 3424531) (lf 3424531))) (node (node (lf 18143888187405) (lf 774704904928591900) (lf 18143888187405) (lf 18143888187405)) (node (lf 864795044787617948) (lf 837769593363054646) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 17248821465) (lf 138003608764448) (lf 17248821465) (lf 17248821465)) (node (lf 3178821) (lf 999917874599100438) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 999906880422182948) (lf 13221568645)) (node (lf 12013887651) (lf 704564) (lf 12013887651) (lf 12013887651)) (node (lf 15369609413) (lf 105559156768832) (lf 15369609413) (lf 15369609413)) (node (lf 7449960527) (lf 5682272789415183171592) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 8781541988576371720240) (lf 1695889)) (node (lf 130304007577741) (lf 126459138850916) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1026943867054456922) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153058409375531192) (lf 1071984263790706696) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805764245) (lf 126450683002891) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 1008906378532012084) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1130491477332590612) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522845) (lf 6493992585651732906004) (lf 3522845) (lf 3522845))) (node (node (lf 720662262378037388) (lf 8264961085922410414108) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691372719) (lf 900819988146356278) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 855785094605422618) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 1026906486007955484) (lf 7969786164642314584102) (lf 1122313)) (node (lf 125355869642884) (lf 12214681654) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007486173379) (lf 1035933474525855808) (lf 127007486173379) (lf 127007486173379)) (node (lf 811091) (lf 7969687068957837836296) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 100064886964278) (lf 972886383511928902) (lf 3288473609)) (node (lf 7449468971) (lf 7379517379178834346028) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1035953265735155812) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 1044923083875680268) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563942537) (lf 136348502523994) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651925142) (lf 1008916274136809524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 1130507970141470742) (lf 15101272265) (lf 15101272265)) (node (lf 3326251) (lf 1044919786011836438) (lf 3326251) (lf 3326251))) (node (node (lf 10671579287) (lf 8412580074508629049372) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 1116992771199811638) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 138001058758704) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 828753601639006240) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 999917875270189088) (lf 1138821)) (node (lf 106113677910173) (lf 1035913683048022044) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 8265060181606887161914) (lf 5033746499) (lf 5033746499)) (node (lf 1117020816129425608) (lf 1130512371275055172) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 12885426187) (lf 127558248349734) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 13422477384) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15638012101) (lf 112156226535500) (lf 15638012101) (lf 15638012101)) (node (lf 8121147495) (lf 1044928581165465608) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 105559156588555) (lf 127558248546366) (lf 12013707411)) (node (lf 106114751783085) (lf 9150485875051465343020) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008919579920498832) (lf 138001058430984) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3326217) (lf 1044931879968833548) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 109961632350236) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 1117015860944044084) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269275294) (lf 138004279803930) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473723) (lf 122058139942934) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7010555471708161441828) (lf 872488965)) (node (lf 2886000675) (lf 11543429164) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 900825484362317888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307430383788) (lf 130857453920366) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 139275) (lf 16643981323) (lf 972878686393663536) (lf 139275)) (node (lf 1351106279510458404) (lf 15435874390) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99739700883462732043010058) (lf 1035940071595622476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 206716307144792) (lf 7231979435594699227144) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1286293) (lf 112156226453515) (lf 1071978770393317446) (lf 1286293)) (node (lf 12282388643) (lf 8486511174787770613804) (lf 12282388643) (lf 12282388643)) (node (lf 14497235140) (lf 1130496974353940492) (lf 14497235140) (lf 14497235140)) (node (lf 3162391) (lf 8781559983183671934988) (lf 3162391) (lf 3162391))) (node (node (lf 10478164982626875818004) (lf 900805692213329948) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356244511) (lf 864791189785149494) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859683) (lf 1130500274499485732) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 828750302701420570) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 85771235328007) (lf 1044943976207532068) (lf 11074183301)) (node (lf 29140078338053) (lf 15435874356) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 1116998268757917760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407076245678) (lf 7010438362724686807048) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 100064886702132) (lf 1071978768916922416) (lf 1302663)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1495245658989871116) (lf 1035953265466703962) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 2056429) (lf 7969669056758351577100) (lf 2056429) (lf 2056429))) (node (node (lf 12416458903) (lf 136347495612427) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091763) (lf 102260621656116) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987498056) (lf 1130507970007253012) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3277089) (lf 1044931880505704468) (lf 3277089) (lf 3277089))) (node (node (lf 846764701413179532) (lf 7084387479601361141788) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7084410014100092207262) (lf 8412634131997808754742) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134604253569890156580) (lf 138003608813606) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490135) (lf 127555698114586) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188989885118226438) (lf 85769020735499) (lf 882806693175001126) (lf 1188989885118226438)) (node (lf 10847144907794593103878) (lf 112162668904506) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177416278150) (lf 8265060189303468556360) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056439) (lf 999887087333539848) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 1008906381418037302) (lf 127556906319946) (lf 11879456909)) (node (lf 11879702699) (lf 8412535047308448284716) (lf 11879702699) (lf 11879702699)) (node (lf 1827023) (lf 137999447662624) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 7969732107153134878732) (lf 3187075) (lf 3187075))) (node (node (lf 972865490509791368) (lf 1026943869671735392) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953526455) (lf 112156226453556) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 138003608682518) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 6272631657866327261206) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 7527172387765978988572) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744825) (lf 9150593966940080570422) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777095) (lf 122057602801712) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162467) (lf 828759099197227040) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 6272640672762163413028) (lf 1138823)) (node (lf 10805813393) (lf 1008892085552283676) (lf 10805813393) (lf 10805813393)) (node (lf 14161584323) (lf 102260621885498) (lf 14161584323) (lf 14161584323)) (node (lf 136355080077512) (lf 1130522267014070342) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 95118293082253) (lf 13690830859) (lf 1044931881982099498) (lf 95118293082253)) (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270217) (lf 1117004865827684428) (lf 14564270217) (lf 14564270217)) (node (lf 974935) (lf 7305703361494888349704) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 105560230330379) (lf 1044943978355015748) (lf 14161207443)) (node (lf 97318457409680) (lf 918828889097732140) (lf 97318457409680) (lf 97318457409680)) (node (lf 123158994157712) (lf 1130514566271811592) (lf 123158994157712) (lf 123158994157712)) (node (lf 3260685) (lf 972878683977744396) (lf 3260685) (lf 3260685))) (node (node (lf 837756402579759242) (lf 123155772080156) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9224218816401005428890) (lf 7084387493895012302902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401323098144) (lf 1130496975696117792) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277119) (lf 1044939577221431318) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 7969786163542802956324) (lf 1409392645)) (node (lf 6644129827) (lf 126455380754476) (lf 6644129827) (lf 6644129827)) (node (lf 13758931139) (lf 9150485886046581620800) (lf 13758931139) (lf 13758931139)) (node (lf 7449960527) (lf 1044912088490803208) (lf 7449960527) (lf 7449960527))) (node (node (lf 253963) (lf 864785690750451723) (lf 7305766433879904206896) (lf 253963)) (node (lf 97318390292645) (lf 15301640282) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 7114276950) (lf 113813212455107) (lf 113813212455107)) (node (lf 141303956185305) (lf 1044939576281907208) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256632915856606773254) (lf 1026932874287022156) (lf 1071984268219891786) (lf 10256632915856606773254)) (node (lf 837769598262853778) (lf 9150611975841031946284) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14497120404) (lf 1130512367516958732) (lf 14497120404) (lf 14497120404)) (node (lf 3293463) (lf 1071984264059142156) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397525) (lf 1026906483658752028) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592287) (lf 8486367065097252634678) (lf 4362592287) (lf 4362592287)) (node (lf 7181459523) (lf 1130514568150859812) (lf 7181459523) (lf 7181459523)) (node (lf 3408201) (lf 828752501724708890) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 85770967089180) (lf 1044953871812329508) (lf 73735)) (node (lf 10773348927598900822020) (lf 105565330604086) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630151028807) (lf 105560230543424) (lf 56630151028807) (lf 56630151028807)) (node (lf 24696963120) (lf 1044917586049024008) (lf 24696963120) (lf 24696963120))) (node (node (lf 1695903) (lf 9060433972) (lf 972881985465417790) (lf 1695903)) (node (lf 8707709976289488437388) (lf 94563771777068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980237) (lf 1117019159478976602) (lf 13758980237) (lf 13758980237)) (node (lf 1941693) (lf 7305604284502109274124) (lf 1941693) (lf 1941693))) (node (node (lf 14564139159) (lf 125353654517850) (lf 14564139159) (lf 14564139159)) (node (lf 135802505339063) (lf 105558888153140) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248956297288) (lf 1130534358286712852) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211559) (lf 999906879348441108) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 8412553052910864777244) (lf 4228128799) (lf 4228128799)) (node (lf 864796144030826654) (lf 100061598629942) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307766132901) (lf 138001058709546) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342681) (lf 999907979262738458) (lf 3342681) (lf 3342681)))) (node (node (node (lf 106507) (lf 1116978478823964700) (lf 122058140074022) (lf 106507)) (node (lf 100617059360931) (lf 126456320278586) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 109958277021768) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 6493992579054663139336) (lf 2056419) (lf 2056419))) (node (node (lf 1187977) (lf 864793387331960843) (lf 130856783380590) (lf 1187977)) (node (lf 11745452199) (lf 7084387488397454164012) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 138002266234954) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 7305658327697637818380) (lf 3252619) (lf 3252619))) (node (node (lf 972878685320413320) (lf 1117015860944044043) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136352328261814) (lf 6040502324) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765561280206010400794) (lf 1130493676758532122) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260721) (lf 999889287296352278) (lf 3260721) (lf 3260721))) (node (node (lf 35736342749213) (lf 9150485866255372320796) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288670369) (lf 1035927976967716918) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941383) (lf 138001998348358) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 1044931881311010848) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p37418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac952c0e309ee380a3c0c7050f014a8e0f08d76a5430024232529d8c4a35d2949c08101063612947c05304c94a361828087251a01ac38586d90dae1b5436886830d020b5c947929307ba0f841f1835b06ce487c20780e324f64a7c091929d1bbe35b46f78d8905de078404084eb010e1a0433f8061246a03bc68b804909e613d405891c509ca10b294ecdef253a36e294fc087039248ba94ec2af1bbd4a6e41b8736a52707e46e081f9252637e294cc061007603b40389233818a48cc38652938e160c14043928d251e4a4c11a81eb03ea07e40ec80df00d60abc94a80871ada018437d924d1c014a5e182806b252b0d6c1435293860a01ac143835b1bbd1d2640987488df70bbc04184ef0c4a0a543b486fb0e4a03140788daea52307e40fa8d76a51f1b6436b8305010e4a3416b870b251e0d6c1419291252629fc6ef521f8db21b5436880cb01ea487a949c64315a929fe36882910c9629fa948ca410c9628fa947c031060a021c94686d107c2037c0fc84c90db21b5c16b8de91c5618945208dc1055e37e2946c6d104920aaa945c2350106139426f8e1b1c5a011c20a8012a5131b441f9928786b60f62942c34907c64742941c7630e031c0439e813ea5030b9403186d1018a48d439383e30dfe0f643b0834904e949fe1f1834907b1495e92b875ca4fb078409f527b838249928e8c31523a209d293cc8370eb949de41c8744a4eb1b6436b86d105b60b7c045830124e149ce16f927184860aaa3dac8370f6949be41c872487f307ac36882fb07f20f72910c6d90daa1b44910526d8eba20dc3a8526b8da20f7407183e309d649a610580c524cf48cc3a852658da2498e044819ea46348c40d480871a9148ae341867700d201ac1b8922aa4c31b440f583f507b9497e0f8920ca47f03c491f806304161d443aa86f70dfe1c8c3ae8711018a09dc03b80710bde117c01e8e272326386a92ec73d10261d8a92dc13f00e2496639b9257906e1c3292ac8390e65494e26584b6a4a3212c410524f8da2490e0459242a49b137c262524b8e0a1d92924c84d248f20fc40452458eca0314382872aa46f1b4491b524386020a9a133c267003609ba920c6d106ba0fd41ec523f83b21b440ed81dd1b3235ec91ec089246d48ee11b8274a473166471a52378236068a91ac315018a1dec919c8370e4548c60d281a70352357c6a4922f80a202b2916ce2709f638b2915c6d101ae03641f05229a44a3712913c0cb019a0f82912c241050d488e428881b8cba1c26384881aa443033407e921f881e0f7290ec6d70cfe013402785eaa4371a54373915da2ba1ac290cc06d083611d290bc01d0062099290ac04f23211c2e1d8865b102a1c2c42486eaa4271b9c908c8490e1620ee41d86d2a41f112c29b520d8da2482e04481a2a41314042cc515f8d2a457a1edc37b0d950f661ed80dd07b1481e06f83dca3d715543f8424da3d61e42125c24b049a1a2a902c5672407184c36352018d2a1ba28f3d1e70f2147fe4158785907e1e128fec4450a6d1c1e41687070f4e0f9a8fac6d30b4247d441e51fb8d521bbc1bc86caa3f346f401951f78d421ba23c6c84b0f1947d641f87eea3e7087c8f751f183fa47be09b81d08f0f1e1c1f487070f4d47b642491eb90961e0a8f4c343237f1b4c8df8786a267153c2309132904b209433a47e190961f828f3c84b10510d56383878f06a91f4642587d0a3cb1b441cd839d06760a928f1c82f0f0d478618082a2a3bf0bfc15251dd8ac61bb436351db8dca476632d8849109620523f8c6b10b3a147e416882f0fe1145628a80cf0a3d475e1228243239d47561cd91cf0116090c18082a48983108c26044fb811a13ec21184c8a3a71bb436751d18eba20dc3bd439f8da20e941cf51cf8da20e7a8e6c0cb019e16428e5c3a90dc147260368470a38f204c39e51c581aa036c01951c38d1e17648e0c6d30ffa46fe4178840a37b0914123868aa37701b427d8470a37301b436386a708f146de28280e29e833d8c7a085431ec146d60f68590a3671bbc36751b18d4e1b328d7c0c901ae08ba8d6c067094201ea8d5c56d0d9d46a62d684f70a39469e19191a581ba08ba8d1c61f0c361a9c36586d50d154686033849b00f5467e08083ff0645467617e86568983023427d84c0a33716cc37051998b561b828cbc4f70a3a032c2ca4c218da230828cac6f10dc14626046841d2311464e27a859380da121c20d84728b1f164c06f858ea30b13d48c2519180ce03fc24c807aa31f07b42d6918d89ee16528c5c06709ea123c239518989b613cc260518789ea123c2385185891e14728c1c6d307ce20f441f87a4a30318d4340917f875a1b828bec3ab0dc145ee2c284b122f315e48bbc6d30fc245d6425883aa2e70c0c153517184920a8a8b7c4b10c5945b634686b30baa45ae41587fb907e1fea8b4c6d30eee207442151678c6a1b828b2c585096215fa8b1c5830af54586285851301c5457e35986e722bb20a48adc84b10914566376837b22af15c436551558242067235ac68d0d361ad28a9c52d0a5e00ca320c63f0c8203128a8c3110cc1453e19783b3070d45362c1914b8a4615e261bc58909a92f2e5e585510aa630e25e5cc370aaa31425e3cbcb178e15545f04bcb8aa2154c5e5514998ae31a42a78c3e856f0c4415b46b18d1a1ac28a3c4610909) (ReplayFast.packedGroup 6 0xb0415353dd89d64bec6ed93db85fa1952967d2cf01894f6602982c527af090c13253d58e4a03129e9c1d924ca4ba29e8cddd070a37c2943c6d1250d4f3e045938ea79b1b4404582bf05514f2e981820aa52f090494b53c980ae4c9a9e3c38503194f16980871ca787043409f53c18b064efe291857aa72704049c953bb8da24eea9dec06b26e14eee0f882fb07b94e4e90f86830cee0fe49c98374a77319546fd53b781ba4e8a9dac08305254db6346936ca7670bec16b419f81121b6436882f90636032c07b819f2763483408a81d6a75f0ee41f353ad8db21b5c36882df05ba4eae17b82aaa71f1b449c75329a43e1a0c33b817526520dba9d4c84d0f2720fc3c953a780be03b40ee820b027e4e969568754a747032c19153a18b1e142c2cc539f82020c8a9cec06d09ea4e6e20d8470a7331db49cbc7ed0e414e5607b82cb06354e4e17c8322a3d71a548f552d5810e03dc16592d4a7230fe46c3538f84920bfc155538d8b36163a381c76d00261fb43815375a43e4dd29c5c2cb063d4e2617c8286a70f1acc9c2c6d3105620fc41e5383889e17aa9c0d18f1b294dfe00c804926fb075c0d0537b8db21b540b0816708114de62b28538a6ef0bf499e537583e635da9b9c6551af54dc617c9224a6df1b441f983d890932124414536d8d2a1aca9b5c1f31c214d8e42687e3907e1f8a9a0c60f0bcd1e46368934115021e4454983b903fa0fa49b187a48f234d043c8936b1b160fd46c4536ba68222cc36881e70442067a3c8c791027a1b4454086830cee0ec41e18a6f06ee0dba416c82f10592ae639580c48f231e4452c47d79b16487c6b74791a6824da40ab86d115020cac348879126d20d0c092834104aa4d0436c86d70d0235840f3927b1a5a14e43eb83ff1ad60b7c15a8a408faf15343688a8115862a4c1dc87d715711e469b486d115020cac3c1884b0f220e241dc8a9326860ddc53753418da22a0436c86d526820ec41dc83c3152629bc1bb8408a6d335b49b3d21f1b111f5e34f85230a921ba43eb87f510a54d063688a8115721a7c374884d107e1e4c9a05363907e1e4c9b153658d220cac1a153638da24d0454053618992382a9adc2ab1bc12f061f186d117824d6a9afc6d11782303a9aec3f31b112f061e183b917814d6e1dd8baea6b308a4205535785321dac413876126ab4aec9a9c5ef0ca14d4634f86e8a69f0cac1a0534d9c1613bc70a534981121b449a4534b83e20f829a4c2a9054e00b406e920ca68f04540d1521f83de487a9a2c0890da204540e281a0a6870cbc1e18388a53f03d494f534187120cac52c533f86124cf627c86549093212c4249200a60f4c1c385533b9b0a18946c85221819603ec91053398312365299bc5050ca94cd627c80e2a6670b8c1728dc6a6634c941f0532f8da207d41ae83e0a65b03cc966532b86121952994c11524bd4c9e1208264a45f032c068922e9a574c9c9948d2b034e34ba994c1af03523532993cd4f1afa06ac698531b82e64c6a97ac69125e94c9606f8654a64736ac0ee8d74a5eb0cac97a52e9a5d235840ed8d62a64307646cf81db03ba361490f8d68a63f18f4385531d82e61a0498dc1670a714c1614a80c524de1da23b3c8370ecd34ce9828d331a6d4c660fc8598a62f4bbc98ac03700e14c4e6f384fb1bc91bfe03182e9018a1c9c37f87610c864aea988c63d15a94a0604583010da20a9c15582ad04624a02987c03701314c36031923b04f617c46f2530b904e1d82984c13f1ad14c1e31e8a40a60b0ad41588db4a6071d54980c8270e214bfe68f84fb1a394b9e03192e6a5f303c497c8d9ca5fb069410552fb89de13c46e984fb1ba1051e03080c52552051a97cc0ef02da344297bc5991bad4bd61a0824d07114bce4258790a5e317c471252ef811a13ec26284df1a7d4bb607880ef1a194bae348834123fe1aca974c1dd03c235f2699c2af1a654b9e01c8070a5cb1b44341867703d649841b883e0a5c7374c2f88e1c8e3720e438d52e1869248ea96fcd811b2217c427d8d8ea2eb19d4369917510414b7690886e8a5b71a349089200a5b3456c3fc52518cea49443fc52d781f24b5602980aca54f4a9c3b052d38452103a968c1db0352031404c92cf8e4620dc38c52cd810e012405652cb8da218f461852c982a20742926c6d90092012c0ea47bb89e64932382c4ef09e2387237bc75d0eca1bdc382870d0f764a82963c72701894b1606287230e4e1bdc37f870d0f724a869508074a587031423287272583209c3dc52bf80c601946e852bd84620aaa920cdaf2482380a95dc23704ed4936043924ca57300b415552b786020aaa95ad27b1b4148de27784f11bea13ec6f9521f811248da6f7c4fb1c451bee90f9275249e1c2c37d8ddf0e16487c37d83050db21b543688def081e4ac41ee5295821a1c026f7cdef0e16487c37d9275060a07ac94a8d3aa56701c4002813ea54b01348d6529580d60ac494a810325494a5604688d10c4a38026f7c70b243e1bec6f75291811a4a3627980e28df749d4927830500d61b441ad926107c20a1c06880df03b207e40188231048213249488df900c237a471586fb055e0ac4699521f860a01ac9468241252a487c958c1f91c054abe95480c48e031c0406252ad904e1cea955c63d15254aa639d92a7904e1c9a380c7010e51487e182921f010e)) (q (ReplayFast.packedGroup 6 0x191432a923e9b6f076406f80cb01ba03441728315018a09dc1568645015a19546a4477d83b203b410581a51b721cdc0fc8d4f0196034402f8d95035236dc3be88271a8a37043888053015e01c401e84e51c3136e6368873701da353c0ec80dd01a24bec38888270eaa1df41058db71b0e0b9418a82ad055e0a9c6c24db7834a07e40d381a91bf235146ae82e5062a0ab491747378e6e0d240fc936f1c051cde6a781d9280e1cdc6c38d8907e64c5239bc1d9280e03b402f8081021a4f0c9d387370e7a06940d4883710264c5438687290ec64bec6db83f31b714bee02f94089b7334ec96a8db880ef0ed40768d4f03b2017c03b92fb280e4e2c6c58df1021a4f0c9d38737034a06a441b930f1a7a1c3403992d5007636ea9c5d2fb00ee076407693f0a5f701dc0fe813d1a9e07ec1da80ed03b2037402f8d811b9a04349e1938b274e1cec69a81a5034e209c6a8879d245e4e6c6e382ed07830e141e3407783fa04f46a781fb0d0619dc1ba83b501da017c03b8d811b9a4e2c69a83c1034a4bec6e686d90daa102c9af94110c7a376aa08c0df281f037432a539b855a017c9ef82c51b9236cc173803b062a01c4980877c87834e2c69a8d4f1b020ed407681d901ba0344368820b26ea1d5c1e083851026371c3bf82a727be0ab418a8dc8a717353c6c08081076a03b40ec80dd01a21b440d4820b26ea1d5c1c288131b8e1c7c15382ad006e025a97dc08103b2037c06e93df25aa371c6d982ed070a08d49ba81a71aa248bc15682930caa1da46ed883925f64f529bac10d0102502c0c6407783fa353c07681d901be037406b805f0db21b541a78d8b26b602040869375034a074c03b820b08161d543ab93df104e204c6f086fd0e221cec39482eb028203149c58073002611ec22e841108e238229c5c0cb01ba00ec9c58dbaa6eb0d3c9cd43b58da20f8c1da834907b24dd41a7807727374d6c9878d4f1b16043404081fd027a07ec07680df01a2017ca0780730e1a20dc37a8013082213242c78e0b0b364e6aa07c0cb01a200d401b803d1a7a5034703539b9a9e362c04080ed03b2017c039870d0e2220dc41386f50eaa004c1068415281e381a9adc0dd01a21b44118823726b54c3e0fe813d1a9e07ec23d930f1c0e120c70685a70b1d4c3e6a78d8b021a02040fe813d03f603b40ec80df0196017c9cd81410e6e20dc38c8751281e08342cd8517099613949878d3ca81f032c06881a70352355c69e8051281b1394057539b81be035c2c785a71c1a150c9cd8e0880ef353c368834907b20d3c6c5810d03fa04f40fd80ed03b2037c06b805f034a50341068755104e1c4439d8077028211ec2c785a71c1a150c2418e092736381aa06c1fd1a9e1b441a483d9027a4e340fd407781da017c03b540b8e8a20e43a99405a71a08329bac3e30da20ed41a483d9077637321dac3e301da353c0ec805f076a4c546c0808127861cdc39e883710261c343949375018a50146d99409807601c2a02c0ed0196034402f8071006a00dc69a92d5015a37241629332a7bb00dca0253759bae07e46e683e527ba372298acd4f03b2032c06e9407262a0c8c6c3531583b2501c9ba80ed00be4f0c39b88370e1a4edc98a8d38a80f03b4172925aa80b06a404b54039bda4f346e24db783b2037c06e8db7046e0bac062827d246e17bc32c8dfa876b0ed436c81fd1a9e074c9bac05f03b24dd49e18737106e1c3439e88130ec603b40ec80df01ba017c92d807105ca0bac1798007007636dc13c93df0bde19646f6537581da353c0ec80dd24b60b941758d8727be36121dac6d903fa353c0e981a501da04f40ec805f1b02020408693c30e7a1cec40988270e521d1c0c6818f076a1eec6e943b58102076434186771bae07e41ba8dcd17820ed425980c49a9f07cc6a793751bad5006041807f010a4fa669b87bb1bcd4f9e17682e31be14dd69e793e726ea079c0f981f103b2032c06e80d100be1b447088daf1bd203b404182ed280203143918727106e209c38c87510e764fa409f83e307ca041c00281091bf206846ae831b034a4d1415680971a8950060f980df01ba4ffc71584fb1c4613c432a8e34a7ff037c06e84ed09de388c71a86018c0219629f3c1f30692353c6eb93cf1bd206043c880df01ba035c06882871c6200c49f384c927fb38d49fdc6251c554fe601b80391a6a4d146a853f785ea37b2912c0dd01ae4892914c34901ba035c9144e258c024f9c71253f588fe11929f9c5ef05114fae1f18322a7cf037c06e85f90cb1353e9ba81e700de353c9f380ed25da36829f3d3eb03b24f9c9f8c2f124b54ace06e80d10da248ec13a92bd1b3d496e02f92830fda1d9413a800d000e496a6a7d3eb03e6076406e80d100be1b449f382f11a9e4a0c3f68765247609d495e8de8a507017c38a873f2565353e9f382f127d6079c0ec80dd00be03b40738d31268a4f7c6a78d9f02124a0c91d52a7a54e09ea9f7c6d107722e9a9f6cdab09f636a29f4c1d901a2017c368813f0416041c9f453eba7d64dd2933c0c524ce08429f5c34f27cd4fa60d281a0a7cf07c49b553e59be20d3c6b5534b8da20bec9a552719782303a937c013018a49bc37c476d8fda1db26dbc6d11b6e37740459270a7c74f8c6cc53cd84864f329f1c3851bd91ece41387b2a7c3090c16d47bd8f421ef29efc0870da2) (q (ReplayFast.packedGroup 6 0x4a4c0ec80df01ba035c068805f094e131426484db0f76132c3d78ded1bc60bd46b880c48f5f104401887ae9ae31c9c41387b9082200c402f847f27e611923d7cd4f00ee4f3c949939b03b2017c17680c50e4e209c3dc80dd01ae1ebc0f693f324891ebe6a78077279e4a4c9cd81d900be0bb40628723106e1ebc6b88da7007a11fc21a4d7185da4e6c6a78077279e4a4c02f8d7103ee365470c94091a8935c6176939b1a9e01dc9e7929300be4f8c6b88d2d1ac2502601e92d0a7c7353c03b93cf25264e6c0ec805f05da031439388270e761c8c41b870d01ba035c9f18d8d27eb00f49f8c47f00e54f8e9e193b986920a1a9cdd41108b201dc9e78d4f03b213c43828d991bda1c2c71a87bb1c2a07b40fb8d49070a36c46bd81a926e94d86a098e1103d636ba6aad2891c051e7603b879d1aaa1bec6f84d558f3a037c06e8d55246e4ee2912c23f047a45d225ac2ed070a003c0088193096a0a626aacd4f00ee4f3c949879d1bba0bb40ec805f018a1c9c413873b1a9e1e746c38077279e37741c281d900be1b6436b93611b4237e40fb8d6b021a04fc9ba8349034a069c0d48d551a72489416b922ea6c307b46fc479d81be037432a879ca58b017c96252ab89de4e6a3cec79d255636c40f68e34a557017c6a780770f3a1bec9e7872125564a4c0ec936127c618949cd80c50e4e209c3dc939b01be034402f864b248a07b46d584fb099236a4208841d08ca11fc6d3524581be034402f8e2b09f613247118411083a49129f6c351069645d29b0c79126c24f8e6cf93dd83da37a29b0c38526c14e6e9f684f103da37ba9cbc4fb1c554d863688a80a557504c7084db980ee4f3c6f08d4f2526037c068805f007608d40098295082218949b0479d80ee4f3c06f80dd01a21b6436a86d703fa195437d840b0e424aac3ce83e51c2a37846fe8e131b7200c412084c905ae382c3128a409b7301dc6a78d8b279e4a4c0ec80dd01ae017c14482870bfa0d241b08e091ade13c494a479d80ee037c06e86550df61b5436c81fd08164aac9e787211a9e1b5c368939b272e36646f692b305ae090403b93cf1a9e4f8c6cc81d901ba035c02f82871c0a0d241b083c71af636e43ce53979a9e01dc9e7929303b2017c9cb539b9a9e01dc9e7929303b2017c70a93978c8e48d2955c0df01ba19541889397255638529cbc3110da229cc18880df01ba19546a78077279e4aac9f147058e0a389c2768e2ca71738440fb8d6ea6e71c8c06252b387ca0e1457f4721a7ce0b9c6f0407781be037432a8076876b4a4c6c282370c8101de03b81f5076a193632682f305ea3732326cddb05e238521dac3b51c6a193403b81f5076a353c6eb8e111b2a1c846f4838525664c5e27784f11bdf37bc71552b38e4237a411b8d4f1b2a02040ec80df01a2017c06287250e4e20e441387690f720a643128e2b09f613247118411083a17c4922d3f51c311c866a78d950102076406f80dd01ae034402f86d1055600c4118824309923704715803b09de190406285ef0be21c8c71188370e1a4fc2326c07703d20ed40768dae80ef0ed403b8d768c83491413b43b580ee07dc6b381f91ade07b46b186830cee0dd406f80dd076a2f0439b93730e42353c6b0808105e203b40ec80df00be19043b287ed0e561c5406284b309e24c5c6ba464185e20eec13a43b580ee07dc6b387211a9e358404081f91ade0bc40f68d6301da1a0c33b837503b2037c06e805f0c8209dc2f7864d0cb235ac6bd85f11ae613ec6ba84ef018a1c8c392883710721c643b483b51ad20e1431282988c9b1c846a78d61010235bc0ec86d90daa0c2c205935f282235ec32694088e43037406886d1046208dc1558d688c83017c03b81f703f235bc6a78d6103da358c07680810d0619dc1ba81d901be037436c86d50eca1fb4395872108164d7c32093728e4307dc03b81ed1ac603b46a78d610102359c0fc8d6f05e2076402f87650fda1cac0628761104e1dac39080df01ba0ed46b48237070a0a643279372876b353c0fb8d61010207b46b180ed01ba034436882a727be0ab49ee8d2c80ef1a0c33b813d00ee0ed49c5939b07620dd4a0b941925660d3c09e9396a7db13bc27893eca72f0ec46a786d103f6380c6fc83ff0c8a4e5c5cf541980ee0ed49c5939b069e04f4341867707620dd4a0b805f01de504495994191c694ace9599416a833020417886d1283237a41c28a5ca833076406f80dd01a21b4415582a700620ab4264923509de38aaa0bcd4f1b6d50563128de0a8130bcc02f80ef018a1c9c41387610c8609da9cdc0dd027a01dca09939aa71701dc9c59409282707b40fc8da4a813037409e807727164e6a9f8c47327df11ec03a4823907e208c33a539b9c224b946d7538b876a04f4341867707620d3c1ba938aa72f020417880dd01a2017c3688385030e37a415582a727be08c41568d4504ea039c01b8097272e1d929c5c6d1262b0ee452e52b3869e0bc40ec805f03da4f0c39e88130ec64aca91fc2ad052536e6413873b278536de6ca81ed1af92ee62d8848b0a391df61dd8ba48e6f0eec9f746458da22ee41e18c08876b01dc6ce81ed1bad01de1da80770c8a07e46eb464583f203b402f87370efa1d543ab882710261c443b087290efe01c46fc8037000e000c01a80ed03b2037c06e805f05ca36dc0628277034a) (ReplayFast.packedGroup 6 0x504406e80df00ee060c6da81f91aba07dc9e787af1c4936d603b93cf1b6a037406f81831aba1c2c177879d2512377a6dad41100ee1e740c18d71078e353c9e7929303b2017c0628db525121c2c9128db909f6353c03b93cf2526076402f80c50e4a20e43e18723106e1c341e39231282e3802918c0df01ae017c208800927de11c2912c1831bfd36e603b93cf1bbd36d639288390f861da43a2929303b236d40c8818f001e37a41c28e091c2a13eca0b8e0a9b6b076406580d1034a37a46ac8db51c12369427d81a70352382c6ab8d3d0c4a014425d84cb015d36d636883851a7e36e46154d599b6238549188385055a064c00682928e231cb406243c78306353c03b93cf2526076406f80dd00be0f1c0f481eb03da38446ae8de91ae20e14062872510721d143b494111c4613ec71a8d770e2204340c647119c5612a62c383850c4a15dc14c8d010dc648921e3c18300ee076406f80dd078e07e40fb84a91aba35646da862309f618049a683851b7a4dd43884dbd9af613bc6ba462383ee07e40c18d4f00ee4f3c94981d91b52502c3114db5a79e379430087ae9abb357417682ef1c12180470a4d5da79e37846f286012489356625483c703ee07e40c18d4f00ee4f3c94981d901be037402f80c50e4a20e43a287690c4613ec3008d031ab20634006810d05324a746bd4d59878e12a46818723106e1d440fc81d9070a50146d24d038e4e209c39d8723106e1d440fc8077279e37849f98d9e8c4735cc6f28e09021a4f1a254c623282212a4388d2ab1b6112a603b93cf03061ebc0618185030e06943ce8d4f2526037c06580d700be069c0d484a909de4bbc6ad8d411c3a4b549178dbf055a00ec11a82930ed6209c37e8711002601cc208847b08e112a60d480c3030a061c368922d2462352425984a9055a0b2c60d82971b8a4a2c3b58cff904e1bf23d7d31309de37b2311c3c703f201dc9e78d5d0c46189e92294228c470f1c0fb8d5d030e06940c1879d1a9e01dc9e7929303b2032c068805f018a1c8c3928727106e20e4413870d0ea21d143b487c30e76389469f84fb0c4636c4a098dab096a189425c82970996025415680b31a61188e0c28587030e06940fb81f903061e746a78077279e4a4c0ec805f034e06a46ac87af2786148c1a4858f0b3608443138d030c4618947058cff27d9340e6a78077279e4a4c02f82991782001c98780728c4f0d246818e15245a2f0431393ec9ab3352c69692d5247d34fe0d28da9034e06a46ac8d3f25aa48bc6da8dbc9c4b353c03b93cf2526076402f80c50e4e209c39d818301ba035c6f28d6927860d2414685fd1bd535760c1807701be03747128658878f060c6a78077279e4a4c0ec805f0da237a46b88d5d03f61c2c17780c50e461c9c41b88270ea21cec1e38d7724fe36ba1e3cd4f00ee4f3c94981831ae2076402f8de91aba07ec38582ef018a1c9441c8769034a061c1e38e229abb01dc0c18d71279e37a46a7929303b2017c0fa8e11070a0bb40628d5d0e4a20e43a287692822063400682991c4638d46dcc4fb27f535c671193ff272d35760d28077279e060c6f481f51c220bb41c28d4f2526076402f80c50e4a20e43b494111c4638d41e3cdaf09f6069c0d48e2b1aba3514312922f055a0a5a0c1cd4f00ee4f3c94981d900be50449cd81831b3236149f582ef0189060e1e3941100ee4f3c36893f1030636e4615931f03f2378470a8d710c4a382a98fd3f103061b446dc8c2b281a353c98f81fa9b734fc40c1940d078e07646dc93f703f2504c9ba8d6ea7ef4fc4a06939b1a9e01dc9e7929303b2017ca0f93f70189507e6dc93f1283d36e69f881851b714fc61e393f08307060ca0683c7273650446a78077279e4a4c0ec805f284203149fb81f9284737841778e14a7ef01dc9e78d4f03f64fdc3855421878e076439188370ea2507ca029412a83f1c9c413873b0e4620dc3a8940d0f3a01dc6a781d900be1b440fd92891b46507c93fc20b24fe4f0aa0fcd77281b0f1c09e81f5271535c66a78077279e4a4c9cd81d900be0f1ca088e151bc20bbc06280df01ba035c06884c91ae210747034183878e060c6dc93f183fa4d826dccdb903f24fc29fbc2ef1bd14fc66dc879d1aaa01da6dcc1a5078e4e6ca08879d1a9e01dc9e7929303b2017c6f08e151b4a0bbc0d381a9018a355c69e872525aa48bc41c8dbb055a1be43b48db8a7d74e6ca0880771a9e037c06e80d701a2506c2648d71083a36329eec4cb098948fe6b48d2d1aca48bc6dac235247d1ebe02f8140878f353c03b93cf25264e6c0ec805f282249140628727104e1cec39188370ea21ebca0d83c727ba367c9fb8db527e637a26dac723106e1c343ce8077279e017c0d281a725aa354c6da8051007650349f88de2878f50443d7941b1a9e01dc9e792932736076402f9245018a1c9441c8769070a0f1c14982ad283d0f1ea0887af28360e146a78077279e4a4c9cd81d900be4914062872910261e7c3ce80cb01ba035c11893cf248a0a1c1a493eb078d507e3ce941d8196037418f541b80ee4f3c6a794198f224cec6cc54178c4a12f2a06c0cb01a25032a04c38322e94fce6a78077279e36140ec805f27e54fde03b93cf1b3e353c6c281d900be34dc0d48de927e707dc6b493c326ea4f8e1d9820aa48b0bb49fb47afa73650446a78077279e)))) (q (q (ReplayFast.packedGroup 6 0x49fe42686e4a4b714149ed524180ee166205dd229017537569048e1c9b9f01dc9048dd09aa3022c39288390df21c8c41b870d0102017c36882ab0462090c6d9803b002601d4085848108fe35446ea85351b9d48fe045805f00ee1b442f8859901c20aac918c2310c811dae02f876aa45301dc912c4f70b31389627b85a70b29386e39188370e1a4beca014e19869e496a6d3c2e705e23722381c077031512a63118de6831714142cc4147821a0d3c0a340bb831602ec27d8e2309521c0c0c28e111aaa4a8c0ed92409aab38d46aa82ef09e2020402f82370ed717c432041858e0602040f181848e07039c38141859c6a0bbc27d8e2309e2023402f80c50e4620dc38c81851bf21eec2798dc11a89061627d81851c6a388c27882ef00be031439188370e1a1c9c41387b90ed601dc17c8d4e8ed738d471184f100be375c2f892a08953062c71a80bb09f6388c278808d010237a49c78dd705e617c46d384a91c22078c3b54da79bd202ec0778da705ee37e23b5c18509f64b14711418589f6388c23f91891c3102ee0c58e35010238ac0c280ed01de039c6d78df91a8a0fe4708872b1bd218941c280bb05f2467c70140bb81de37e40738d450e5637a405d8e351bae08dc14c876b104e1d8432180bb00be4aea70acdd71c6a19fc33b86d11c4618346acc5f118611cae17b93de830b062c71a8e2b09de061470884a91bd218943958d559bae355437d472b831638d42548de901020604368872b1bf21bfc99c8a808e5701dc36882fb1ab20f72254c08100ee017c368808b271e0c049278dd705560f841ee82ad05e608c41a483e304ea1d943ae87ed106e1cac3bd80c5062a076c6fc83f91b5d06160c58e3509de020402f81e305ea031439288390e8a1da40c293cf1bd218941c284a9053200340c64185831638d4277808103c6017c17a80c50e4a20e43b48dd7030a37a43128385046e0a620c2cdd7031638d4277808103c6017c17a80c50aea15dc68081851c62385406680e11c36388c246851909963892717c62122e9389627780c50e4a20e43e1863d0c8612e400886409c3713bc04081e305ea031439388270ec21ee420b85f10c8211a413d823904761a948ba4e15811601dc02f86d105561ebc11884f50c8217c4711418581161c9441c86f90e4620dc38c808100be1b4417b93df054e0aac6a282ad046200dc6cd8097095a06140094dc185624f746cd4d4f811a13cc0828d4f099136e631e86432596061c5134db58e1638526d4c05f1c4e4fd470d4da7811a01dc36880e51bd20aac011928c9b3700dc04d4c2181da03bc6108daa9ae3033c191418b8102017c0c58d71011a13ec27f879d0992388c6f4841d1c3200f423f87bb1a8a039c5dc82e105fa0c1c6fc8dd7056208dc149807526021daa6b8c18b0102017c71584f9267a0b8417e830706120c0c6fc8dd71c2237a4077823703c635c425993569ae313e46aec05f185935661f98e029a7303bc0738d38985b4d4c3204c2187f237d23d7c6d101160aac01186d90dae1b4404582a70556038c12187ae8317061c0c58c2d1ab20c246108e109ab335dc03b86d1184238441f083dd06920f8c9d38daf24c2380a6a7c02501c5340e1579306985b30847088309265e380a610c3850c4637a25dcc4ff0ca91ebe07c82de8f3b1b440458303055600c427f84c88e8f0b8432a462389f2060e181865480ef037406f8d4f0306039c03b8d2f0f761954a0d43c7a79e37a203bc18301ce037c1e392ef0c4607b471583c70c4607b406e80df00ee195471a93cf1bd207ac708838503d21a0c33b86d10c4a388c3a38e2f1842086c10e8c0f185a2f042a8836f06f630ca3a3c0df01962ee21e3c62303da060c07380ef0e0638ac1e38df88e071eec6a243c780ee4f3c0c180e70c4607b46f481eb1c220e140f48d77021a504405d8d4f2526037420b8e351a8a18941e38dc125aa085c9ca4623830603bc07680771b42188c9448da28c47060c07680e71a621eec6d58077279e367ca088db10c4a1b446d28623070a10546158da7095a139460d4623830603b40738d310f7636ac03b93cf1b3e50446d8862501de368405d8d4f252636941c28daf03ee358c08683c71b360904165928e878f017c01d82350e060a620c1c0771a9e037c06e8183078e363c27d860128350f1e0c18d4f00ee4f3c94981d901be037402f83c70c4607a40f581ed1aba35c4062872510721d143b487c30f3a18043ce84fb1bd21d1c712810d03260e1470847479af61d1c70a479d9ae637947048747821a0e140c94623878e060c6a78077279e4a4c0ec80df01ba017c3688db503f207dc6ae94110e8e188c27d879d0f5e1d1441c8725018a36f49a6838518564dd43278db08f5f063c0c8810d070a35ba3cec0dd01be01dc0c181f91aba353c9e7929303b2017c3d78d0301891d1ea088db503ee07e41e381831a9e01dc9e7929303b2037c02f86d11b721e7469f84fb1b7a4d3408683851856064c32787471b6248b441381a909561bf439d8d492786305494592289a7f36a438281a925dd1e760d28db92822037406f8077030636d40fc8d5d03ee0f1c3ce8d4f279e4a4c0ec80cb00be03143918725106e20e438687450ed21f0c6ac8d3f09f638940868193070a3694705930f282e00240394e259ade35d425a94169a7f38241c28d3e9b73) (ReplayFast.packedGroup 6 0x20e43b487450e4620dc38693f708b2061461483851b9a36d42f892ba985319dc33f860d017602043688c2b120e064c0c88c29001a042c0d2864b0526357c6d482ad056201646a48cf581f202b20c2c677095219fc22c860d01764fb425486230102017c32680c5030a371c67a92411bad33d607084f31aa2105c6e94185817612d425486770cfe116430686230102017c32680c50e4e209c3b08077030a33d43d780cd0cee19fc22c860d01764f7405d84590102017c062872510721f0c39188370e1a36a48c48e2d1c72105c24b942099eb11643688ded261a17c41e18c28830b12a4311808100be1934062872510721f0c9fb86d101aa038427b81850e8f0aac9f782a68953188c25a808109f212a49f38747271e37323a3c08100be031439288390ed21d1427c93f701761b441c289070326064400681a505260ab415882af1aba1d1a254c4f90952060c6f044a98c4612a427c93f705ce060c9898dc726a611ec040805f018a1c9441c87c309f202ec32a8651019a33d469ac5190022494a311c1e303b64e544b244a9895212d49f393f70176020402f86d1018a1c9441c87450ed2188c6e68385120e064c0c8800d034a0a4c15682b1055e1d1e69a92d71b65188e39388270ec213e402f9354895302ec040805f09f2188c3a38de103c603149a9872508f611fc41c8de30e8a1f0c8c4939b0caa12a40669421896e50362658518a7df08c415693eea8170c043d74d3f8df6372469f8dfaa7ef12d49148df88013020402f80c50e4a20e43e18745017600d40048005000e00dc25b818f27de352426581a5055a02d29f7c08100be031439388270ec202ec91a827506921cda9c7c2371ab94d4e0408dc726a64fba999c7bd08c54b1632692c50e15474607080d50da20aac1538231055a4742327d33305d63722313c38514f112d605d8077096a01ac9e782f90c4e13ac9c7865527ee36d408280e30c9e25aa9fbc0bb00ee4fec262d20909894e3e27582f908b2353c9ed87048c4f12d417c80770c4e078c9c783f9231e2592313c4b505f24f3c03580bb030201dc36c86d10c4e502c1fc83dd07c20f8c1a4836727ee1c2ca0681051a9e038c043896b03a618944368dab03523502a06c0771b3e35a4082810d01c64e9c04381a91a6d4fde040805f1aaa501417780c50e4e209c39d84f527ed502e31384b505f24f3c03580bb00ee507c32a940b1b6a04146a7940d01c5507e27b84f927f6505627a8e08a80b13e427a8e269aab13d46f24627896a4f3c03b8627280a4f6c2cc8d54a80b189c25a93cf09f213dc6aa4627896a0be49e780bb010201dc02f941f0caa189c062872510721f0ca029414a83f12d49e7808100be13e431380c5283e13dc708541f8e4a20e43e184f9096a4f3ca0dc4f7030950566f08db51a9e4c5c705540d9c3e382aa05d3cf017601dc2cc93fb8da2388c6f48e3509f64feaa02c72510721f0c25a93cf00ee500e2cc81858176020471a8de9030a4c5c71553f7a78635ca98bc417282d35566aa8de892cb078c70844b580ee12d44b284eb27b60bec38584ef1a9e1c146ffd2091c55259625a86d105f601dc1ee83f3245602ec98b8965020a353c0718dd30e16022c4b586251b8d259625a80bb262e1c2c36882fb00ee0f741f9922b12ca37fc27d81051c02038c045896b0c4a377a4b2d317096a1b4417d807707ba0fcc91580bb0cfe19dc22c93db0e1618342f88965020a038a98bc4b507f24c5c27b92bca62f12d436882fb00ee0f741f9931709ea37fa9efc07705f61b441ee83f307f2368a98bc4b50e161b4417d807707ba0fcc6e58077096a0bec36883e10692020402f82f30be24a9e95380c4a57b076c6d744b5896a01dc9128e109c3f022ca0a896a9c2f36d46e68d3f8cfe19dc22c93de896b01dc25a84eb0b324af2262c4eb00ee165405d81810db21c1404684c50f7646248c785a70a1a074c70b8d3f1c3e120c4fc52bda57a4c5c71a52bd89d64f6a25ad2291bae4af49ed864d01761b449fb845909f612d4a0193fb870a4fec615540380da01dc70dcde9020a4fca25ac1e30102017c062872510721f0c3b4874501761b4470d922d020a0e1411b84b5096e241c0c88293099602540d282ad016635229fbc0bb0cfe19dc3068e2327ba38d295ec4f90c9a4af427a8e22a57b19fc33b84590c1a375c0f1808100be031439388270ec2038406a80bb0da238d42f88c29070a0f0c6f492bd04f94fd63db88390f854fce04582f701c54fc604684c4a7df017c0628723106e1c3403a80070c814fb66e693dd1b694fae6e3872b1a694f7e30693dd8be218f466e53c79a7a1cac6f0539b83c602ec040800f082e064c1c284a8a72f4cac6da5395a31e36929c7c1810da2076c9748da506ce0f829bac0f725414d5e17d8d4ea6730234264532fa456038a98fc64325954c3e6d593a71ae94b1617482f31b914aae1a792a38c4a2eba950c06b05f2038a94ed18f1b4134c68c78d9f0e5634c2947cded0e56352211ec7450ed21f0c11e4601860e180267cc3e5181d0a6614c859899eb017c2f78640828f078c0408146853314042828e26847f033c070831e847b0e1417681e301021b442bb8575096a189425c8299121a0a5c265800d046a08fc11e82ad0dc606340d2809522ea33d467c805301694a2e2829289860e1952404c809107e)) (q (ReplayFast.packedGroup 6 0x6443b58089243e34e43688077034600b408387ed25ee1d940c8864d0ed6371469c84590e0a34d46fc9349055a352a6e2c0851c55352e22c86770cfe183402f8e35246a17c496583b3254d34d63b58089243e34e43688077034600b408387ed08b21c1402f8d4b1bd238d4041823725c619023f6c6d101c20aac69a476b88b21c140048d9912c236446c0876b03be02ec8c78d7c8ed702140048d8701de48fc6ca476589f24a2427c8da909f201dc2cc84f90ed6371404480770da2068c010802f0eca374423c85f71bb11d960c884f90ed63714044921f00ee34e436881a300421954181802f1b4e373c3f6876508f11fb670c8d728ecb017c2f792bb0eca35dc3f6834f2505373e70c8d689b8b01dc2cc87c28ed713e494484f90ed6487c6d481911a72369c32a83031a9637066e98e191ae936a600480770b3202ea69cc07701da03bc95a8d389a97105c27680851b4e01dc02f80c50e461c9439388371072209c38686f90ec230b497b86d1011201dc0d18115020e487c02f8237002600e46a5834f247530b6368808900ee068c08a8d5325ce371a3b5c4f90012364494481910012361c03b85990012360432a83031b0a08dc276808505ce03bc02f80bb18591c869f387211bb90646004879100ee1b449bb876b1b1636d404481a3005e06443128da19c16357627984c883231dac0c882f71bc13556368808900ee068c083921f00121e4402f808509de18946e38d69069e04fc39e88130e52031407680e71b3e49ec69b476b8ed601dc2cc876b001201dc6aa808d099200bc9068d949aab4ddc3b580090f2201dc3e1874505ee353e9fe8de88e8b1b64368874492c30024a0c476b8ed6038406d9377279e258490f86d101aa01dc0d1802d020e49940d286830cee4e241a4836f1a9e033c07080090f22467c19183e31aa23554312930e9aab35ec9d38db09aa335a49d38d9e92c300243c880771b32353c99d476b801213dc07080d50f2201dc368876b280a25840d1802d055635543128d4f09ea38724b0c4f51b1d1dae07080771a9e002405d93770c9a038406a879100ee1b443b5921f034600b408382ab1a6a03b40738de912c218946d5927b1a811dae27580e101aa00243c886d11b3236046c8933b010a1cac1558d2f0462039c3b54d3589d600243c8805f1a6a020c0628727104e1cec69f86251ba630a46ba4d3f80be35ec6148dda9a6b13ac07080d500be0f1c6e38d69010a0d3c06292a9261134c60f28d7b1aea33d63128d6898530d3c09f49619b6249ec6a449079bda17c46e347c3801236523bdc2f11b8d1d1604492650346008408a80e301ee04040eb47038f6a1c320c8c00900ee1b446c58de1011206421e3c00900ee1b446c88de703234ae40d140bb83ca35dc90f8d94801301dc05d800901ca03b40778191078e34e46d080870f7630843a2870b1a7e37cc27a940b0e0637723a2c30909f2498499743c78322002407693de85274e547084191832202ec00480e705260f1c69e8db50f76382c381c625158519166e68db50cfe19dc3068e090be23372313c81f0f5a1eac1f643c78da202ec3138191801203bc07681910012039c0768d31078e002407393eb01da34c4149928f00ee02ec32287031c4601b470d47038cfe19dc22c85f10c1a258470d464581760a4c33f867709ea18349ee8e22852713e49ed800901de03b40c8d29d1bf1002605d8191001213ac03b8293098b166470842938da202ec3138292896b1cdc3224293801212d405d8077052612a425d84f109de13146f744bb8db21b546da8e35231e102c6d883e5151512a691b8dfa852700240c987031bd1064e2758182801302ec00481918e1618f456140b380be4742004d3f7096a02ec040807700be188c00493cf0e42031439288390e8a1da43e184a90ef633d40c88db51c1213ec7058e1f0c4a505c25d800f0022132c0c78295034a0ab41588d3d01f202ca0c8d41f0e42188c04086d1070a30ac48381930322003408581a505260ab415882af25de30a43128dd527f533d63bd84a90c46020402f93f7096a00249e78721018a1c9441c87c30e4620dc38c80bb19ea36d498b8e0b011a1eec2798dc11a7933d625486230102017c9fb84b500124f3c39080c50e4a20e43e180772836500a614cd5f1a92371402b8cf48ef700249e780bb0ef6507c6f28deb00d612342fe84768ef71dec0048077279e1ebe2cc8de88ef700249e78de10952188c040805f27ee12d439080c50e4a20e43e1941a895300240c2c3072679002631180bb0102017c254864d018a1c8c3928727106e20e4413870d0e8a1f0c3b0818500121dec7048dcd1b6a13ec70592bb282e17bc20a91931c0d1dee311808101760e140c980050e8f017c0384009830a188c040805f095219340628723106e1c3425a80bb00ee002470494151b9a378403684fb0f5e382c06687472326381c01e8d508e8f031439288390f8619fc33b85ef0c0a19042468d34801306140048dcf1bad00260c286230102017c254864d27ee02ec614808b0e8e1dec06c80e10bde190c9fb808100be031439188370e1a48b471380091aa301d423d84769853061425480bb24524fea3bdc08b018a1c8c41b877b0da24a9c320834904621cdc15482ad06291d1e04593f70da21d1a0c2c6230102017c254864d018a1c9c41387610e4a) (q (ReplayFast.packedGroup 6 0x37a203ac07505da0bac6e640758ef63782004c6d100ee064403a8009060a0f741f083e306920d9c059827b07f24ba41da84fd0e8909ee00486fb032102ce004819101661bea060c0e30a0a37e2059c191001201dc368830507c20d9c9e783f909521c2a004c19100ee1b44149808d0012487c0d1802f0992038427e83dd07c24b941f1834907690026149808d04f601d405c80c10322002403b86d11b02361c1e38d8506020f741f082ab07c60d2401880b309910f1e13d8009052613ec25381910f2219fc33b83c70e16183496f8a7f147e1eec93a43c783220c245dc4293832201dc36882930112068c01692b70da20a4c044807703460064016921f04f606440048791078e1c2c69a84a924f649d498382651a6512a603a80090f224c843129322878f064403b921f0da20c241ee83e125ca0f8c1a4818b076b1b4404480770346041c93281a5243e35dc9d38dae852709ec03a80b901820644004807700be1b446c08d870526022c927830105560ab41ee83e104624a12149c191267e258203ac191078e0ed403a86fb03220f1c1da807500ee1b4418283e106ce0d241ee83e3279e02341fc84a924ca068c14981a5020e3544177870a895301dc1e38191076a1cdc03a43b5832201dc32793571a7101d61e3808d00ee1b4413d8075034600bc26480e109d613fc962864080eb0f1c13d84fb0322002402f867f0cee36046c78d8705ca01d4385860d09e217c41da88af25010f1e0c880090f2201dc36884a9279e0c141ee83e107c60d241b383c71842193c0449265034634e40d2810707f235443aec6250e150f1e0c884a900ee1b4418283e106b60f749e786d90daa0f1c3ae92650ec21d96110840e8ec31b443ae807703220f8403783f926511d7600489611b0a0b8c9bb8d86878f064425480770da20c141f0835b07ba01ac02f86d90daa1d7404492650346041c149840f044a038c2758761018a020c04283c68ec3064403b86d1060a0f841a4805f0e4e209c39d813f032201dc368830507c20d6c004936885271b4404480770346041c0169265034a064418283e106ce0d241ee83e3279e01ac02f83f90e8a354406784eb010649ac06282931ac51d760c884a900ee1cde368830507c20d6c0048d888953064434186770952193c90f8d390dff4eec9a583f306e1193e07780ed032200249c88d7c8953064403b86830cee1b4425482e107ba0f841f183490dfe022490f926503464b941b881a5005a041c1f982ab0c9e354237fc6d1032201dc17083dd00123604172935d1b0d12a6254819100121e4431f870a895312a40c8864106021bfc04180851bcd1bfe004879104f60644254864106020c2469a870b00be031439188370e1a30b431286ff1ba51906368808900ee068c083802d24ca069490f819100be0f741f092e505560f8c1a48d51010603143918727106e209c3a8873b041604fc6b144a984f606441d880091b0e36446c084a909d613bc9cb44a980123644042819100ee017c36880c525021c9c4b08d85104e0c243b092e107c109ee0c8800900ee1a0c33b86d105f60f741f083f326ce0dc20c8c00900ee1b4413d8d8b0112068c0178da1001209ec3c881911b9a4f3c6f086251b6a11c69458e108527017c39388270e764ee409f4191801209ec3eb819103ba0a4a0c8c19104f637c40048d8b0da2022403b81a3022a355c69c92e70e1a20dc39182e5010a017c06284eb098909ee13d808d00ee1b44254800900ee11c42cc8d948953068c0178d5c88e313f43e1407589f6002403b805f09fe1e7499c802f083a48346c68d871b1e36046c2803d08fe03bc03a870d106e1d749aa427b80121e443b2827b279e258490f8d310eca09ec9e789610da2022403b81a3022a041c017802d032234e490f92450ed6017c2548e1d1aea356c6f38039010611c406284eb09771664715447180d6017c3918727106e209c386873b00e604fc23d834908e112a63b2827b279e2584368808900ee068c08a8107005e00b40c88d39243e49143b5805f010a12a406284eb09de48e2254c0090f224f3c035805f0e461c9c41b88270e1a1cec25486251bca354c9848039069201cc23d8471850e038423844a98e4620dc386806b00be357c713803900e611ec71c85fd08e909ee3b587650322002403b864d1a9a487c13d81e5017648246b9427b83221d943b5864d1a9a34e490f8dc10eca19340c8876b1a9a022490f8d390da201dc0d1802d020e1fb4341867706ea00243c88d4f04f612a427784b3097509ee9a480850da2022403b81a3020e34e490f805f018a1c8c3938837104e1c3439d8d3f185209ec9fc807084f7021402f80c50e4e209c3b08723106e1c6415680090f2248d431d87370c8209ec258800704660d3c04d8d65058a34b2614c05f1ad630a46e44d4f9aaa490471a4d4d801201dc6cc89611b0e36446c78d81010a13bc6a692090175353607780090f22017c0628723106e1c346a68d61069e18ec9534d4d81de00246a7811325ce35326a7c06d0116002402f92fb00e235fc01a803d048600cc20d8d8c8ed71d943b593cf2452353a6e2c3e50415353e0048d4f0f2136a66f48d4b8c4a38d267accf51af534d66fa8ddd0c4a37ea3b5c0090ed602ec27b8da88ed706443b2864d0ed61b4404480770346041c016921f1a721fb42cc87650c9a) (ReplayFast.packedGroup 6 0x38d46808d45032306a44f589d7032227ca3b5d2251bf11d1604586d90dae1b4493982a6818300243688d291a263434312838519f102ce06080b306064c92060c6d70db201d4059808b06061b4415382ab04860b7c06080f50046038c28281938e8a01da060c07501660c0c99286d70db2022c18186d1054e0aac12182df00460ab40c98da703c60204060876b01e64cd23b5c0091a223434976806307ca48d2060c0091a2a03cc06040b3a82202ca0c5c48f00f502ce059818b1c5502ce05984a9231e1d160b68e028c8b1b6436a816d080d12a68c78076816713e403a8da703c6020436c86d50da2102c0598dc71b9236741c283e501e223f46078c09096603146eb87230b2a20dc2cd8751042102ce27c859901650a4e39480c48167018c36a86d900ea102c6d381e301021b4403b8de9070a37e41498daf07ca03c460784b3018a1ca4409879f07821dec05942938daa1b6420586830cee0a4c25a815b06e90a4e36c86830cee1b541b68407096909ee96492cc80eb1b4403a80d101ba076413d8d8b1b223604042806305e25044a0c8d99279a1cac15382ab09de35fc69782ad00360104149818901d236da149c0091a16133c8c88d8c84f701d406e80d1001219fc33b86d104f612a468c864505261d146f04293895219149a68db50c9a01d46e6935b1c16002468c827b03b2032c06b862505261daca09848f0976018c0048d19010234f407480c50e4a20e43b4807b052a01341598dba8ed7002468c81fb0c8305b46fe44a984f601d406e80d100121a0c33f86770da219143208d1f1ba612a41ba8d75069e1dac6f38745855600c43a2476b9c5a1b441c2863d175d12a632080090952347a320c6450c9a09ec03a80dd01a21b64341867f0cee1b443d783750ed607b432093cd0e560aac0e980310e8a02040048d111a1234a46868d0f1a0a018c1a784ef008206a407489d525a212c44e6464180ea1dac0f686830cee1ebc1ba864504f6032c06b8641091e12ec3e147ed8c4a49c23e1c6830cee0dd432086d90da2074c3e183850fda18945e089e1181e4dec69547ed8da2376c6d88d491af60d3c0d489c48f871b446f68cfb1b8e34dc6b48d9f069e06a44e689c5032227523b5c6830cee1ebc1ba864504f601d406e80d10cfe1b443b582ab006201dc3a2c7450c0a462a3b5cde9070a02cc3688d4b175d193e20483228c8b504403a44c98da22ebc5d384b1174509ee040807503b2037c95f93db0e0a193413d8e0b1b9a36d4704935b082e0a4c6b7810d099218946f093c7279a36ec02080130df220e439280c501d24d82264c6771b9a037c9ed8db51c1217c40048d190cfe183436c86d10c8a30c40c38e11144e37f40f683c782ce0742149c13d271509ee33b807501be4f6c33f860d0d061dac03a80df27b619dc33f860d257e020406580dd01ae034436c86830da21ebc1ba84c903da1f0c1e3828f279a1cac15382ab03a60ab4118864f04f637446b38d9d27d636cc20b810d0352010407480130526025a13dc009069e342413d8d788c9f00243278d1104f63762327c7ed0c9e09ec97847ed8da22eb45f5818713a5193e0048d1d1a0a34342f881a913a50f1e33b867f0c1a19041e3827b0c9e37623e1c6770cfe18340048d2904f638e2264c6830cee1ebc1ba807501be4f6c33f860d0196035c03b827b016613223d7c07503ee01dc3bdc15b1c051dae6e98e2d25c61dac1ba8d75069e18f45ff476b83ee38aa327c34f0c9e0e146b443c78da20f1c3b0c385254519060048d13070a19023a2c0fd0046006c371c49300f50ed6291917a80eb1b4403a808b05ee0aac01183b501fa1a0400d807b2322127c29b44c98cee19fc3068dd909922fac9788e3489931b442bb85751c6a34049788bff175a1884262c3830dc645d21dac0770533041427b80e2852733fc38e4189a59e026a03ac67f0cee1b4403a82932832078c4b28e0b1b9a37846da92090c4a183470486450be2062461842938526362c92d80ba8527496c4b2407580ea4ddca0c84c905260a641da84c4853337fc341867706ea0ed422c82990b3202ca1dac50107690a661c286d1175e189414c8e34852713249bb94190cee002433f86d10c1a0a4c68c8e0b1b9a38246da806701fa17c431286451862061c7088a27249a4e8403d42938cee4ddc33f860d09925064341807506ea1b441c282931ba635d471692e3069e2eb2149c4c926ee506491282928e6f27141dd89d68c9f1b441a78d731af633d46ac464180121b446888d09255634a2264d37728321a0c33b807506ea37846f38dc71ad20d3c1e392091bd112ee024807a878f37b467d867f0cee1b446f2860d120e2eb45f58bff03230e0c2bb85750dc638ba059cdd7069e35da03bc0091a4901d603b9377283206440aa807726ee50641e384bb2412064403a8e1124121164a0c9293099237bc1c292090da213bc3128909185608f46d788390e4a03140748d45091e02ca264d2091c6912ee0c881550cee19fc30681910db21b4425d8e0b1b9a38246da8e170be2189461881872592289a25dc4bb0b320a4a254c15b1c010f1e9bb807709ee0ed627a8e2b1c220a4e71a83850c4a385213dc4a10c36487403d4191801219fc33b86d11a22346468f8d29070a189469292090c1a356468e407780ee1eba059c04901fa01a403d407789ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4490f867f0cee1b5c320864f00f608842489377231e4644250848f0bca13a43028de904d611c49d68dbf1c5a350497182b315f112462488d6c8c9f002468b464182da12ee0048d1f1a2618949bb8d28878312ec25a426f9bbe1894702418b80ea062c07e80890db21b44137872b05ee0aac01681a103ae4dec191426f80ea487c341867706ea062c03380fd098a01ec1e080890db219fc36a868104de102432082532322123c24f8179085a191608a80328c83062c07e8640898b012c262464181121b44191864101ba4d1a137c18b01fa019c33b86d502ce05cc262807b09421b1c137837e898b022436c86d126fd09be0c5837d04de06043c884c50c7a38e2262c4a10c8a487430f426f8316059c07e867f0dae013495291910bca09ba238c4b519ea12c4262847084df022436c86d104d609bc01682cb26f9191607e806700f619fc33b86d70dc6126c30685eb0c31190636c8323064a037416581d724c913161a78dc70c4a376a25dc4b11ada124423843c185fa01d40c580fd0db21b541e0864e89230d3c6e54471898a2ed21e0d31d0315064603080631acd062e0c08791011200243688d1f26ee34a43128d1305ee0aac016920d016707cc692407580ea4f3c0599419060e194c2fc8d9681834ddca0c40b3818237f40608725016506163208d188183030405980750d0619dc0c5818502da05541b783c1032238121e0c307266e380a0c2c0b303160614322423d8922180a0c5c4a90165061605980750d0619dc9bb80c1030a05540b6836f1c0a062c0c8c3c11c01062e03a80b30316061608082f9030a0c8a0c5c0b302da08b42c78e02830b00241ff8d16818301d40598009279e344c0b68dde816701d49e7806b00121b6436b80b3018234647058df11bc211c46da862501fe061403d804b009a012492682d71a6634ac4d74185801234642508e1281831b5436c80b3081601d49e786d1018237d46d58de707ca0e146078e2b251618f471640c18daa1b64059840b00ea01ac060818501fe06441c2823d031601d405986d50db2102c060818503220e1411e84bb010e03041c2823d01fe4f3c03586d90cfe1b5c8c8807b09421794718876905ae02c4286858e8ed3090413544bb8db24f3c36b82db070a03fc035867f0cee464403d84a10c06179425d931f0db21b5c16d86d11bf636c469992b289770904134419181fe1b5436c840b279e1c840358ddd1bda367c1f28769091e12ec6cf8cfb0db21b440e981911a6d1da69e78ddd1b3e0f946f480f109de078c9498de500ca031439188370ea21ebc2c746018196033c2cc4185830a01d211ec6d70da2012c024924d009e34ac27489dd13c212c44ed40c1a79e002468a807725160302059c07500121da411e80b31a3108f63b48075001208f40598d1e847b1da43008075047a02ce07e82f9016508f69e782f900d600243688d291a2613bc3128385121a30ac11e88390f6e0a640fb8d090ed6347400493cf1a260e1498f85fd1a4d1dae27784170da22424004864308ca11a423d8543232e169c69047698c0201d417c93368c0301d417c937700ee03f4059c0b306450f1e2778e34816703f417c93cf0db21b5436b840901660f1c16e831e878f03f417c806b0cfe19dc024807b06ee128424786030519051e2818600816701ac1bb937080eb01d4059938080eb02cc6c080631b22021403a8d8b1b4e361c3c886d11afa077c1f280f1078e051ca0c8d99011613bc91a82ad0c7648c41544761811645ca1e3cd95016702cc1e38dfd0e4b00240b68d18878f02cc03a8e0b010236940ed8761269a384c6fe8df11b4a03c46e6806305ca031439288390ed236d40048d1900ce03fc25083c700f6378400b876a878f0b940048d190db208dc3128295055a0ac469e83c725991dae07f80670db21b5c36884a1254a01ec00d804905be0aa23b0c1471c2115de18186588993019c026807a828f1414a078598816702cc8c78146898b0ee426443c18da20e143f641938aee15d48ba4147832602ce05980750db21a0c33b86d508161dac0a38df51c5a36ac1f28e2b03ee0dd43cf41478ed6037406886d50db201d420580b30d0619dc368877b03ee0dd40a382a7098a367467b8db11ac60d3c1e044c5855a1a0c33b8375096a369c0f18081098a0f94078935f09661d843cfc63d26bd1d866ed806324691316341867706ea372467e8dfb27ca0f061e0863d17810f0625a85750aee1b44262935e828f1a0c33b83750daa1b642058da70da21ee40a38d9d1b3e36c46b1834f0ec1051e25a85750aee078c04086d107ca03c49af84b319ea0184062872910261e7c1e086250c4233ec6e3834f028e2e7c34f94088783078c6ed8ded069e0f023dcc6d11a6a4f44938477b80ea1dec6fc476b80ea02cc6d381e301021dac6e98df51b560f9407887c31c56166427587b88f8737d46d583e51c5a1b5436c840b0da2379c1c2863d181d1dae03a876b244a1dea262c621098a2e7a3dcc06301161b4407082a7055a48d23d7c59b04211dee03a80b30ef601dc6d78dd701e6012436a86d908160f9471a87af0c7a317a3d7c1e3010203c40318da709de031439388270f721b5436c840b07ca019c0c585750aee340427780630cfe19dc368860d1c46105c2f88469181a31bc34f83831c5d1dee36a86d90816074c6d786d107ca) (ReplayFast.packedGroup 6 0x3b402f80708f870434030927c88e3076c23847b98d224d3a3dbc6a724091ebe04591de8f3f022c8f0477b80b646823bbc0ff23091dae08191a8816b021c05a40b1810e02c2143c06b050d130e04684c2898f0234263428b80d60a2a144c06b05110a36035828c8557022c15542a381160a8a152c08b05490a9e04582a68ed3022c8b842a981160aa21cdc6d1073511ce0368472829b01a40a640af810e02ba056c087015901ee033807a87431b441d0439d8da20e721ccc6d107311d760449154833b02240ce419b8112066a0d0c089034111d6036847488ef01b423b40bb894e02ea3a1c00925fd108e21191ba8e7b03fc952473b801234a2399c0091a411cb60048d1e8e57002468e47298012346a393c0091a291c960048d128e47002468847218012343a382c0091a191bfe0048d088dc7002468344eb80123412262c0091a1512d60048d188967002469344918e1e20e4399812c88f318c43704071a79601c2238c0810216069c0c6446b89ca146221dc81d0eed103607792e6880b139c8cd43c18c6a0b5a13dc2e701e20f9418a426f8de20ea48b341a383c6068c9d2820a847b033432b41a383c6018c1a793c2830b191c372410780da11e2062c1030a31030620686dd080902ee03a86830cee02ec90f86fe817701d417d80bb26de01d436892b107c102ee03a86830cee02ec915837103ea031407e80c1011611c400d807b2742380a060c0c500ea19dc34180bb06e207d41fc867f020e0304701920924b6183438587910db2074c0a88d2b1b722862083c0fd00ea19dc341837124560fe436c827b00ea07d417d80fd010e038c02483f90db21a0c33f86810596054403d825303a2052401980af08d610ec21640c180ea19dc34180bb06e207d491583f905f61b6433f81d30182482492d860d0e1650643128dc71b3e34dc6f281a90be221cc14c40c1818201d417d810701aa19546d4410780ea0fe4083875d1b3d051e3d087c6820f01d406286770d0602ec1b881f524560bec07e83f9257a02146eb8de91a8a018c17581a901d249aa062c64f017701d436882fb07e64e8c1ee40b3906e1d0a03ac0b31c0201d40598dfc80eb01d490f80b3028e079c0c086830cee0dbc3c880bb279e1b4404481a3004200b4143830704dd02ee03a81810d0619dc90f80b306de1e4436a81850db2101c25a84b3028e1b4404481e70346041c93d8085032212446d3918f017635b409f873d10261ca40628df901d634ea0a3c075030a02cc32781810d0619dc90f836f0f221b5436c840709d637f41e08147279e1c820a3c075030a02cc32784eb03021a0c33b921f06de1e4436a86d9080e12d425983c1047a483406e81f3028e1c146d1423d898a019c90f867f0cee00b408a8287051605e4066830700f6128c11e44eb80ea131403380b3243e13ac065807b0dc64d1424f81788dc71b5c8c884e889d701d426280670166487c04486d90da249940d1811503ae05e4079849f00f512ee03f80eb056a010404b40b3816605b425440b380ea002425d80b31a32059c0b98e0d26d601d40c087d71b4a06146f880f11c1602140048d19098a077403093cf0e4201ac04486d924ca075c079807b2322123c23d84eb1c0e382406284150a864ccc39640b3897601ac03a80090166347c0b386e303e638aa371c0091a3e131436c926503ae03cc03d93a11c5502ce0c284bb279e1c8403a80b302ce051c37180dd03e64ffc6d7870583ca37e407883e500c2021404486d10e0a06840d292688e0b0184042806b005a041c1438349027e1cf44098729018a03c46fc46e380ea061436c93cf0e4202cc262806b011249940eb80f300f613ac37193a11b5d13ae03584eb01c60c1c24787048dc701d493281a5030a4f3c39080b3028e079403080850dc603c41f292688dc701ac03a84c50db249940eb80f300f606149d08df8828f02140c293cf0e421b5436c840b00ea487c6b18d6b07ca1c8c37184ed1b7a051c6b94723a79e019448e8d73028e33d2059d21f001234549768d091a1a07941f280b30012487c6848061010a49940d2820b0eae204c39480c509d6166469244bb801212ec98e8d188977002434084bb2636347a25dc075243e1a0c33b83750daa1b640c2840b096a369c0c087910322021425986e303ca12ec06580e50e46031225dc075030a487c341867706ea1b5436c840b097605cc262806700f61284363837e8e47487c0c880890da249940d181a5020e07943918727106e209c3a8873b027e0d3c6e48d9d25f23712371d21f1ac635ac0ef80f107ca031439188370ea2082c0d28d7703e6499225dc4b503021e4425980851b4e487c0c8808900121b446888d1525da3424686834f03ca0f9406287230e4e20dc41387510e76067c683811525fa06820cfc109027d06160c2806b00ea487c04486830cee1b440cf81e7034600b49c4836f07fe4e4a0cfc18505f24f3c0358075243e1b6434186770daa1b5c25d840906de067c9b8864185ba03dc19144bb830a0be40358075030219fc33b86410f224e24146801b005a00c490680cb097601ec8c393770942180a25dc185279e12ea320c18505f204140c5c3770645061603a80890da2062c0f381a3005a0614238c6d12755061603a818b243e1a0c33b837500120614368808903ce068c00c8021005a4994080927b0302)) (q (ReplayFast.packedGroup 6 0x3574315481b90361cba1aac355109d38c63c58e30a00f0cac8f44f259fb6401c0d48f24a29300dc03993c5100d3f7604380890446074a7b6c7fd109d38d606980c7063d38c641a86b29c5b0bfc12482889c3f0be470f4e2b80aa02c2127c24f04a21a2a711c68b04a2473a70fc241051138766ce83ad015d386e2cb8e178196146a70ad3f50979384e082851a8deb018c11986f4833707c41ca819a9c231a743734e0d83d6038a705c50308ed0a8e12182a29c1316ec8b64e078bb238168b586b29c0716ec2eb4e01a70a1ad26ffc311230537f632e8dfb8e1220c26fcd3630af51c5e3d087169beb189425c47498e921c7c04c4df38fe61f5a683c0e7006e33fc2d68517034a341a6f8c045025937be045830101c537b618282868923120c2484deb80b600ca6f4c23505664ed26f3c5cb1bcb1aac3454de386320ea431a80a305b537862f586310c6602d26efc2e3046a0abc14a4ddd83de046c0a64ddb83ba4abc0a24dd983e20e5418083d68f3f0e543cf4dd78c5637561d8828f0731374e3f488530fce1ffc31e86290cd21b92192c0f701610c7619280cd063937468f187a69b9f0f2419a83989b9b02ac0eb4dc999ee103a6e3c57123a5369e1168da69b8316e42ea4dbf8fe6214a6dec5710b6936ee37786e09b7304540cd4db78c7a1b9a4c1c3b126a1258e222853e929f258c0408085129e148c2c087e70ffe260a6dac691107536ce34285e49b630c041ef4daf81f2146a6d5c6ef1b530df43654da78b6a103c67b84089b4b1a443974da3862236863978d9f8e1219826cec0f90161366e2c1859c9b2f20ac9b64d958ce2174a6c6c3b90715362e225853e9b131cbc3ff862e9b0f1f7c3b84983810a020c4c14d7f8f2a478c9b24983930618b631e862c9afb08a42044d7b87620e6a6bcc74d0fad35de3ef87c89aeb1fbc2ce4d73885e14da6b7c30107b935b641586b09ad704ec29e4d698b92171c01941b98b1606e26b3c6790bd5359609b85389ac70c4415c4d61874a1b826afc561241d35763ff872e9ab70e8c3704d5986560e326abc24305493556042807f09ad354e416880a9aa34e1435841b9810201fc10381b89a9f4f043f28d4d905a1ac26a5c5bb0c5d352604284ef0f59351600c8264985b082c61680969a7f01540574d3d80ae09aa69dcd3d03c234ea69ecfdd03ca078c7b64cff820633fa69dc1e31f3934e694d87189a6b06bc04b4d3381d6133c021809a9a6300f423f8d2f88ca1c0c0394d2d9a56432424190c49a5711fc24090c69a5307bc08d819a9a4f18d42744d25819e033432a4d2185f60c7a68fc0fd1a3b013c8d04d1b83ca0d3c09f484585d608dc42244a3809a128c03d4d19863e345e07085189a2b041418f4427884e10943454d1384664bec92b82749a2304141914d0f80d207d40714d0d87fa1b82685d3c5013133ee1ee83df074e33ea684c5830df90c6e17e831a9a0f132c04c4d05820a1462680c2ef258d33fe2d6822e99fb0f7c67dc335239d33e617d8322879b0f340714cf785f607e414c4cf583f23082618c113029930b638d875280e300dc0d48070920f14144834c298a02041a610c309236d303e20d8bff8a0247225e0c0b3031d2ebe1958386973f03fc8d64af9806e1d1a53fc457006209aa4f9c4f5239127861a087850f4a0f9a4ebd25d04f90dce07a837285a7033406583dc85a30b4c16886e0938b4bcc41d49658bee195a4b0c41b23912476018845682574bd40954909a3ae0992483c3090cad23f633a878285b313d408342d585b21b7c16a48afa382175a439c0f9015912462488072907320e438e484b8bc2099a423c0f909ca02c2422c09727320a52421c71d0e6a04b2420c6d308431eac1f4441f8842107c345483f8e8e49643e1483d86120f7a41cd3010e8d20de3eb882f8fe61672202c7cf0fad0dce28e84050a310dae1b5867d06e5062603f8188904f03a496846f780ca1bda412c1dd2531208636891d4903b04048d34813979645220cfc1dd033d20360ee9406900f01fc6cd480580ae0992039c05f00e5175e34785d6831b02040c6427580c609d204dc07f01350a560418294831f02040c7446580ca119204bc07f012d12e604284b888c70194231446980ca11a2233c06508cd09e6031827884fb018c13e427780c609da0a0c0610281050e0308142828b01840a2413f80c204fa25bc085096d026603f8098813b01fc04e43458d220d121a1c69106850d1e348834686831a441a044bd810a12f2359c68d0d651ade34686b6852f020c14b45d98d1e17622e9c68f0ba5175634785d48ffb20bc4124111905e04423eac82f0fa91e3e417878e8feb20bc3fe47c7907e1f1a3e5c83f0f951dce41f87728027209c00947db904e1f6a3adc8270eb51cd641387348b8720dc2e147ad906e4dca37ac8370de91eae3d687aa8f371eb43cd478b8f5a1e2a3bcc7ad0ef11d3e3d6874e8fe71fd43f947e98fea1fa23e7c7f50f9d1d363fa874c8fff207440647f7903a20123e6c81d0f991f0640e87c08fdb20743ff4675909619d23efc84b100d1e863d087de8fbb204c3ee475790261d5a37cc8390df11ec641c87b08eb320e43ac46d3908e1b4a3ebc8450da51f1e41e86d28e5f210c36946fd90821b4a33ac8210ce9170e3fb85c282231cbc08840138dfa004a37cc6f900251bd637a801280e3) (q (ReplayFast.packedGroup 6 0x187a95ec0d70042067492e920aa577036406b83ef07bd4ae641592b78f0a0d0245cc8b90d6d4ad63fd92b384b21762958c5dd08ad210e42180989a5f00440038d2e886f10dc3d8870ea55f160c96e46c98d520de436449e186522782698c4131a6123f647e8340a5573704954d23706814a8e20984349f4f104c9574f8f87620dd2450d29925460df42b588a100d6424c0348faf2546036406b837b111a0d3c1ef91129eff344486848a18ad6228495492ab24e601a49528fb300d201b47d5848101b6036406480150046185424b8d1104d63e9c28d8f8f1efe00f420984cb01de4bec957c70f0f6210d2955c37d25454aa6951837d00d601b44508543211e4a8c06c80d706f622341a783df22154a9e68890caa54b01b403480671d9239742a18ec4a54715ac94c90f900da43c40348f97253b150c450529981b6035c2cb5145a12e44d42f89144a527036c06c806d00d61a9c32a860a9ac31b446b0528f8c861b92945c3bb23ee4a261f392858f5621526e6c3ad1b994a0e23088a0a50303640648322a4fb1714304527b802a008c135527381b6032428e46f78dee09da938c6850d12094a935c3a5073549a600e8025005600c48a9853a8f6712dc21a87b30f8949962818472847b033c11e526185d203ac963525d874e1b8292dc42b0d15496608f814ca4a703cc03d41c7838e36e2926c72f0ffe18a2918c7ff0fcd373e1d18dcea45301a4033822d02ed481641587fb0ba5356e3688d5aa3bf1a5c35851cb8de2472a16cc2d9094946fe29f852d08ad46ee354861b0d8d469e2b391fca34319c41a2519b8b76174a8c3c4310ba5428e85187ed0baa19a433886b323fe0d12851c78910620d1433686b29fab1b7c36d93589f8f07ac6f748099f8e19bc33588090c513f1e6e98c369f7f205c3304f438dbe074c0e88051016123ce2e288f29be71cbc3e684d89b2b478c3fa8d950685364e2d78536986f160c2bc44058b12101461b49c58c7616f4314498b875a18d405582da92d70eec1f4495380aa02d247cc30b0cb923de34891be91af3a3c83b847f20f12346832907b0c4a420a40cc7f510311b2637786c8919f04941a248938dde21fe2b586ca90f3021c0448221039d21868528f21056242ea32cc659112521763e885488cb3229c43088d70de2217443c85630d96234406a80d301a21a9c467865907c2192c1e190e490f3229c8d680d301a2022c43f887905220f841e190a090ff229c06a80d1011221fc0c385991fa921fe453918710fe0a444b5487f81a6034404583e12141217646b886110ba25cc46991ad10fe0cbc0c385872452262a479c6110bc923be15a8f0480e3076c03848d790c2229c06a80d301a216441f083c321c121b620b926e90c700a4143486190c223cc043808910da46ec43148bb9be6167a436c18711ee160c06a80d10112164447793c10fd2364c3eb4861914e23cc8d68863030e21b445d485d914e21748d3886110c623cc0c3886d811602247e3829111f121868cd88a710ba21848d3869b10da254c4e2895b11c602340438f43249a13a4217844f11ae257a7a1c68d0da61f1c3c5882b26ca1ac4092854d045a05e24e2c68d01a600a40448587030e0cbc7b286d30f360e241a782871f85254e42e919b114e469c436832f0d1a021c00b808912a6161c0c386d3138a3b747b2879b05660e247df834f264e3f0a4a9c86112b608b436f86db23bd21b6436869b114e1a34046808b011221e414886b31f8e428c41585750f8d235e12c8e0690e3456c3734861810e02248dd885d12a6235c346886d0b061b4c3c58f4310e2218412c87b89e8721b42c1868d0f8e20ac369878b1e853d2e258914c9e87218434d93650d6204942a685551b16219246bc59b10c60eac46b49538d1a162c4a9883b0fc223cc0c393c111dd254e453885d0d36162c3468087011602243eb87c70fe620ac358855112a6162c1488fc71e0a06a42d04ed19e963d0c0d48ed090bb229c069808700520224465828710ba22ec197869b233602240c38f651f860d3c90248b990561e149b2485da3762172453d1d506fa22e445391a11176469c42e869b2462232a91fc34324571e2c41a86b0a3430ea491f8401245649048d08863248a161c47952458d2a48728d0c029234148ae91f830b248946868d08d3d245549362c685871271491634d8d9ea48318cc370523f875248ee043808b05b60b543199170a473158429b52378fda1e2291ac82b0d6548c62c3921ca45b0ca41a1522b8752021c04481d4914f229c44951d1810e022409b81d4a35b0eac043808923a1235e34688d711ee46b49b2878b0da6160c4795205a40a0e228dfd1bf0f71367e3598d9f106122ce41587850f71229e8d3885b06fa22e44538587030e22cc90f88d691670cac45992298522271290fc69b243b1a349c352058f2a478641686b2a3bf034c06880c7063e0f8420551d581a6034404683e100e9474611481d2a377088409b81cea05718cc135501fa0563ddc1a7901ea36f12c42bc51ad810e02248d4c12503a9469e1d58087011208840e951a18756021c045808905aa0ffc0e9519b81a2009c0a64d838e5e1c2432d49c5811602241c68d831389464e3ff8796a3231cbc3f685d2a3171ffc3155187878623ca8b9c2db01a645ca8c2c5bb0ba945ce0638322a2e3005c014826aa2ab) (ReplayFast.packedGroup 6 0xf5e2008d0c8727178413443918c8617ca1c7c78b068d09b634c86b084bf1acc8ff8342847714748e5831e838f447c2419130831711fc2409128801308ec9688ed3118a062c0e3847b08fe120422f800900d2019c12f85b30dc20e3c0be80d91ec1097e06d80d9019243a46888eff0a31071e11d92d11da623140c5825f090211fc0358069071e071c80790e91f4a422c69580ed03ba20341728e1906924aec88241c784764b4476988c50316120412f838f00da01ac03481c725ae406484a8fb121a603b40ee880d05ca38641a492bb2229071e11d92d11da623140c5848104be0e3c0358069004609b47b98f8d1f0a4b7c1728f7d038e3d8c76b82b51101071e034848100d63e1411980ed01ae01741d281c71ed602040ed92fb0e1a49e441387ac84db08ec9688ed3118a062c240838f25d211ec06b806b004a0054011826d20de3fec96f80ed03ba40fc01d823325f61c3438787130ece1d643ab820d04220f8c1c882ad074a09740e385cf1f9a115c0d484e51e290e460d2806b20de3d8c1d78f15070206a47e68393213a0bac6f4426d84764b4476988c5031612041c792e900d6008c077826d1fe24b7c0ee902700761d1c3898757041a08441f183e5210a0f5c1d283911ec63f140d48f0287af036406b806b038e0f5c7e28349107d0e3e2d6816321f109b6462818b09023b4c11d84dd0996136c13684e5055a12141c780851e6509b676988c503161374240823b08f63d8c440844f04da16ac78f82b5208d09b600a802304d916ae7af8d9489bb11ec724448585ca120401184cb09b60e3c7768f3325be13b44128ef6871f03bc01b880684bf117c240847f001211ec06d80d9019201ac034805d00461b842d991271f4a422c69585ad09ba03bc172900f0a32448c0ee84cb0c6a139c27682a51e5a22ac855418b9da601b40c59131118a3b4c036818b25a208ec2d585ad202203b4974825f223a00f43a3806900da3ea42d6901103ba03b4035908d01b2035c389875704220f8c68890c9101a0f941a483df2211097e769806900da062c7d492d1047623142d585ad20220774076806b211a4ba406c8023085e4b7c24290530f7e4bec3fd87850e261d5c10883e31a22097c864418ba5a208ec76988c50b5616b4034806702fa231424192d104763b4c2d585ad08be002423d806d071e405488f818b0b661b8469692bb221934b6034806d1f5a0774076806b25c642422d9c0db01923d320c5c06900da3eb403590910692203486680d90192062a1c7c8c509064b4411d8ed30b5616b422f800925d211ec06d80d9019201b428c85b3201a0e3c6968d111dff0ff48b3831e871f01b40348fa303ba03b403590890192036c28c8009101a0d241a79103071e0f8c1f782110dc21d54273930115f23caa1c7c06d00d6422417280c901b61464265800901b2035c02e802307ae20f4890838f0dc2137431a84e722360a9479584ef214e22ae01b8f48871f01b41d2838f1ec6220485382b11e5516ce064847b01b6146426592d104763b4c46285ab0b5a117c004802325be138c27286e1115616ca6cac311112922ae23d823b1ebe008c96f88c50906113c455483981de01b403590251dfe00ec15a88079072201a455c61f06f60c2c44388951156223418888811b2a0e9416a8795111e0a3c8a74f5f86fa4b122d9c0090dc2035c036806b00d216cc6ad83ef07fa071c85f906d1f163fe47888fcb069e03b401b883e8b6701b49408ff91e2240ec076803725f61c3c38d880701320ab415981a50352426c1d783931f9516ae22f806d1ebe43c222fc0d900da1bc422f85b30b564a9a2d9c6f101b212042d58f7e88bf11ec06d80c900d601a402e802301de423c23f8481253216ac8938faf22824b7c2d9851920ba405c26584e50076077422f8f38a53316ac849508f80da01ac94c85ab211d4a66172929901de4a940f28e18a54b1bb491588b4a53301b403485ab1f5548ae424936c9d873b1c23e8ec288bf0b9411982b508bd3d8e0648015259d117e0c4809b08be1c7498582769ec30ff46884ec183ba0842752ce312459231611d92d11da61b8c4624e7d85620ad473e4e9385663a4a462c47b01b60364064806d00ce008c7648eb31d8a4a9423e8ecd1d824b7c7af86db0dba1bc468889130a323a94272831105be23127afc1630b693d3627185189e930ac40c44d039a061c9205dc0bb0e59137606d80c909ba1462769c56525a1393691593649c9719b41a14e4190561e14916423b80ce01b411d8f6100d24b442d388a98b5a05da11dd2e9115211ec720847f090208ec371c0db01ae166211dc0670dc63d8c7af85b10b5e3d3472484e304764af47a44e4981b6032428c423b81da132c2728ed303524b3211cc23b047219d2722c6b10cea20a2720c0671c9a01a47208e4925d24a6472281711c96150c2d68946a533019c03481fd02ee159403392991c994ba62cd92d0924317142f3487b90f6081c49052e78c3e18742e285ea904f117c13b434d8102209a12fc23305ca00ec076880d0e8e0d34386870f068649e43ac825f04ee4b962dc85d2a5c70bc470c52e1914222d296fc5e11a79182e3c283468c0f182c33c8606a5af43ec24090f2a5a311ec93952cf839a02b293dc5e124f54b3601b88390131210e0d78842a5931a543724ddb869e0bc46ed52c5889e)))) (q (q (ReplayFast.packedGroup 6 0x14dc29c841d0c8935ae2288d6a9ae715346b952ff8d1a1a3c5cd52fd8aaa154c6624931801224c2496c00912594bee97385eca5f31a3434888e69ff31a647fc52f785ee0aaa97ac02d005e0aac0709338a533037406f9298a5e30c040f883dc9aeb1f8c6ba52ef81fe01ea6acc1811ab14bb60928342a5d30ec41a952e386520d1296fc50f01c54b5e1d886e8a5a31bb437052cf8d420eec37352cd842a038a95ec1250302075295dc19503a54a9e2159338a54b1fa442986e4849b09345d750078d22401a8f3c3b926da479c5d74f73a6ca47fc9b64d899b121994333862f246215fa6c4c83b1b121f847b9529d84a2090c2f35299855600c499c528fa2d211ac4275283888e23ca940c36f24f707bc08d819c96a70eec5a9527382061472932d2b90d6d1e1e3c3922ca4c720245c852618f8e1bf441591e31c961aca8afc60f0b8a457a929c207037910063078400a3ab491c8d5c8170cb545a634e928ea2bf1a9c301515d88c244da89ac60b105544a632585b0a2470d1c8f187e4a2430074135511f9a5e05f2424c8490d61447631e85b0a237090c2f550cb8c1a181430991c8a17f184c30250ab888e17aa853c63d2435390672086b4a14b1e2c916509ba6a22e12847c7ff10a21b9a846c4532117098c2f55089a3c60d0a842c6431c21365e3e38d96a0df0ee497a504b85ee0c8a6a9cd530c594036347900ca08f092417f82aaa0230ec4205500f8ce60d0a806c5bb1b113fee9c286b69ff315446a84ff183ee05327e5c05110e51d6e078875a87231a741c84fc580fe498270dc0ed0419308627b8e1a8df3021c6104485808212120e3c0630df1062e0c581c6901318f44044dbd844636f269ac03f1a693f0629185809f53160c2be4f5f8d1a457a328c1f30ca138760f9819c907f00fc41f489386fa224a6ccc3bb23ed36460fc883c9b1f03e470e4cff83da33fa0cfc061033d361637691aa9b0302040428d9109f6363c0418d85279e36043ce8d990cfe19dc7af4fa58da20684017926301be4ce40f880748beb07cc329423b8bea08ea7d1c04924a53e160f9875c8ed30bfc3b44f7f8da247527bec41d0a791bde2f886f69ee719bc2bf4f638102020c6ac4f618a0a0c0c0714f5f8be218344a74f4d824a14f23e6c7cd1111227e0428951229a25a23e6c89f1aaa1f346d24f4984b20aea799c125068d3cbe1208286913f1a440428083113e18c44a08d5d9aba18b2796d1690571227e44f869113023574795c085010618b244fcf2b110618d444f4f2b810601fc12c82bb0ef23c4634886d29e070cd41b64f018db63bfe29b867b0d953bb631e865a9daf1a7c3724ed58a6e3b4e33d86c69c930be41464e1984820a2a061c0c308cd37ee3308dfb0d6d37a634483709a5f30c40bf457789fe15da37bcd2f0ded365687b91010c4a4292649c6430c7a324a6a4c6ab0b8a180a696c0fd0645308603380f3184109d611982f104e909a612182689a3707cc6dc4d0d8d16107c683c5cd006522a62fb92648f5f09243d746538242482a328c4fd0b2910364c689a104b2263a1c9c65101c2194a11dc6790cfe1a1412582f90511026e02a80ac80133b4c1c9809b001201a403588a909023e147d8847f1f4a49ec7be823308f6019c37f823b1f1a0b942068d070e1922a6034806725a239740348067024a22a23adc1af1a91097638e875b04b9341e93c928304ed30b68ae86e492fb1d7c13b4947804a036c99c45af8b5e1b82462c1af01d230b21c9ced30725117e03f80851e010e4e004812500d2019c0bb839325a216b422f809b08fe120489343938012049496892290b5a11ec22f810923120e4c04d80090072120406c806b2282424c79c913b1efe01fc20b840d0e1a1bd493d905c908722844be483980d2019c4a386b702ee20cc0fe87f30b45117e22f929d0135209e3d3846b905a4db222fc009024a01a4033817708f6036c064851d00ce16b476443f5876248aa1c9c0db019211aa11dc5b301b60364064823b1a210dce034817a81373b4c00480690136019c092817a8137210c413800908f6036c064806d1a1a117c1c990cd0136145c2d690ca813701b4033872b06e63c4407384cb01361c3c97d927b2075026e073806d00d23e2c035906d0072008438d8099013649ec0d281ab20763f2c15988c52136344c0cd834f217d0e4e23d845f10860024413806d00ce1cac1b98393021211ec06d80d7019201b403588391e624244206870d0e1e4a6c38d8d1b221a0fd46839134907311ec06d80c90a32132c07780390e8e1c34387929b0e3649ec41c8d2d0ed63652696c06d0046026404d81ab090a0ab41588d2d1f821e7c8164d9580da3cba1c9c0ef007201b4033872b08f601a400a80230e8e3eb4387871b06e63b5472484cb01360ab415a83931ef50dce06d80c9002a0dcc2728e1c9a930ad404b4d2d80da01a47bd904b0212346a22fc84308be0022695c31107d9117e092847b08be14fa686c3ff2501072e0e586e0918b01b401082e505e20bac85f819b2135210e23d80db0192210c28e48ab85d23522421c009024a01a4033856502ed20fe0d7883e8df3020c11b86f8907f03a404c482780ce01b43718ec4904b19ec29c4807807e03a442147bf8bca1d66342853c8b631adc2d5cdfb0cb513761a7880c890b0ad404d445f8b6249ca200c5c50bc9) (q (ReplayFast.packedGroup 6 0x19a437342b786220e9c3ba87a7056e0af4147808f0732075c1d881fd07d546a64a384a70de61b84318940f27e2131c9fb869501c2033c27f8031003a10a420e863d062202c4190931b0a7a4c7478c854d024a0acc98f43458d221bf439791e308760d1415d808f23514eae2b991b0a6ff15547fd536b8d364d4a95ac7c70f4a0fb28f5c3990f5e505a8aec69d2267190c8ed508984b233a634a92a888d7162c2c48a0a82bf46240af846b19d2422429b91330ad63382899c54d0d22160c41b5089894e19ec296933901c2033c8448ce11666336412c88930642317c18882672081422629086910b064222674c691094e334c662913319d2161c50f5133a852502a235c46b089e403e20e84c688d711ac703c4f327e111ae2358e070c621a448078ce10802428c66e500f9c0e50a429e81250d2220ec3f086fd23c6129c8078c369c0f18c427d85832776338492e840119ba0e4c3218e070802337434285e5197e1afc30a9133190911ae34884a719a633b42358caf0b0a3314674c52322f111ae669863108d6287c2c3840119d2428e3e3884d22d111ae318840119d213ec92e83930c8611ac703c53728561afc2f2446b880233a434285e5198a18548ae8c8a82bf1a44a0f942702be10bc20e84c7088a11ac2c18e070dfa1fd434a93df256615546474e078b0647aa235cb3319b232142aa92b50d6d057ea0f94271c0e392c0af8e0707461a442538689214611ac9d550a3a6423fea844c7d70fd230da703c5831666336412c8cbf0d324aa20afc15f085e381c2c1841d098e111463f937e9c0f2ccc7038cd882bf057c263941b0852392a0afc15f0a7a14dc092854d2146160c84450a39666336412c90a282bf4dac2c193bb2642057aa16c69926a52786188825913c147ae8f58b14a85710ac98654298a5a4c32a13d41f284e131ca0d8429083a392aa13c631089e13cc99c8429085614f429b85eb024a153412a9134a83f507c93252a9a6da45b44158671256d499659c8ce504b2428c0928e07085e4992703c2591c0e4acc33692a8a4cb14fc2a68cc524ca1a64338916ca83f334c348941f284e4fc42638caf01c200c4214841d0b0a0a9437e8dcf23c62fd4194869b06863544092854d0a75509e31884f3267200c400e842b04ca4e0aa12c0510159508e19486312706508612a934ca83f334ca0f84c7195e10a420e85851c95507e59c8c6706224cdc2a68dfaa26b44d435b541b8b12160c653470787621c1a9ddc58b0b0628624c1c1370a7d057e34a86890cf6160c62f8cbf27761ac45f6882902be456c4c152b5a56a20aa6bcc6911af131fe2a8855518fd4f6e12c93daa83316242c18ca2a82f0dec781541587764d42a09c2591475503ea0785850b0632c2a07ccd50b1232a28d0d1e32341502e09b853c89c32fbc1dd8c6082bf0e9c1cc87af06ea3c0c0ab813702be075c270853e99bf337c2c193a719d5337e9d38cdea8131aac2e6868aa80f336c2c18ce6a80b09645214a21a80a33542c38a20a80b160c2c58a1aa8072de42c28b88a7ff1ebc1cc53e58d0a19ec9f253fda39e0e6c18082a4a7f72e2c2c18b92937b4fec4de858717114fee2c1858b137542263469088a7f32fc42c18be8a7ef4fd4622858518b14fd62c1858918854fbe6558585199d4fb612c8a38a7d719cc7a653e78b0626724f6c9eb0b0627b298ec5370a7a153409286b1263a20aa9f2c2830c194f7e3468d50a7bb0ec41ce4e4b8d1a1bf48f185370a7a15340928e4b26a54f6e37e8f4da3c61fd41a28f4d0bad4f462178e04a79b45ac35853cb80b2115a844d3530dfa19b484453c78aa633027a6c42f1e994f1619a83d3073128369e28a0d0b1228829e2c58d0b1632c29e1c9c519d54eee1dd86b51052456c8fb53b98b1a267a686c6ab1a194eb69d68b790b1a26f29d6c5890b1626e29d5c7e5109e3ea49008d7b830235ea9d3c64b138a492470853a58da20cd4354868aa237446c15253a386ee3c0a9d0c6910f8d4d2e2c1934a8e0f1c1c359539b8c5249249644e059c0a466a9b7c30b26dd4e664e29249272528c612c8a30a38347048cd53978442075a9cac2870c19446e2e4911aa7231e2c9c853938c961a743724e45865239129c8c66d06814e3e14782dca717038401882a4a71306041ce5387864e473a67ec19d19fa0e729c2c3351b9e0f2435483790f5e0db29c0c4610aa61ac441887f70be54c763c29247263a0d0a9bfc69526a54a2694492cea6fb0cd49bdc6ab06e14dce1d892dca6e3096499dd33b0d694ae612c832925721ac292ec6d124b94dbe0fe83ec9bab3754373536b8d22365a05ac05301694da611685b4a6cf09649b0c3290681496e214925a871f0e3c369535f87460cd41e4839aa6bb014c057535b86524d529acc20710814d5e1dd8840a46f48dc1a2478787761e1a9aac25506814d4e3488d50a69f1b4419a8de6a69b4ae49b644218842215267ec19d19f94d2e194852322e94d1e2dd9345a382175299dc329257149362dd924ca38b10a409091c526714cde26d84f30a6e4cce2969338a65f13cc28e53298d4e1832993c0cf26714c969b2834306522eaa991c207202d4c866698551197d4c7e89a86b0a63b19c4317531b811a454c29b8539083a4c5e0998032a3ff47fc35b53138d3e4b72987cdbf0b394c362799338a613037c1ef4645811a) (ReplayFast.packedGroup 6 0x5daa11c5c904a5344e1788d12a83f16242ce51e98d2247a2a0bc83b0fc24f042bf8c41096231529eec137074e07549fe91f3003602c29e1c5890b062f4a986d30d09d14e9e27493a381f214729cdcb3918ce0c441f353998d321a6c5f0529590761f848b2521b8b1220da0afc58f02bd1e8e25887a2a3cb12c44044d759aea453288dc0612529057e0af8fe78896113c28a49c5938a1cba725c69f0c7a1b92708c7d70a9e20ba4b3c83b22b618f496446bf8b7a192c6eb8e1082bf392c4b38fe70d22057c35f863d15621a7c372884d0f8e24262c48aa48d7f3384a0d883b0fae456c3f991690b3a33742a6860f0d4e100436d86c682bf057c1d3863109fe13a404380a7273218f448488a10d7d2426379896f2236486c5f746bfa3ca1afc9c181c512114e66670840122ba3372725ce4b1fcd4e2633583b10c56458c1479388a6ff183c36653738dde1eda725c5830d2220ec3f086d30f164bb48b181810fae1fcc1d391f50b3a07f42a681d10a6e04943448343073619b49b949679fce259c72586950d224dfc31e92c9109a213c3e3882d0b121ac42a88c96a72f07f4060538b8a9a260a9bfc69128364dfc6429355826e15a429f534d826e4e5a4b3c15f1fce1abc31884ff09d21bcc7258645014e021c318896722364794a118bec9c97160c1d38e4aa637153429f4e4b8d2a1acc41588290f0a1f8c8ad86e907624bb48b1818107361a2472552ed8a4219cc976531783020e6a7f3cfe7157914c633d85310d8d4a0e3078cd0a3d70f249d151e58d0a17242e393170a793f9e7f3844f15961a441d3863d23ca113c89ec585154d3f9e565864502be3f9c34883a70c7a44f48f2c72f10761ffc8ad87e123ca3b5c64c51e58c7a12c48b783eb0c520a3c1d8866f073a06048b2513d8c7a1a442c2940f19321a7c29186e5109a213c3c2913d27ee4e145ea83290ffa16dc2de8cad0c1e4d542f4513d99321a7c37288550f562c7418883e725160ec46618bd49fcf1a4431884e901f244f427f863d1fce071435f91db0d3e331a7f3cfe71b0544f627c83930b02147288dc08726be373c0e2911b0a7a0a848a94fe7a27a15d47f346bf8a7e14f435f8db29abb12c42c28d5d0e5e20ec14787ff22b647ac1cc51a98a4214da7bed15b259136ee5dc86b2986f4d7c6e783c90382446c17b80c0977320c44e2c7091dd919466fe936c8b2b182430285032391057e1d3808d02be13f43288595128f03740fc91e48b0318c494144ff8c624972215c3b11985057e4a3815f1772131c018801d0ad64c6a0afc42b0b02057c27f8b350c8b18f42d5c5ab26d913fe25388088857160427d83a702be1a44253842b0c8a2ee49f884ff22be1e8c61b85890e5e20ec3ff915b138a2fac632c63d0d421b9261bd39919492ee61d386d10c62113ca1586e10bca1afc99b47a38b062ee2322c15f0b0210ac1d38691094e1e8c3228bb990761f8439787ff1f5230dc0c0866f0cd618bc96e828f27b91e8e2c186458c7a486c5f78bdf0aa216c2215c691094e19142158cc307620f4c5dc87a30e5e20ec3ff94168f47160c27d915f094e4e9c62e863d06220c7486b442b8c8a0cd41d386910da21bcc370863127e2131c0708031085210ac152868b07321a4c1d891a925b916061d3815f094e1e8c322858115ea2cb46328b250a46374c2bc4c65965a1b442c28b1d0c6231946dd8b3a8b03057c3d186450b021a4441d87e122b61b4c3c5872f0ffe0e9c253934d06524e2c7be52eda5da14f29c5c3290c62113ca1593550bd54d36a0f8be68b03057c3d183a70da216046dd86311c0d4c765f3858517a92fce12a92ea8b0316040af863d094e2fcc9f884c7281e033c27f801d0852107434a80b1263a0acc79e458182be1e8c322858119aa2f9c66fc329269916060af87a30c7a19141d3808d094e161466f83b117e64fc464c80e10a4647946e981810b012fce0af87a30c7a19145f9921b8d42476a5f9c631094e2fdc34a939925922fcc4279283105a2f1c3584cdf8b0a337ca078bd50d2a0ca49c54cdf8c62337c941921b06521a849c5c6e7269f4adc426521b97ee2f1c90d4cdfa74e337c5f994230b6e4e6a322cdcf0c8a4fc49c584c698cb50aca114645889e18c44a3935f1b9e446c06680e105424ce400e8429085619142f2849d0a391e8e1d386910da2129c3d18b2d16164d3c2638b1d085210ac2c2872f107631943ff915b0fc24e949e1534f8c62113c37086f308024e6459b47a3874e1a4425387a30e5e20ec3ff915b0fc24d3c62c941f8c7a18b41f58629051e0ec4337839d030215fa9a7c4a70d221e8c39787ff10761f848ad83a718ca4d3c9e1c62d07d60a3c1d8942e98cb1a44369878b0da21bcc63286e1065218c47bec343098e04942148f7ca69f129c66191eb87620faa632c6910e5e1ffc36884a70de61b8431884c70852107472593c3269e2fda3d1c3a70da2129c8d48c6506221e8c8f583bb285147aea0f83e68f470c4427d87a319871aa419a83a723d51e8e25383b107a60f9c5dc87a50f46457c923915b138a330c31e869f0dcd0ae61d387750f4e0f9c1f683b103fa0e640eb828f011e0ae2632d3f70c62113c200939918c950be1ce818107762f9c7e08be0a8532f9c2c28bd50c62113c200939917e5509e2b58982a83f1e943d19247282f456c1f5c63d0c52))) (q (ReplayFast.packedGroup 6 0xa84559869f193609645bd4c9b8542294a628c5bb17122cb465d8be704b24e244278c6497c32c9464d8af497770a845dd8cc307622f8451d83110c7a488c3754be1961631445b182590d3e2dea5ddc5bb0d1e2eec5f08ae3165a2c9457a863d0a464b3c952884e97c30c4431e9223259e3b5c5f04bbb98b231445b18bbb19371a7c2918c9aa7eb2a9c2c28abc814f029c0eb538986521a3c95293878a423d32150c42b05414a9619486a50ff947ce9e091c1844204dc85fc18103a1326e1948f6d18c92dee31e86e525b24612215c8930cf651fa150c15f054242fca0c91c123e62dec215869123ca2e62215c3a70f8e1e8c4268cc91b3210ac9a84b7b99362dec34f869125ba0ec41dd8cc317ad47ce65e869f17161a4496e83b10776330c5f451c198da311c8f28c5a8327160c41d87e10f8e213434f93512782064c1d88181064e0e6a85fc2a1217e47048f951ef8b060e648e783b103024b743359162a383160c34783a7254a4704594869f25ba0ec41dd91eea54b160c3478da2a3e70a8485f94850b12506c64b8b1b064318f434f8311064142fe1d393f50d1e4fec34791c118aa1a7c29187c7282e4b743f7884d03020ec42ce91690dca0e6c1ce854f18de18e433e86870f5e42fc61e51c18b061a3c3e3883b109a1f843ef85bb0c7a1bac9c486e4965f1f1c15dc7a51a550a8615d815f054206048e08b2f254a47cc59352a5965e160c0af92a519922e0c31e8691270e1f1c661884d28e94a962c1869f27821fa442987d70dca1a4431e8b98965f057c1d38b2f19b22e2c188863d270e0cd432fcdd70cbd47065b28691238110ae1d88cc317f50aee150818108560aea86bc42f0bad10ae34790d7254a160c8f98b290c7a484421552a596462ccc34f85bb0c7a1b9442687fb284e10bc2e950d78d1e435c2c19452a1af0c440af946f21ae1a7c3508b7f29064a92a37cb8f04b204dca13947f085e1a24a3754858d1e1f1c4268d99254b4a9465f8bdf0c7a330ca3ac3b10dd54a9634f93510dca0ec431e8cc317d90aee15d8b0716124a9458642bb8d1e51d42c18c5f05762d84a41d427109a096421787fb1c0551d69fd945390761f848b1852128fd4a9634f93c10c7a4a929fdd211057510ae6cc86eb08562bc28f9c69f27821fa44298d9926a21b941d8863d23df330c57d50d78c7a0c8691186e48577313c7258c5e85430a842c783a702be0aec3488321167a2cbc86b8b269e5b18f4641c69f24fd0c860af83a70542163c15d869123820c848f691ef270e4b741dd8bfa86430e9c34891c1066a0dec66191cf07a60a3c09b946d0ad647cc19081d5011e3cb42c18cbd19060c442a790b6a70f1a448f6945323df51d49fc51ed8d3e1a845f151c198da314c62d90d78d3e18f42c1927e85772d945728b8317324fec34f83110c7a1b9442687c71bee38cc8f9831a8543163c1d382a121ae0cd466191cf07620a3c09b942703aa10bc04782bb14821a3c8cd91c10ff2160c8ad935116450d1612c8344a1af52041d38db1042a47ba84dcd9916a747b49b042a18d1e0a8466183b1284e426c217919b0ff2456c31e86ea85430e9c15083b107360e74193833b054a0bdc181948316a6435c9c35483a90a1a3c5b08b67168a2d7c2dd8c650a463db2150c68f074e426ca41938729020a82a42c69f0d422d2a9c3c5bb0d1e2b8456d8adf0d424e1c6cc42a1a1364ff48e78db10542032c06f83210caa435aa41c5bb0d1e2d845a28b5f0d4247dc9c3c63d0a4621349238823270e51e2a40c68928ff04dca3ec56b0a7151ee2179426a1af18f418890d6a11f423ca3cc5bb0c5551de31e862aa8eb0c44945509b971e426c2c192109c471b4471193fc8577096495982bb0ef22002796c3111e5951ce6b5843f2855189e3138660a8d70c448a8946b07cd51c640c8660a3171cbc2dd918a9ba337441a1546f99b22ccc2ec87f5056d51b62229354a5bf141c96f5231a46218a2955c32925554d1e3479346a88b1a64a22546b8e121ea26a7c6991a9d51a61888a8aa8cf13f49f854658c7a194240dc3111035518e3f0857aa8c301540ea545f8c7a4b3aa2ec37b0d99516e3d7945986b60e626d8d1cf1b620e6aa2bc3110cb92a3651d83111519375e40b8815248e456c37286eb0cd2375aa2ac6a128a718f493fc7c724fd514627e84c29efb3df441d544f865247a2a26c5c50bd14e1e147938689ab12c426a544b83a2075407a80b09bcb17146f254498da61e2c1a0866d1aa1114e318801d014e114c986494781a2251aa23c0c701aa1472a22c5bd0c764e0200fc089003e50d2a21d42b0731510601182530542038aa1fc08901a2034c1ef9434a87b022401493fc82bf3f9c0af543b826e47cc71581d4a87350e42aa854f170d50e65b98b6b8aa22daa9eccb910aa22dfa931c5bd0c7618aa61bc69b27bd057ea13815e96f314dc36d8db282bf04dc0af43f797122de48b28b9482bf0fdc29f854d02be50e4a1b84a3173a2e445be84b124c5128e3468ffa87ef13fc37984ff0c620e9c09b82210a7e14f40eb81d10d0a1a2405093830bca128c61b8ddd02ea4f641fb8398986f0ddc61b5439972a44745cb54378b12160c5bb543587360e74045942aa8670224045839ca8630e9ca158033032e4ff2a17cb3527822caa15cc311057150ae19d833d006550a610f81d701e6) (q (ReplayFast.packedGroup 6 0x339c34a8ccf074e33043588695105620a48ad834b1af61ba21a5d15b19ca491c35f8ce30fa21f8c34a868d0a463f042a486e9259218841d8882307320d2c3d78b1917e10cf62cf854d0326057c19086b50d120c9c19e8b928d6b064c0af83210542339c34683a7199e2cc4660464ba8da32222cfc19302be0c841508ce7172650b4660432183260a840af832119e2192c2cf858319b1192e2a88cc88b3f057c0c983211992057c1508193064233c434c935317310c860c9815f0b3e160c1908cbd0aa244722cfc3210d1a259a26ac1250a710fde3468ff88643057c0c982a117361a44190833517fa501ca2a432183260a840af8b9b0d220e9c66d94071662332a0c9c2a103260c9c19a832107ee2e546768b3917ea09641a0878b106a1a6c35943f783261a241fb859f09aa16ec1908193066a1a3c3258af5165a32ec2918b248c970964438459f89aa0c8457144d585420c840c98b9716760cd45fb842b8d4244a2190c1930d120c841fbc54d1ac90c861908193066a0fdc21584d50b062fb49b88b3289ab064c19083f708560cd4193868f0da61e2c1a082591c4510ae1fb832103261a241508b4319c2160c72243f786421a3c1508b9d0d6a2e3a19ecbe10a710c861908193066a0c9c344833d07ee13543d1842a89ab2c8c2a892b887ef16ec1fb85831e061e2464d855117bd0cf619e832105420e9c6a7911c867b0c842dd8193066a0c9c344868f067a2bcc2c183f71ae615342a8855522d50fde34793da867b0c840c9833505420e9c1fb833d0b064a921fbcae115be15442cf433d8642064c19a82a11aa2135421543218b76064c19a83270d1e0a841d38321067a2bf45958b350d4a148c3fe87e5238250ba19ec3a705421a3c0c98327066a16ec19086890c960cf419d83f68c972d545c386a51722148c3fe87e523e50c8615083210b76064c19a868f0c962bf459586a526962cd2325c2a1064216ec0c9833d06760c9c344868f07ef09647a686fd0b0625cc4b7940f1ad600cc21f940a86430a846d18b9083270fdc0c983211f1d0d162c28cae864333ac2dd819306420fdc7048dcf051e1ebc8f586930d560d1459b864b1c021b921a2c32119d60fdc0c98e091b9e1ebc8f5867b051e09642dd863d0c560d144054e09947609649cc8e08a25309649114ceb87ee064c1508b3b04b23354663852319d62fdc352912899d7064c150832107ee2cec12c8dcf0f5e47ac3558ceb1b824b649c951298b761a3c47e432187ee064c1908f8f854233b40af92649a0f161494a4be1824a47a2190c19314760c8434a83f704b238225c4c6850a5a16525bac5cb1a0d0c860c982a1167631a41908cc69663148c3eb93130fd20ec498b857a96331aac3e8915b0a461524374813d1f1d2b6e21791a887ef2c6456d81930d1e2e045c485230aa62dbca36940327ba06048bb83f69633064c5ca8adb03262b8e5718b810d322f82588c43f0a792b6e0c982a1172d064e1d381931662160c5ba8adb0aa244a459486950d1e477a3d1c5550aa21a3c1d38b1128da1e8c58c51df84b24b7437e87d70762478c3f4839b06820604339857aa253064c56d85550aa215345ba8b310b061a3c894916b874e2c449aa813728da50ec29c8b190302148494a51298a9a1a3c12c86fd23c61fd41a38e031ff704949444e23a6d62bea6b9d42d26d62bc26a7d4392716088409b946d089a35366ce81d699bb42fc9e04c518a7206fc7114b7583262b6c2a88b8503262b6c59882a109ab15442c1868f28724e2ca36842f0fae2dd43e784d490931a544244adb966210ac0c946b58b063fea2cfc58315be2b6c35a8d4f106606043f991f10b3d10ae34a858308552cc66a68193054235cc598855115612cc695c8dcf0f5e47ac3558b311666337412c85b923be45ac2ea4b318d2a314412c912916614ae634a92b90d2a4c8295ccb3325722fb2990cc9b147135ce9ec911d171d353651c8d4d04b233a40c94d4da642064c1d3943d0d1e0a8436888df27b22e3c5bf8ffb286e35346b586b71052456c9c98b8d1bce5024a184d4d8d2a148433d8d4d109e4d441d883990f5e0dd4358813d10bb2174414478984b21a3c47e85210f1135469ec8d508f13096434d832906821e243c587ed106a175c6b986b0a6434e140c98af39e061a3c9908b3315e62c8c2dd83290aa232ec91f8521024a4f4429e53219e0609647048f0317da4c8495c538583260a8457092a5a7b22d845a686b5106247be38491509c8b1a3c12c86fd068b1fd48f183470682049433890d70a79064e722858305421a3c1d381930dfa20ec3f091ef051e0d140c0942f22c60964290866f27d50d1634787c7109a0e9c1cd83b126261ba4595866d06894a26217853e8327160c3478b9d170e16ec3eb87e9032645326d1c58305421a3c5748da316d1488e2dd832918ca1a3c426884f270e208a6a7c5511a9d3c0e34c869b17bd39161508ac49c0349243154d518d1e354412c94489aa338045a6487190e21ada5f0cbe118a132ee34d8e4499370964628c6b110e345ac8c2442b8d1e3542150c42b0542057c563481590e220525bdc3bb0c7a4a22215c42b05422dec59c8b9518ce0964662869f21362fd466183b10dd221543d5939a97c309645294bbb866a4ffc78148fd865223f25bdcbbb270a16ec34782a118a22dec5f08ae296f7) (ReplayFast.packedGroup 6 0x4b844218551124940a6035806921260d3c7d7501b830e4f02492c009124a19ec06d80c90a9a47f428d4ff986560e222d8c5f10b612176424834f10ba09b27c7d30300e53d3600281409e2b01ac03486870cf20dc2784c78506564bb433a4979a8f2095414782d6908725e44214f038c661d642f549798c8a25e277ac44b11e51d6e01f875a9c8b02ac693401f802e007a715c6352119389e31893828df307e437c448581d612126dec6ed1b7934d60748d349aab16246aa4d458c663512711c69125fd2d4e3688b529bb71aa48ac470b9c4e1c2c27d80749b4f018c6ed470180c21c023b1c6f11b4d001e3b187130e8e001c13b4dbf8b3a36fc3744e098d1e1f1a701c5850df938062b085b49bf315942da4dd78aca4da26e8cdd115f9368e16f82dd062e0aaa6bdc087011a13a26bac18b1d9535ce0a4837099f70e9c044808b01a2034c67d801e9ad703cc0584d5d87724b721fcc3f900e935461d5822903ad353e35586089a8b172413085e69a074a741554ceb83ce482a671c033032e50d2666c137044615942da81cf0bea14e2665c1eb1b61330e03d817699831c9c5cb84ea96e30cac5b8438b851e06041c54c9b855e0f9a644c5831ae93096221852d0a79305e6448c250b0a305a644c5830b123052638c0890116473a628c6dd03ad2fd677a903d056240ba477d09911de40a25c8c08d17212f860fc839a97bf2f7c84e8f15056640fa5efcbdf055e0ad47844bdf9dee0ac48184bc387760ee45754b7187720e22390c72700ea2dc43904ba18dc24ec40e94b9d85220e1a5ccc3b11ebd2e5e927930705621c925cac02d1a892e4620e8032971f131c2e3841d0bd52e1618082aa96e3490c6814b678c4a0a525a9c031005a482c92f80df166f4ce403a44298852130a598c5650a7d2c961828288901b406476590d31f62203484a4afd87720fa2579c197024605640e8424d85220932573c6ab13061a2a539c3b9174124b6496931514bd047e08f868a93070cdc4c1433d80d6036419e484780aa211a4f0c1f702f9260e19c803292ef13dc28b49759d9a3ecc80d90d5101a425a496c3bb078629ca459c00911351f461dc86e927520e2a3c7d153006604cc29c478983ae075410a920a8efb1a241b646b587721df219fc33f083d197e3c7884e822f045c08c868a8b3f1a542cf44e7843e4b32270c37b06d909363dc83b904991356195832917510f56459936c879b2d4c967434b8b0a4c4a19ec06901ae0f741b542b7813e074a113c3cb07990866113854d067a0862128c63d23b50866113815f0a1a094410c869509aa138432f4219844e153410c8251066a0d2c6388b9d026e14fc2178b4304b22cc415b434b82be14341d38335287a330c1ea83d3125a064a128c219066a0e9c31e834a8433089c0af82190a1a139c128865f962a154c59444e7844e08640af850d04a21a5427084d596e2154c5c242518d2a153409b93d10a7d0866113854d0d1e08643e885bb04a22c3c5748afd07760ca43508db7109a1e1441183430a421352128c7d10a9a0e9c12889e10856197c5e1421982be0e9c36892d1044e153410c868909c614da10cc15f074e1b4496886ed0431089e0af83a70da2089c37886e10c6e057c1138565067b1b440af83a70de21b8411485b509ce1ad419e81d2844f089c3448b251ac90ae62dd9186844f089c59282b9026e14fc21786b710561fec8cd92b314810ae659282270f122d9c57386b7105a04dc15c47898b7604dc29f86b7085e4812317c42f1305138612c92a8876b0a3c3174227876a0cd4113868f074e25d43c483b5066a25d41138b250d1e0e9c2708af3026e14fc2178e030fda1fd439789770b0a2c8415b8c4c966b19ec29b4b318fea4aca4bac3a7164a057c09b82230a7e13940eb433d8db60cf44ba44e1972235745be43b5964a089c59887d10d1e2cd434483270a720ed409284e123d216145574b3582be2c941138b3104460e9c09b93dd0a7e075c6ee94291c552cc60af8b310d6a0cf2598c37f21f124c6296843f0a6d09461d386890a6e47f46b5843f126250fca154227a902057c1d386d125a218dc3768b251662099c66183d5166a057c1d386d125a218dc66183d50dda1aa4365835b044e09442cc850518a21bb4342850d23764824994425182be0e9c4ba850904a12cd619e85b49663057c37683a70da24b445928637043308644ba819506790ed65c38b91076a2df2592c56502bd1f466008c7107761f42317c4a70c5d2c6606680cb07bd1e266708ccd0f1232e2579c68f155e09645958789166927865b4865f15d11f465a18b9d18022784638421982be0e9c3688db104321f42571c61f0c0525d64ba81bf0b692b7e2dd862892ef318415b8b3492eb138c29f497385f60f7a4b3c6ab0c09251e31e8dfd0d6d1f460e984e70dc113866308b3517de13844f047a38ff646aa32fc3110c7a197a128d43d07364ff48e7835b04a251021a5c34b0cb51e262c28b308d6b0e9c0ca89468c97518c41d459f8d3e1a845f2434b8c7a375a190c6a706410cf6284859886431bb42b6920285431a7c2918df90dc9064e288850901c5057e0af82a103260c84673833d06964fbc2a4ccc10aa6192a1a5c1930642057c19e897712ea0d2c34482a119ce0cd45f8869b064e2e4c91f81250a7a4fbc34494728697057c0c982a10642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229a56ec05908f603a41f1845708360df40a984c503ba08443aa93010ec6187c4a14a7f803e11ec90a81a909ee169c21f844f06fa187c4a191c91fc1250e7f284811ce50a4e074807f098a01840ee82110eaa1d5c98092ad02821d8c2a1845d1fb63f3417382928ec72be473544c59c9e3dac2408f6887fb0ff409e43f39f4a131209ec6e109c6341200fc9430dbe1bc40fe8f390a6a16d40d981a901d248542cd813d003e103c0a983f31c9e3dac7b687130fba157c3b184971edd1d8e27184f71e810fce0fe86f112861b7c00f840f1e72102c29a85b503f20ec402c84e3036606940478089022a36e40cd83cb06fa0fcc8b087630c6629fc16a4763a5b637021f9c4e3011e008c2d9844b1ee9007e2cd83e301d2485479c80590a6a04f44a184e30dbe1bc40fe85b509ee06cc0d481a500fe041428c843d092e121c00f8f6d0e261d5c10881df15ba02243b1815307e63e7a56ec3e30eae08440ef8d3907e62b7269ccd391ec91d8e204817d05f6343a00fc01f1cd63964044806902a61d8a00fc6f103fa16d427b81050b36007c17d83f31cce022414ccd0f02f9007e0fe83e30812394c00f8d1b02a6393a00fc01f0532035c0f994349ca7054c72b4299820a13dc95081df04221d543ab87db1cb60b84178829900d2394a72dc065052613c472d855f0d1a3df272dce6f0b62396a09ec1fd1e7214d40d2921507c6166c09e81151eb53dd669e82d50c6d3d6e3788e1d0b6915662a185589e831b7c28c92db020a404209ec1dd027a06a40748f4104221d5498087db1eda15642a18e6b1c63121c9ce49438de207f479c85350b6a13dc0d481a501d248541f1859b1ab6346c26286e11286144c2438f5b1e8238c4760875526021f6c7b685590a8639aa7adc1a51a3606a407481531a721c4c7ba4d3983ee0f8c3ab821103be30c47e781f7079e34e46874e3187c606a40748e4f1eda1c4c3ab821103be38c47b2494381d207f479c83e30b36250c7b687130eae08440ec86f10a6a398e91285b4924f06944934e3187de2b760a98f669287250c37880e9242a06a40fe8f390a6a16d40d28d5b1a3613148e586e100b206bc1f1859b1cde3d6c0ef82110eaa1f6c2ac869915ba38c473282b1056a398c9eb8e609c6313147c74b01882e13b42324add960238c456e4f8f87ae399a718ce3126c93d6e73483ef1ccd250e3789215035207f479c85350b6a06946ad8d1b098a1b842cd81a51a3606a404781fd07c63d6c4a181531e813d6e07481fd07c6157c3ed87dd0eaa1c4c760821103be3d6c0a98f759cce3db601b80729eb705f41f78f669e8303a47378f6b006e07747c782109e7348540fe8ea49e3f032c06f85189d4b1bc42b2817f0b6a05dc29c83771c9b07dc92c4dc1962e025463e4cbb803232ea6cbc32f071134e606a8598838f0bac0e34cbb805e115a19fc031005e0cfa5fbd23725652e6683c834f21b92e4631985e493af4b541608252930f17149a042ff84920bfc143497d85fa35c48ce423b8476387c2f54979883a51420e3c1c712f925be183828c92873c7c8018927835e06a47ad8d1b1fa52496185866092271a4465d49039eda1ba2479c63d259231945fb48198cb620642e9421b84360f4406047f78fee214246fd08525b2370246dc2570f7123662c387c691ab1a342c68d96914316ec3f687ff12f21752328c63d1732102c185865091374754314405b80b62e4243dc4df1b5d217e347918a86ab1a841aa91f690bb0a740af484383ce0224081928c9073474c28e446389da105c2314621890e303a2d8c11b1c39124601c84908a8b20fc69c819e893f127c07f85a712ed147e225863311e5005600a8239801215a444d4015802a036c06b859700da01ac03486210d1a1a5428f86b71052456c41c9351225e424c7d78f4120520bc42a285b10212079409f823913ad20e6310851f002a20e228fc6210d2a210c00a806900ce15444a181770b0607f4359851f0b411886421801500d2019c45092f902ee07f44b782758b0647d200ac0151086228413a88dd12aa250c2c1862111da1a540928ea48c4301ac034862110ba0ec41ba833512060ee41bb891290bb480442987f3026e0ddc4338913040e1682310c06b00d20fd41b5427591424be406d80d70b2e217c13a896f01b6035c2cb885d0a46210c34f88a1024a04dc43d88fb065248b43c1915b0fc219d4372914d0c42261a42ec06d00d221747cb487b9142036c06b85971086058c1bb887b124a405a42ed0f90a8643c213ac85f0d3e210c09280d700da01ac03480210aa244bc8498faf0a8a217446a81a5033a3f8c3e1873f2496212413a931e91ab1a7c421855100d6424c0348faf00da44bc2a2885d10be049406b8021026e06747f181e1021a1f0c39c92771c9a063242fc69f1142210c03588e711be1544291909310ba235446c813710bd236646f884301ae00840d2819d1fc6061c46c935f235e4c8c46d492592aa036c06b806d00d2165c7ba8543202520be9428afc84e716243e3405da1ca17c486e4025874e0e6a00ac92525c2036c06b85970cf60324036806b00d2019c02e802500420054417847b0ad247f48498faf1d9244bc6b284c3015e067489d8f391fc6021420b84ed006e039c0f080730e1a1ed494d87ad08ca09cc3e1482f90861a4c00486b1124e20cc2c1882e924b) (ReplayFast.packedGroup 6 0x1df60fc85b48ea71aac1ba46ff86560a441c646f7a1023e641a790e28dcf0c2c45046ad824a4d942a691fe8ccb0a7c1cf4663803624722f6c631089e17922e1c6330bcd156e22785368a0b07cc5f044c593063432257c05f00c2019472c4023806200a4011801b074e510a256c6990fe112ae0248d6a88ef014c6ce4469966e107403a443780b214da1fec3c3065e0e1a1f5c523236d04f6282932a813b0fac04e813c87df18c42f643eb835e04f21f0c67b0ef90d8e60683c3177d0b9627886f6850f00f420a84cf086e039c039425d86060aaa118c2310ffe18a41f58665242108c6428872f0cc61b9a109c4f508ed083e942896a8347040c2da413d9dd2069c76e409d83563eda049cad3280a296a00fc041056a0974242401390c6038a003c03b00e5001610787570efd000626281fd1e72007c0749215011e0f8c2cd82130eaa1d4c956871b231234e456e813d07c2001400080750e4e49d45cb40018d5a0f848e586f103fa03a490a801f1e7213141f1859b04261d5495687530e36462469c89d915ba04f429a85b509ee1d449808d5b1a360ff40028007019a0b840098093012e00dc00081db1cc1024e0478bdf012639fc240903a81270ac473e84812059004e2ad8266800f1ab41f086f10dc2472c0fe80e9242a007c79c84c507c6166c1098755255a1d4c38d91891a72276456e813d0a6a16d427b87512602356c68d83fd000a14cc3ab83ef01820d8c00993c904ce20142f091bd03461a4c1be89b112863a5c1728006802703a404e80130996024a009c0e9013a07f40608009255a14d402c83e302620ddc1be828708ae229c2e7823100250a1e0748031067e0a1c349892713621bfa04ec09d012e26b44d7803709623a0a009c08f17be2fd40098093813200dc73e8e7e80274b0403f8093002628644ee8a1b052212bc255855308d240b2009c4b1095a21d451489d51382170c009868d0d3614ac47e43ef87de05f21b1c5ef0e3603a40fe83e301820d8c4558267100a17848de869306fa068c4d88af91d2d250e4a18e8a8347068c83849b1856202744d689b10b0a48721b1c28d05120d8c12548ab81d2249c37f82b113191bfe7dd8f77203e1f0a356c3e123961bc437081fd01d2485400f8f39098a0f8c2cd82130eaa4ab43a9871b1a722b7409e85350b6a4c046ad8d1b000a4c2c299805902fa0fbc1bb837d055208c412788ab0bde1ab22adc44f0a31000603f8001006e1eb474084ed1d0500163788535020a16d427b851909960264002855b07ae05f22adc73327a61bfc395854302810ff66ad80410132132c6828041012e0ab425d807f1a7a156c1fe8e651d423a7c3b4810d082e1bd474643e19a7207f41f08f389a7b3e3472a84811f152e86015845687c31bc429a83e10b6916ce01b809687c3138c113c4f70c02146209ec6f103fa3ce429a85b50266023c1498d3909ee0eac0f9920d027a2e847ea84e300b2089c319851908ae033401883e105aa0e5415543e1806240aa113c6f103fa3ce429a85b50266023c1498d3909ee0eac0f9920d027a2e847ea840f0b6646b429983e10c02089a1f0c4e309ee0f84066851887c3138c1f0863706be0d5c2ed868a95bb34e49ce49fb821a05024eccd39273a03a41f1859b003e084c3aa93011eda34e43ed84c51e7214d490a89d90b9e27ec357861f15b927ee00f8d39098a07f479c8535242a27ea4ecc0e907c6166c00f82130eaa4c047b68d390fb613140fe8f390a6a48544ec89fb82fa04dc1be89fe93b314d4092817d06ee04dc4e489b713f61a6c378859b0d662b7441585dd0f0a356c9b289d89a730f8c2cd801f01d2084c3aa87db2602131479c8535242a11ec24b84871eda2b7672f8ecb0ab23b1a53fd1bd1a79068e0748af91d3639940d18e54928700dc04b82b120cd22ae074876927ae22ac49382771cf6409c81284811ed909de1728276924f3de481b8fbd03464082455c0e90976156c74d8e651caa068c746455b80821d1a262c1fd1e721bc429a85b503ee48921fec04109763a4c04b42938756074a00fcf39052648540d281a907e6007c23d81fd0de20f8c29a85b509ee07e41fe855b0746356c1e5840f098a1d8e08a819c898b054c271805901d2166c262806103ba08443aa875126022be427184f71cca403c32a8e6d115639d22adc6f1003e48540d281a9052607f429a85b51a36156c1f786211cce06a449384811fa1156e37881fd0a6a16d40d28d1b003e11ec074921503520fcc14984f707fa01641f1859b0dc2103c2718153098a0774108875526021f6c9ce8af91cd639bc4a185430bba156c357861e898b11ec262841b25623dba1fec3f102790a4e00f921503fa1bc4149840901820e8c79c85350b6a069468d84f70a6a041423d81a903fa4e740be81f71a5e376c7e88943258a14621a8c4f30a310a4e37881fd1bf2007c23d81af0352069490a85a7052614e49ce8f851e8a390c2408f4685271bc40fe801f08f648540d281a907e613dc1fe840b0746346c2cd83e3242a06940d481b3003e169c378847b07e613dc1fe8a7f15ba0a4c0a9801f08f606a4074921507c6166c1a8875504223b040ef8f6686a3110c98089f30ec50a4e074845902a6131414981dd000a08443aa9301255a1f6c69c84810a8639a40a2855b06a2487269cc7471cdd229e1d1803306ee)) (q (ReplayFast.packedGroup 6 0x42126fec6b31056491c6fe82af0c554826029826aa40b16249dc52038ed2490c1b64f6181163d82900c0cb01be1472842c1050a39108621090849a3717d468d8538a3ff02ac31a930ca3f33f4430651f38aca156a8f8c55b0d0a389a8b1c56912c50e263c987e3071219cc8b151df8d36097a8eac68d24c12e8600b8ba0a383184449051af877246ba8dec37f02f146de04382d4a35f209c1f449c782ae16d239bc73707720f0c4e34af981ce2be28d4c47b00e5048e0918b749b2f0ecc6cb519d840e2bf25c9c0eb031126fe5c989bf040e2d92176c2f105da4192837c25520dd464e0d38afc823b04741b3518787864d428c1c3c323ed151e2918546a2d704c409c8032898b052426245b383b616ca8afc1dd02890fae2c283ea9d4b08b475242198b9e08626ebc6f11bad36a63778da890eb1bc443a457386f615ca18dc1050635330693a8cc09edb021c9ba4cfb81ce3db243dc4f310f5086e1bb821a805700ac67d4fb183923ec28acc1ef24791dfe07c877e99c70e9c6714da38752368a8a6c6912891452634c9380a1971a9c86547218da21c8267dc01719f52e5e2c484d6957303d469f49fb80ae47e22d9c0e9172d0fee0f089fa83cb0ac42d9406180c2079455c43f187e20fec370513b8606355a6f4c67b1bd12ede33c86870cfe2eda182c3050519362e2b48d8a9da715ac769947ea25344a40af43db8ad60f6a894c63524b93cbe3218814860f1a9c8af927d12420c1c79750d58b161bf285fc37b2059427e103820ea13b0a0c12950998622425634f83b9275e4a1437450939bb605326e4c5631bb630c692c8c310a7135f637883ab1b9235f2846c43d0a6d422e2b28d64a0cf161c0c3864a9bfb37f4359503d8d1a1f1a819c125217d40c62e28e269b531a9c6d4502f8c6a3582816c61327551b2630786c8a05748540bb4cf38c7a190c67947f789f214721c8c5b922d21fdc1c847a38c7a1e8c8cd4815902a196a40cc643103140a604193048afb16142be5027860a0e62812c6a91125071e11b81c6a03f177430d5017895605d2808c6910e5e1b4c3f6878b2021404e12c87fb0f0a404638185d484db1544136500387724d427f1c1d7039e0e9c3294fe183ba08327edc5f912dd3f5634b92ea9beb13bc6fa4fd3811e0ac44774fd1884e4722632cc6525b2466a6adc6f11ab53f3e31e94788923042c2484e1781be385a7e6c1d300a207427dec05700a60752436c08510d93eee06380d1045d3ede3159193070d3ec607a8faf80a202ba5dbc42708e91d2635a8bb6831f010c07481a90e92063a7c7c3950be93e366b485e89f0b1a448c145738ae61aa43664f178b1a1b4a786c3ad03a13be62c686fc9da33b4478b8ef9055e3c327bec6db0dbe101a7bbc3a308113dd633d868906dd35f637883ab1af93dbe31a85188afb12c46e9857c903316e440c4ec180d63b027b5c63b0cb53da631985ea9ecb42541a78fb09eb710bc2538e4487fb0a441fe44958a72125429e4f478c6a057a7a2c6db1e8321cc2744f398d0e19e41b64e0d86123832454c0f111513ba61d5840a9da33b4484f82b320853b4615a82b1206537d620a8df49d430dfc36281768b5316a47504ec1848235fa31fc08300be00ec157823500e61c3438a87670f02377c9da8315076e18fc3d64deb85fe4ef416e427984f200ec6f548a985d24b1a20dc41b11513a2e0828e8a9d4313f48da4e97a4d61ebc1d04e93891a27ca745c2fd26693a0e076807296cf0bbc5b34e7d849e0aaa73dc5fd0511119e3a087bd08cd39d6245842286cf07d40a6411f86ce053408e811e9bd7495c0394db983be0b9c3d64d7f883e37aa605c4fd266509ee6bf8ff8800b09ec1f281df00092f0e308863325cd22a624488a8813f0eb404f81d6975b14e46b28db8813b02747684aff95fe2ef41e18c0a95ff0eec1dc8baa86c70d8c1dd83b917592bb65e18aed07862bfa735c3a51cd539ce0ee8543028939be08487009cdb039c8a44e1f9c5a387c16e4e6b873e07c41cc4e67843a16d2732cb4f15ea09645f84a73878636fa518c3bb14e51f0e5248a31151d0636086871d0e321c7c95680b30eae1f0c9f1818c9cc303f472dc04f00f5093612c824c9ca718c472941b78fae1d340db490d85220234043808b011202547838edb0962061c4864e59810e02241494e57889636cc91c4e53889e35ea4adc5611b1524f64ad893d0b0624e24adc5850b12256a107c20f1b31393e25892310af1390e043808b0db61b7416e4dd18d1e49326e0c63522fd35ae2c193129a7b162c9ac4d39865637425efc087002e022c01482d517be09aa436c4ed10d9343631991ca981b081c95a4bf58116022419a839e97bf021c045863317bd2f8606a80d30caa457a5efc3a505b52efe1e192dc972f06a41064add86460b5250dc56712c527b631885e48eb3113c3ac8e2693b316343e349d5a79a466a4e0c9ed0b16161c62c49b1a34e1114296930c92d7088409b8dcc868b506c1a28cd2928718cc22a908a81ef0b7407b80ae924f17241308e26923b4eec50f858719a523f6319844f01564c3409b8c249157162c3e3415982b20dba2ebc7fb256e19c42eb48a7a54218120a1c109028509e611982789143504c56347038ce20d02231c70308c50d4626f80f906a121d611485b490c749442e94277846609da3bfc4e51a7d) (q (ReplayFast.packedGroup 6 0x1a542c187f097e713d47e84bd183f2038a5e6c11503412f2619a83c925024d7a58ac3c91eed0ce619c8d7293930f44071434b869627249b688310e123bb458a8aefa11229624fbcde913ee27e2373c30b1b3d0d2e577936d10621c2441589c906961b9c1d1868d0da21f1c5e48635176627f42c5919519152f267768bc598f616344fe4b4786522fca577d36d10621c24415834b0dce1a343e38aef1dda322c2c18c8495df0e8c11486f10ca22a824e4d36d10621c247768c8e8dcf1b9c4e48645187927269b6882911f3456c6cc46e786962f3447c89c9168e4db49229089106216345778bc5074a2f4431a86e7179d23e65e68bc9168e4db49228ce9211220c42c2825515de1c245e2806d11f22f4631e8bce96e70f0c8fb81870712213258bc3ad14eb02ac0e9434b94ea32445e88c130d1e0d2c4ff8b13190d0d2e53a8c9117a20d2c6438c130d1e0f0c35092af191a1bc4010434b94ea321c53a8c3f16e6304c648868f17a20f0c350813719020d2c374909b18fa215412a8b170f5633d2774c5651d1529d653a8a61078648aa589c1870b0e2c4a22bc457015633da601c6f104523ba25d9c63d0dcd2c4e41d92f3268521d611491ad162621d2518ca3118062eca745c22303ae07447d1915902ed300e51883c318050aa612782a89c1b49ec1ba4def912a14e26f4c5870b1a31d24fbc58513ed37461488d4a9b0b27242c38bc89a2f033468b4d7f819a469267bc5390a5e1e22519cd2108111b8e5198a4a88af14e429f852f0a5a115c67b80550dc535f690582929ad31a448bb4d39a6c248b412a812519e9244e21792ed122528ce12c8a3299ef4ac422b44ad8b0612b267acdcd26de01b258bcb1716e51e1e1d687868c83190416b4ceb8d0a1a248fc4ce38ca6074258bc259162d333678688468043333484581370aca088c29f85b500aa13942fa8020801300249524c9b801249f25ccc0091ec1048e004812293f700244fd4b75801245aa262c00909892c4e0048d7c95cf00247c6498580122dd24c1c009252125d60048d7e80b7002402d496780123a2a4aac0091c1924fe0048ae6926700246b4490f8012510a009c0090025210e004884291f7002467144e78012139a3c7c0090f1d064e004819291db00244c148eb80124b7a473c00928552396004943491bb00247e348b580124fca459c0091bdd22c60048cf4915b002467b40e38012038a44ec00922c100ce0048032912b00248a94803a48e200a447c2071a5522362588dd0910f40bc10c488188461832437c00901563734722884303a9219e06e80cb063e086a1d9c3b31a7921668448b128f0f18d405582dc8dcf1c24373865c8ea703e428c46f78c3a179a371cceb03ad0406016829f19d501a6080904a80cf0a0c4b34015820a4a82004c06700120df40338069002908e6092825e80cf22d411c8009002a019c9148377024a221c064888c88430cac7ea43738de20eac969433da22e25d484b834f1f6501a62b88067801201a4033822d02f90b968ee856310490ade31d945681b318cc8bf406b8766326c8a7402183a2363c0e7400980d60024010837b116a4a3c456406b801200841bd88b500d63d7c31e88b080d7008444a806b00d20ec43a983350772223a010c0211165035e9328f9c80430084286801481930ca48ef4021856e008403380690ad205dc092888d10b2227444383290b1a47a2010c00901b222b415b800902c6035c064822f26f21a2444681fd02e2258c4ad9285085e00840ce82e50f4a1fec972886f11ca24fc187c58d27410b9644a8d2b07d20ec41d9888124d6223a15bc06900ce15a409b81770446005206cc37f0c264a4a036c3ad015618d416f4009801222cc06b80c900d2019c2b4837302fa04dc1174009912a002434688b300d601a4033856f02fa07f4111806d01b20dac6f483b123fa219c1f482e51265036603688dd00ce01a4459856f02fa0dcc0fe8125112a1e1c476406d80ce01a4459856f02fa088c37180d900da43e206cc0691f2d01b6036854319fe43c2004c8b3001201a4033856906e605f409281fd12aa0024473889501b234e447d890f00d601a41b5937d076210844c240d9912a036406b834907760f7c15b42e593b21e9215bc069056e3e542a190de801301ac03480091bd23c549d2833c8013002445942b780da01ac03482b681b71a9c3654009911a2254004861301b2035c1ef80db0cae0324191847b077601b40358067215e439486e8eab20ea0c3c18982e480131bdc06c80d707be002215bcb991f35002600482b711d51bde6c28014856f01ac03486f6844b089415b52b180b2518234bc6970d3629b21b9c06706e51efe318844f0f7d2de630a844b0ace2de436343db8d520f6a954c0fb02de396c29f520f8cf6159c90752a5822e14cc4fd529d8b9209042f352379142294a88dcf21035e4012778c2af1de105162a1923702893b8603f80851dc113f6040911a885313f4214446788ce0502118c63d04614a561d28398a51b020c03f80851e0d4a162b0853ea4fb454c29e527788264982932d10b0a86444a930c06509e24b0a92fc0e101ba164292cc0450871495e0228413087149461118f0c82471a14091524f8dae4f3c16d524d83ba04fa91fc1eb045d48f65218311152948de2788466a46301341355223801e10e2908cd1101c2) (ReplayFast.packedGroup 6 0x20ac41a87850f56311469c8a58988b31543988c4518ab0ae41a2921e98730ae462a8c3918ce1cc415c8c551872319c622c6af0add30e615c869b0aa21ac441987f3283e30e46254c418eb2113c4938c3b84c6326a61cc2b90d361ac4415878514b2367c185935b00d930de045808705b9087e359882b248e1fec61b409f843e027a61bc5bb1c0a493c8c24bc18b1a16144f54b5f864e4a4a5aecccf0b0e28724dcc63123e22d94398844f06fe485c4dc853e85730ae434d86b31052456ca2f4b5b96b615542a98c9896b731cc2a88c7693df1abc30e49e59f46347c16f49b998724c324dac9b90b0a26ea4cac61d1a8915be09b856f122510ae09b83a518e210ac5ba42b993de2f0415c85650d361a34359882b13ca26d429689950c62113c29f89e99f964c324f2cb5b0aca1a6c359882b13ca2d945ae855316be27a41878c4096cb394c4938c7d0ab52d7634d86b3105a20ac3468c3716ba27642c38c4296bb279c70189ea96b7362c0928b64936b1e149bc8b5d024a276491689b493cb1e145ad89e526c20c3c12a91f118692d762b293790ab604949168b5c95eb0e9421549ef97820ae44f74adb8b76174c56d867493df27bc34d856516ca049429f842f1c0a314c61d8af50aa64f7a5b2c69b0d6620ac3c2868d16c927be34d86b310561e142b2868d13de04945b2c7c7245a26d42c38b6093df1acc41591630a7e10bc7028b6513de0c3c6234bc185722f0261cd22f253e4cb488f4bc19382487a215c33b053e473c735876285730ae421587318e622d8e36e8b0b874e0082215c2b9026e1abc2b7891308562c2c2a9834a96171a6c09b86af0ade244c358882b0ff62d8a489c223075a075c0528dcd211615948df456f844615bc8de8ddd03a2073c36e850d0b6a07dc6c7801902991cc611181370aca362c0e8853f1bba1154a148cc2876b2f0439842b98d360ae45e58f4b24690ae615c869b0d6204dc1da89130eb209548ef4913988a20b43468e0318b10ed634d86b110661fcc09b83b50eb2095499d8d9b16c10ed634d93f727bd0ae634d86b11056491c3c287fb1ada244c61c8c630b76466c8c282b9085e095462283b51615244e489869b27be160c62d49138d36244c9ef858316c135b66b68f4ba6aa10bc3fd87e3233651b47c68c4718c6314c7a58c5a960f4ae47fd91d488572d7c583842b18a509c644a86891fa60a7c13892e9252909a602b826880d74d84520806b15014bbe5358a2d21122912976ca6917e22642975c255024a1d624cac99513b22a1a970c2dd25ee0b7a099c13b026624ca96fc7591c4e04ec0998e5312652fc62c584a296c72a3c3e1918493531a343e38bf1135242244d94b0b96c64d9c58552d988fe3ad2927c255085e0ed286ac9ed1396380c4e649b3936643545a74fd3912a0a7c9384a05836234aa501ca0514053c2623a8425884a14da0ccc027033108961d482248a8f1a7c2a341e581ce0792256c5510959019e2e680669dc31b6492744418b8e11021b2c0811dc104761b2811c962314b45884e4f8d223c22436c68f0df918fe032886c823f07d408f41e385c618fa0c6c1e303190c1e30783069c8b0c2c7e94db981e236e2002c0f100092eb63298bac95e31614727490fa866243a575c7fb0d1a42242dd919b15e22bac21786991e110ed63c383b51c89244e35b882b0f0a1fec2dd891323352dde2c38b76a5a719ec67552cd803a02a402c930ca593287c50552c789f21462962c5330d154b0e3ae8db0a583160c2c58a14a14f27442c38be895eb27bc2c38c5a935326a42c58af4995f0ee48534ca7943e28642c28a0a943f161c2c68ca688d711ac50f858d195d4ae634686fd243a1fd433486990d36174c5f152b78452354408a8292a5673f5499e52b1a4fa4d52952c1371e194a8632f8db6a5270a3c1cf5291949a161452852818db61b7416b527d826e4854752432585960c92833c52320cd47f60be91fd06cd2c963188b24933349f49408998940b160c50252818b0a267293ec58d154b161c5524bf197e2162c4e85265934248a62c68aa8a3fb05fc089817ca3f32254846c5690a7215a48468b74a3d71ee49b08baa85e70bcc11b8625205106661d2802f0032243c472829d0332038a8efd33b16c52f568ef858b0b1a2f52553d205154e162c4cc51df939616244e74a1f88d6287a8d2cf9d13452bce1d68af2a32b16142c48cd09b6736cc16b40f581ea0b6a1a5c6af069545ae47c883aa2c31dfc29e816b0a6d454e07c935ca29f061c37f49ed8b1a161c5e94441888227b284bce2d212d42be029805703ad2b9e099813b15cd3f1e2218fc6990716246414fb38de245f2660c8951f650fe603a83f91981426e0668d3ea12f0a2417c82d6a0970be468a4fd5819a038428d4fc78b8a11546434285850a19523fbcd250fed3ece5ba93789f3b161c2c68ca49f2f323403a4f8d88964d520a4c149126536ce9ae82da86e31a1c1b84b25889e36cc2ad43718cf20dc41b7929d16493dde06780df045d3d861dc93129ebf0eac9a64f15829e0daa6f4c17902fa35ce02592ee991731fc6454cf58f5e47aa648d3ed14a1323e02a81d6991b02ec6604c87912a24fa224c4c7089202a49864c8198fa14e429b843f16e931f6296889516ea114429f4c3f8b9a1a142e58b750a71304e16b920905b510de21b85388fe3)))) (q (q (ReplayFast.packedGroup 6 0x27dc3988270963718cc1d586d116352dbe2c49244963745fc7218b1d08861154579829f05ae0fc44874af391ce1e3c44a80330a6a2bca52bca570b12160c58d49f793ee1a6c35988310e1248747768344963b3da40998f0294af2cb47018b1c926718cc2e48933014a368a34bc44b18550c3e5b7844b185627dc34b86b3105620c43848a57180e298c187899094af29647b58a56985b26a42514c2b8c225132603c69b178f2a9c90e4b6f93ee2a9c251921f178d27de03586f11bae08b427b89f7089648e434285eb0d2a1b7c6cf830b2632102a4fbc06b044f089c6eb49cf939e154c4fb49f993f2154c50749d990561a344ec4a9395261f1a4dac6b1105a4f7c4fb8b6f259226d4a2289ce96df1a342c68e03185a285c31d8a1896d72dbc2aa8b6a97031ad4518846106c52dbe5c0855316dd07a60bf817b03d20532602ce5b01f605e21dac3b5245a26aa13fce2d04fe1902600ce0d24d52f9e6d1909b05552f06141909d26f60f840a58d6e977b38b4a2c4bb58c3a17a25d9c69524ca48725d7c21d1cce07dc8154ba981aa031c28c4ba5974a1a2a56ec08b010e031c0698adc974f258ca238894974b094c44a434f869e3afa5d1ce6b033924267de944a88331064930432580a60c92343c90927e9048e3438122971304944d74b77931a162c51d49098b0624225b8c311145d2d7644a937896b74de44ad86850ded2d469608b5c969f3c7c1ee48af8d1e22ba5a6c4b11b11252e2a9855512952d2e3348a28968b473c0f88762854b037415281f0967b0e641ef81f1873207c48e74b3989c618da599c5390cf62e2258fc1e9186127864f0911e96272c4c1e183bb18092c4e5d183b917692c1e7bb927295ef4cbc2744aef8f1202c4065920a8e93038498446b58e920f0c35a8c0681ef03dc16b4aeb8dda1b2a549c5870b163282514c68f2689287e67990fe941b3c5406044038d3a3cba149c403052512fe25f842c928f11ac4a38a0c925f39f416a48c191823002495c10509ee14620c5c18b1ae901c676590191e7601c47f2492389ea1472486cf1f0ec5203688a8f6510190d3e72f834f1d2123066788a291866230467049018b8a379436b85e491831a3c58940db8dde036a213c213084e3a4a432c92f124624044608865121a24aa500c0e924cd17ee8118efd05664192204d1fd0811109e2fd842693db0c24998421181da08420c5c18b1d85279e27b85b493bb041468c49db8206146a4e7cc970b0e28024d7c9af0eb126e68ca8ca50b0632b24dacf9d141126ce9028b5b14062fc42c38ca0935f394c2278631184a4c340298c9b124e21ca4d5c9b50b1a2dda4d4c9a90b1a16144d649a99356161c58d4913922616342c289dc922730542c389da91b72f04621858713cd21c609b89128f67267c2c38abc8adf379c4c2893e882b352ca3c841509de1eca15ccb7123264d9210fc58b248901ae0358a6f057201ac10f87310d5e15944dc9245076b27b44e5858513990ae61da82b900d6429c035821f076a2f8c34c86b310621c245de86af0ade454457b46ff8c7a226a1dac06b25de1a5403582b9043e1594357856f076a18d42dd86b31c0a45b44158829085e095429f85370d1214b4215850d1b0a21c42a9837f0dfd21c65a58e4f17491bfe97390fa876f18d45d943b58572087c035868d26da20ac41687fb233610bc2b2853f026e435215cc06b043e159490e8699160e2d2a10fd245057201ac4d7821f248a0ae403586b710561e1434683b5076e273c2c585831399171e72987591c4e04c409c8932876f04dc0af875904aa0edc2c18b4f0f722ea21dbcb4d0f722e9a1dace53089e20ac3c2882d124e23f44478b75024a171c7138255068e26ca10fd245057201ac4d7821f248a01ac35b882b105220b44d4815f076e06941da8a1e876f160c9fc8e6510e10ed63c9878515262d4457b8bab264a1bfc46d829102162ebc09683b707692a4e5758b4c943f2ef45758b44843f491415c806b043e26be4d78a1f139f273c2c38be6943f160c2c589cd135f51b45e3421fa5da1a5410f93f8911f30ec78145a5885e37ca15cc06b04e349149e1931c80d7169415c869b14b21acc194825f105604943c2936104aa1d6415c921f0d361acc416806b0b4a1a343988a1f188901ae44782b904e2296434d86b310561e1441a87ab0f2601ac549488f857209c452c869b0d6620ac3c2936104aa0ca412f81250b4a057c90f875908d5169634d8aef04e20ae452c832904be04942d2888f135e288c2b2853f163e33624d7c3290d36097c0929089135e159429f8b33163f10bc2c392b8911f30ac34d86b3105a2b44346908904322c7c7018b328b4b0ae41388aef14b230ac194869b04be049435988350f5631540af85a514462cf44478ce48b4b1a6c35988330fe6422459c89af0b16081c8b18c7f0b4930ae34d86b310561e143c988350f5601aa577c2b915de31b2586c6b310db20b44364aef857209c45778b0c8f1b022c043917284e3319c15c8a5904e20ca434d8b650a9a097c975933a84e30ae461c8c6715261a6c35988290f1a20ac3c98a590652097c0928cdf04aa2694639856526f214fc217845104e24ae42c381ad1b2e30aa138c689074a31c41384c73923a487a633c69b0d660ae461c882d0d1a311450f921e988b282c7018a1898730ae434d8c390d66) (q (ReplayFast.packedGroup 6 0x20cc3f988310e1220ac3f187cb0d5e0d141f8835f0cb618e426c842f26aa326c30f834b00ce324a1f8ccc5277e334a1f0c31904350f5e9b688310e123bb455643198de24db4418870903a20ea4116922b07622494205430fa6da20c43848eed14b109ce5a5921c83a30c3c1399089146a07448448b6f147507460e89089146a422446a898c84e70c649b6882b0d1a09ca18cc1d1061e4db418c882a87a333d46e7430f86ea05240e8830e86eb05245d9435f8aaa507a18cc9ab1c1107462b281d084e709cc529430f958e2dbc55442a9a42a09c60b3853e83a304dc43a81d11d4900961d8802483a312ac0b38d50829309c40a481d1055218cc8e08add061e0c641d6851506af04dc774431984e205240e882a90b8a250c7b4844315ba18cc8e0830f063226cc922431995ba23b435585651982176c141829b1a221dfc3a282df127e4b1436e8bc1175e2d3c1ba89c7181e18045cc93e4861f17147b4844312861b445da846a8553074434b81490d5e1a34154924506320c3c18b8b6b1026305c9b691e7105a0a4452b430f8a9a0c3c09b80210dba3a2a18cc54d06ae0c3c09b8223074e14fc19c831886af057c1f84319861e0e9c1b8430f939e1a5418786b2855307442e2831909460aa42f586db06ae1594010853f12260d7c4d542a984e207442e2831908aa110c1ab85650552485439942a98552176c5d48c86863309c40a481d10b8a1adc41887090d561b4419a8de50a5a128c18c85eb0dbe0f440af89b287a3159429f81370272243446d89a90d2a2394188870686331b4422a92c506320e9c0af8371844635321afc12511710d6e0678d2519d50ade31e8cb683a30adc7c681d086af1a1c25142b78d5e05240e883570de61a3434a86b3105620c4416870906be0d6c3e38bcb062e295c15b89b886bf18cc1d6861d18710d6e35783570292074434a86b310560d6c34687c7068a4fdc6578c1686b70d6c0af435783a21abc1ab435b80562c7422a8443132a2bca1abc2231f1a04dc84585650a7e11541ab8d9d0c662d6a1abcf1f1fc509fe13f9096867304d4647430f8d1a20b44ec8e0313f1074634681d10d2a1acc415921d240a0c3a0e8c1490d2a1acc418870903a2112c91c86851ed2487418cc339135107460e8869506ae36ec18c43578d2a1acc41887091dda49145e2858d0aa6284218ccc9d0aa631ea0e8c6b7105607440a486b710621c2418c844b24721a1434a8f6927be30b419cd15111b50c6634a89b4862f4bf4645430f9526280a0bac0e1240d05260a48f8d02e90b5e671853c82671a14099853c82eb05d410dc695178d07463468aa70f8d05d6138817507a230ea0bac149089648e43428f690de209c4573823f283a38d444e859905f238041ff83e0829305d42a682710d5e052410d83ab03a218cc97d8b1b08aa110c18b808705821e3c01683568437052413886af03a218cc1d4831925f634fc72d83d7062e387c30e83c90b860ddc79c41d193ba05260ba854d04e205240e88b1b043604dc1108bad1e1907460ba854d04e20ddc09b82211ebe12ac0bf414984e21abc0a4863307520b5c16f8be71242022c2e28c2b178505261388175188a1abc0e88377061e1b7c36c814925f50c3e13881750a9a311435781d106ee0d7c1d89243061e17142ed833906b614dc2968b750a7d0d6e2e292430bb60d6c7e392211cb50c3e1f8830e86bf09c40ba8c450d5e07441bb8f7d080e4bec36a814988aa110c0a485c50552176c6438339929621920a4c61d0bce0dc45d4814883a3086c1bb86d1066a4d7c37b875d1bc905d61af833904e21abc0e8863306322c6c97d8e5b02e90d5e49980330b86176c30e43178c664bec18c8e5b062e0b741eb861d1a0505d61bb813704424a948ac817483a30d7c1ab827102be0eac1bb8137044207440eb9159202d11ae2ed8fc687af18cc1d482dd011617147b486ab1286110c5da88ed208e2e3c05d83d686af0d5c19c435f86720d5c18586af128e128a1abc92b1bad0ce6138835f0d5611ac1d583570c660b5c58d904706ee086c09b82210672482c7864373a08e0974306435788d60eac35789f706ae4bec36d876486af09c41af846b06ae057c1d58137044221e40eb84ab06b7171480787211f8e0aa42ed435787561aac2e28373045246b4601835707920f441ad9243180e12ac3b086d7174a37943298fcc985734fc02a8443176a411c35580cf1a4a2ee68e4860c976b1b4414f8c8688d72b9c25186b7177211aa573cc4504e11d8637886e1171e1c822edc33721390aa635587af054e1d8415480e119d50d7e13886af18aa0eac1af863305ae2c6c1bb861d208e170c6a28b851e710d7e4fb8c550d5e09c41af815f0c3a176c36d92fb06e20eac8ac943a8bb731541d589f70ec90d7e1d586f106e646b4601835707920d7c1ad92430c3a30e42ed8bb50d0a2b9c29e45db8dae11542ed8ba497cf18cc1d482d718562f9a62ac271188a1abc1c989f70c3a128c235863d2201311610d8c3ba44a375a61cc5e70cfe1b82615cc2b0cf218742e146f787460f245dd8f7d0cf21bda5f3c61d25f635145f3437186e2179a615cdcf053e18cc1d183c9066a425c6004c0784524adc6be430f8d2a1a34187921287e348144e7430f861e4b6a1ebc3f107ae0db24fbc37704e10c3e32189b884e709cc5264271861e) (ReplayFast.packedGroup 6 0x31612a8066813f1a84950835280d32c6467c40138ad6027c0628595002607f408087b70c26286c36d86dd0a7e15cc67b844d103a47e4553811f00d2090c07a411f8b1e047c34783d9125a099c82688410f850406062809f0ad6165408083d7160d0406062858f013e1654133810107b2047c0f486e3146241320f4c5950ad6031404f8101023e07a40b682670b1e14b44f9853f085e094c82e8e8709024152129c7a31295047e1ec831d0b1e2bfc28490c082031654133809f018a15ac00986890d0a0dec5e08c810a29027e062856b0b2a004c29786890d0a1a0433d810106f60f6c81686dd06be027c0bd82671776057c08f8f7704a60a92080c0c50ad6004c296852f0d121a1408087f7074a27740f3819d09ce038459e829f19020c0c342867b08da184c30144e789ce432c42e90268fef0404062852d0d121a140af8f771afe432c3d78b3d0dba1edc9394509936e2a3a080c013018a15ac3fb852d0d121edc36e853f089a2254a08883d258636c4487810102bd0c0e062851483d315ac297835f03d103160098595166219ec2b58223043a21bc6ed83210a5a1a243428e310606320406280e109f24e52181c42f0642198c0c985090502432c129863906060954133839f23561fec2ec91ed15fe20522cac0130ad60346296867b0d0a102c30785950a5e1a2434086c70a7e1b6c760898680271a24340867b01aa004c2058fd117c1004e06a80d301a2031c340867b161a0c8437685630d961954969837b00252c3600b80291f764744a13856b0dba1edc5d38ba0960703ec68e42b98f561e2c3cd82b895f7098c13080328743239c1d04af78dba1b6c18e93b7116a0b72153c15f054d062e23a818a95e314142cc4aeb8c6242aa573c3d900e92b8e3788478871f1a441c74aa5826e2d8c11181d6952704dc5984a578bee382a520ce27029128a62b5947f0cf61b3250fc5430d69173651b83111511094e01885cd04a6060c86549f9863a344408289f8940703846b849f981c23dba4fbc2ff1c920b524eecccb24d527662c5892a854b0a940ce93fc939f1aa457549c789f2195a1f7c44f07dd08de1c9858f143d018e0318236936f0c4451e40f78b92250c91c406980d203da447c29f08410bae2e48137111d08de11b82eb205101a603482de8513159c8fd423b8c6638b4144823b019a36ca25fc53708862dd2237c46f097d172631985c904c217aa4a1c6851286225207ac0f51b65168e49285a2936b15946608895088614da4d9c1371137113c598486f8eba1d8c9bc48498d520c22419c58719b5110622085c90bd9200e401862a8e4316f48aa444188822dd43df46b78b8e05222d1c5550d6e20cc3f988490e42168a1eec69114a90db618e836c86e351b45b1837086db187c8214323a8da503a184c6ed22ad052e3d18f5b1135027e1ed856b0d521b3430d8c3f0dba1b5436d889328fa14fc344852f0a5a21bc0a589b300360a0c331836d06120f745da8cfd013e0c8c4c549b38a5e1a2444a897500aa013c16f82dd00d205fa4cac69d0d3e2ada4c6caf70a29252e52c82591481251e92d84c692671b6c36f840e8f1f1a3c49543c992621e3c228813b0a7d056619a83c902b22c52495c6a30c8649fa490c423273a13a2486c6431905236e5b18fdc917328ec2a88a3685af096434782d690f318f452c48758116021c16d487181fe1322437cc0502f5219614f8022813f04dc04f430981c20c245dc4863a68e29623e5c08b236d0dc69aa8137089a0dc2317d46d10e10d2e053806a85af1bf48d08a28814f06b4317896b035a08840d6862f043206b431783ab0d5e173c9b6882b10521fec8ad80a70f960d2c8cd842f05ad0d2e52c901316062ca48c38afa85af51b4a0582d70cf61a04342868901be50447e88ae2814f18bc9b6882b0ff606b472c83ab069609543e580a710c610bc16b8c9b01ba14f4153828d24e1218e972919b0dfe2d023e5c13703591e4633b86e08697461452c9089069518be3c8854d00ce09540d686950d6620ac3fd862f0bb11e46033825519d21e423d9c03122411e46033825508621ada3b2d36520663fe23b0c497093a14da399c26700cd0ede88685f1210d0ed62b48c7d211906b6035936d035a1c1c1d48831076e0ed20d6c9a5035a49142c58aca8e430ec49cb41ad94b2269438383a9076a4db441587850de249142c38bed245a06b43c891668e0f4db441887091dda290437fd36d10561fec8448a590b76461434a863d1bf91bde3d9858b27cd1a5e34d8b4706e90ed61da860186ea095467443b5876a2d2434d837504aa1acc218c82b0ff6461452c43b586ea0954139858d06ea09549b6882b0ff61764218842f0f0a33a470489b7076a4eb21bac4cd06e9179e41588350f0a1e4c3d582b88bb7113429f44cd899a491455286451415133692289ab099a13f465344cd99d213342e886ff194d13f634a8e0488d71a34586866923210ed694281250769115e321914888930eb443744218b9a176a205d20f16f1101e2c7850d1c0e01d4285931887ff1a3c43143f18d3e2efa1f0c01d08910f5e1d6845683c3078427e435f82c24aa20f1c69f1b7d063e0ed818e81df03bc0f1434b960610845a0431986520cac52e41d18a462bc2033c31907c207440a48221254a3d7c72c8181011e02941eb936d10621c24776813726da))) (q (ReplayFast.packedGroup 6 0x2ce26584a709b6137c0a090771dfa1c7438f92ad0eae02cc0b28fc2816701047a9854d021616cc0c78c8907f602ca0b2d07f03e6389209ec4f3001204f428d414180823d4c26584df107e3bf208cc1db0102019427888a8822703c46e24041808241e427a81192392010483c81130282109208cc04120f2123484040bb807a3a0a020c11320ee050483e81370082166c23e8537023202ec7c185430ab21f6494d83fb04d241fa05dc0410226050483b907d08fa04dc2cd8009029e49ec7f78fc302a23a3c01e80ed00e61c3c38987b10eae4a8c2d984cb0175044e7189079028241f490a8e8f0902485474781370efe3bf4718907919f61c4c3ab87dd028241f409b80410b3615647c18113029e41fc70e8fc30b663fba0a0c041027b169c83f410da42a3a3a073ccfb01ce342a05dcfaf1df90106020800920fe13dc28d404182ca010483c89311d264202020c165126241f4265804120ee11f4209821120fe141c2c881d903f207cc0fb836b1f863e0c086854302821ce43a087b10f4210cc1a5855c808302ec26d907b09da139422f8efd03fe01940b2907d09963e0c2a190811fde3e0c0ee80e9001204c409b817d0ef6347c81190690082121415a871d0e3206249568db905c60fec83a813d20c9091e240854308c633ea0ffd18f20fd0596265816503fe3fba108c9f320f211f454b85431f0602ee05d907e83ff00240b485351d1e41dc07681ff0422248c46b421181da07fc01e80730e1e1ec4951843520f210444f941ff807a11ec24580731f4e41e20cdce3120f102ce0ae8f82801303e407f8efd1d1e2be4004908301fe3a3c0818fef01f23bf40829069019e0334059811b20fa07fc7a9819b12ca42020cdc53511ad04f60cd8fc28237120c24090772102106c83c40b38012420c0818fef0166077c83f813d20e902ce38987570e1e1c6c38680b301fe3a3c0818fef01f23bf4082906901ca033408d8f53035e1d6c69a820b03ca408c15683e520ca0a8c121907507021e7c2388fc28237041483480f91dfa03fc747800921061c3c38d8211048e046a134ce1d1f85091e26580cf27e1046e7368485055a0ac408d902284231c3c38d80ff1d1e03e477e810520d241ec12390790422121c83b84cf1a660a1c24282ad0562173c811826920c9084683d8247042241e2123c70d0f6a002484180ff1d1e017c07c8efd00fe040c7f7810520d213b45808db90bde41d4483907e842341ec16e87130eae1c3c38d80ff1d1e040c7f780f91dfa041483482470b3608441888d331c6241da123d07d0012420c7058a57152e17fc3668a9b0aa22a8a0ffc70f0e3606bc3ad8d3503ca408c156811ba2764192004c00905ba41f2004d07f01ca041407f80f91dfa040c7f7800920ee3a3c01b84831d06046c387871b20d203340ff8fc30352079404b9065055a355a0ffc70f0e361c34082906905d203fc747805f01f23bf403f81031fde03940ff8db90f5a41d40ee8f830b6245640d281e5072a41920ffc0cb019a031c27884ef20f241ec26081932399046e387871b20d2408c3ad84bb1ea606940d48fc3022a387483f4009820a41a417480ff1d1e017c07c8efd006e01fc0818fef01ca372c718907909e20b7483e84811d061c3438787151b721eb438d878120ea076c0ee8fc31f06002481184bb056a07fc18a400981fe040c0bf811b01fe040c06580c71a5e04741b48975083e091c00442dda0fe169c8e642c58d1e20ea0a5c5bb02950afe31e83871f6e1e6c33488551b6d09760ea828f1ab1064636290c883071aa427040e38c0a18242818182817707dc8c64077902e4542031c6a70d8d010e33f8e2b0c66010c2e185e5088e139436c806300f63984066874505b5018e26d8075191a4a5c32740438da223f426582ad00c6411c03b8261057e17841628b8504ba349c32684a709f61cf43a192bf0e520fcc39384eb0e7613c40218623172501de3688063208e1b64341867f0cee1a0431983d7088e279427282df09b602ea031c67f1c561b6447e863300c60b742728de080c71b6433f867711fa18cc2f08d7b00ee018c16d8d2726ee13ec27981050e7a1cec39580e3002a0fcc39282fb0e46183425a85f1070a4b2a031c0630e7a12a2031c8fd055a4b543dd873d00ea0fcc39287270e0a1cb499f81db01e21cec37d862509de018c391407781be06440178b3703f21cf403b41918c6617846bd826111fa0ab457d881525aa20740ec80df0196037433f86810f761cf421680750e5a1c94393870508b239ec0fc8d0f267e0f1c078870b03220bcc391481d83d61eec03a481581ba178436c88fd099618cc16d8d2726ee129c39e873b09d61d0c39483f30e4a0194278804305de0d34382919f0c9d1fde368929924191b8e493894323e508c625882308daf4d9497587b88713061c1c4465f83fa1d922f5c3b9015617ac3d287850f264d9495e8ff88bd72bf49d781fd061629d4036818120dd165635083c3255d15ce2588f3689cf160c3eb88bb0fd207f466e446d8d22455433891e887af17ac36b868a86f34c3c76b435f89ee2f420d0caef03410d4e0418d00827704ec44a432fa80a2b4a181c32b065e2912129c68d04a50a96353937e84a71b4c9c8921c83d3389c12a83d482b31a9c30d411f8d521bbc1bc815923f5040635083530cbe47da07ac82f2005) (q (ReplayFast.packedGroup 6 0x292201cc011001e063c6748a2a802300440c787c300720c44007807310561fec037842f2336252a037c7c300720c440c7800f00de48dc515853f024a32448ea858715261032039c6b30d3228da008c01100df1f0c01c8311001e063c2cd8a37117209b441588290d32166c188806f145610bc2e884a316ee393c0af8a2e80df27544a540398072003c0c78a4f211228da01cc18f0d32367a008c565246d003e0c78e2304ce0c74284819b00de186430f85ef001e00441bf8349011a3fa40b1815702da3d3c7bc8e7f00721a642a885430d6640ec41a84890f560fb49428c628073042401c847b0286471c3898073017202f4233848d207502360c7800f0a121f0c41383ec80231424133831d206a3fdc3e183ed0f4a1e9c3c2882d0d6619b434c8011024a0d0c5c1401184ce40d42a68011246e458ca0c87c68023099c1118144801f01bc30f847b0c3217bc0cd8509031e099c18e812d027e02341bf80b11cfe056c741870d0e1e49e43d8800f1ef20d840a9835d20423d3c81b82f104fa004492c80c2801f11ec741870f0f621c3494d924d1ce6003c81d8489087240e20adc03d0187125c81c40b18f8602c451e825714a902c623d808d03fa17bc2a680b102ee0d841ae80c301da3a0c13c870f1ea21ec424b848d20d6495c83640c39c8e3a3474d823305e209f43af87b1018505164b18374818711ec24b848d1d3a495c74f40b18186039407480ed041238ec91b80510a1a02c2061c47b011a054c2f7814502b605fc72a8ea91d3e17e473985431d1a1cfc3a0823324961ef4061827c82ff17bc74182790e1a4a6c0bf85f9219e39cc7c9417f9f0239cc836415b8bde17dc2fe8ea904f241ca0a2c47b011a054c2f7815b1caa07740a2848d1d3d056e0a9847b0bde3a0c386929b092e05fc246815a82ff13c47398d311f11056e741870f0f621c3494d90c51f16488c926408d8e4e07f42f7854d04ce40d40be817f1d3200ec0768e8304f21c3400487b50bf217f485e90b309e211945808d31082242d485c90b1011a04e44f08533098904fe0fe854d04ce0d2434d837f0d6640d40bf88310f86049438480c922a22b92096c06f0942187a037c19b0a12063c18e90bb06fe076c1a490bb04ce410c2a68a3d14aa095c0378ea702ce056c7ab8f910212067c39c9255156a1a6490e81b1025901be0fe8349217601bc07681d90e8e05dc7c8870d024a077494d915f027e1a64196825e83b70c74284818f04ce410c3e183ed0f4e20b435986990f521c248a88b2683b30d241b0835d20e2344c861419b8a1237ec0c7c18f148648f40cd8b6920263efa0cdca5b00ef404c03b418fa47a099c049836d031e388c6d0883306e228920c7c267247a024c1b6819b031e2b4a0cdc3231441063e0498e230e5e404454a870922a22ba20bcd01110c50506043808b1c6a3b44469413d8dbe1b6c51989328257190c988411ba2563cfc267913e8227033417e88a6821b0e545c24009a0fe00248c78fee81cf16b44bb40b3a2521452022c03900833a0c9818e1a801302cc83d907f001213b483c812b0c4241da004c10d2106039c83e8009023604f47474009821a420c022907503be039c83e907f016641ec04280411ea6002409e8e8f007203b474181650e1e1c4c17382ed0e361d5c8348b99022607cc77e8fc30582069c248884720ed04f60869083008a41d4073907f03fa01040048179031e04f417681411731063e073907f00ca41e40208621091e49a44f94179a0fe039c0fe804101d203c477e9069010e259c0a0c1f702f104f60869083008a41d40ef80b320f602149ea871b0f5a1d44089818f1df9044e0ef80411ea606bc69a811304160ab483483e306350436022907503be02cc83d808500823d4c17a812b20ee050477e803f01d204f4086816580be066a09ec12b20ee039c83e907f08f605947478481027905960a08efd00823d4c074812b20ee011483a82f503be41fc059907b010a188483c806527aa420438d873d02ca34d20a0c12b20ee41fc0048dcb03b211ec27b88470efe13940a041d9808a41d417a81df016641ec04280411ea6063c747805f007203b40cdd2331d05063e095907720fe00246e584f7108e1dfc272849902830eb47b791990a2d04ae07380412511025e02f848301da48cc05d404581ce07f4020817f00823d4c04b907720fe02cc83d8009008a420c37c88b11dfa0224267880702163f0a022c0411ea6025c83b804520fe07e400484f7116641940fe80b320f60bbc09588ad0112021c7e181cf013a3bf442b84cf069904ae059907b20ca189483b800920d24204250873d2046377c3b78147281a37d204bc10d01ce41f404b84810335025e07680411ea600e483f81f9001213dc45990651d061c3c38d812b1dfa06bc04b81e5055a41a417d8d1482571c3c92a870d0ece4c0407680411ea600e402f81f9001213dc4599065076202cc83d8087108e1dfc458835f115a0ab40d2908311a20b848348b6706a60a5c6ef800d03b604aa09ecc0f20f1039e83f800909ee039c2d3851c81cf127484040b3831e39d40ff8efd03b23fbc0208f53035e050483b8045031e04f426580b31d1e235c07341ff89be04f40c741d9831e16a483f41418282063e02091890a7d06263318b5c82cb0ab481182b520d2023c2fd82f700120c7a0a0c4db0279) (ReplayFast.packedGroup 6 0x51b464b41658222153418b8d65026e1484296852f0a7e05942aa825c82cb1a542178e050a9a1a340b2893d030e0bc412a8afb14a6057c1ea8a7a830f333c8bd8caa82cb113c2a441118b5618f448e410fa3ea20dc0fe854d03ae14fc04785a48123156c5ea90a280c31b4c457878b0e0500362c5869f0b3609b40c384cb03c6089c32186470c92080490d906725ba1f1c41d87d707e247d42a783c507721f4c3e782051aaa14540068383035207840888b970a4a12f40a38711122a25b414488f0801b162c0c3869f044e191c324820124364b741f891f5078a1f5c3e782051aaa190c2a7874d0f8e1f4c2a6800d09b206ec2179277024a39bc2a585210a7500362c581870b361a7c26581e3044e191c324820124364b741f891f5078a20ec97987d70f9e08146aa86430a9e091c3e387d307721bf40d28381012202544628165001a018408781110a820a546948e710eee3f7a14acfab0eee3972088c54b083219d2087d21b0a9e1924321869f0ce60cc42a592770c7e1012030c52706660442006c0610e021db4006810f052a0e32123c4cb184108062cd858f030e132c11386490c8e190c2cd869f0b16078c28a847b040236b42d089db0fde13d427987e31c4238a480d84171c2a2c02100c59b0a2a11ec1028201048e13d42798e211c52105c0429260848f145423d851b1c2603fc07c8df71a46350c02f8cfb26023f12113c69f23b5078e31e927f18424acc719418783c6061c1368227109a392c67882ef19c1078e0c3858b0d3e078c31e8e4b24fe213434786910fc6406c5c541e383c6061c3538893048e31b462f82ef8d1e419a150c63d23b2392a0f1c1e320060a8442641e383c609b456b8187054221348c182ef0d1e419c62e902517d50bbe635902517f10a860f181870b161f8c704901b19ad089e136858b0fc6382480d8cda83c7162c32185ef0b360e4c495858f1c65061e0f1840b030e078c2c083930b0209b456b9169109a1f8c80d86430b161a7c2cd822717de0f0c2c78e3325b9089e2c0826d15ae45a442687e3203621543d586430b3646742c78c6106ee43fa0f1c1870b16078c2a782090b3a1fbc3c281a514b22e249b241e3830e078c1dc83c304da1a7c113884d0dca392c61e8bcf192a1b246494227830e1e1436b87e320362db20f1c58b044e078a0d3cff9034e4d92113d351109a0e243c2854f0b8e09543dc8b6c830f061c12382a0830f061c2c5822705f60bbc17b9183109a38249b98cb285ef4dcc1448bd885df089c17d818707021a7c17786e920062c4c85f8c4885df162c42688551c121eac8ce8c46844f162c113824705dd089e0d282270b16153c2ce87ef0fc6382480d8ca285df311c61a868f1c210a860c3858b034a0a841778c350a9e082462542ef85de0e0436482f68543102c0c3426d8b160fda0c3c58b05fa061c80d82a10fca18f4416826d19710bf61fb8ca885f745a4426884f0fc620b480d826d1952162c3c79169109a1f8c80d840b19450bbe177859b154e0bf417d42ef85de282217ec18720360a843f186430fde0bf463c42f78b36163c55382f713960f0c8c1884d14161f1c31e8e3313da383a17bc2f70b362a9c0c38b73054218f45ed42f78b362a9c5e98c152306213442788531c1220b43f982f7062a09b42058ca8862b31d417ec54f0b390bee1778ca485ef281c6518bd716e630620accdc702b20c22013c02d004e320217ac75d0a710bce34d91e085e347c40a442ef8d3e44ca176c5cb08dd0ba670c89f681ef112c07b40bb890602ea073c10301cd0b9e7298c4085c7394c220405580aa367216ecbf517690afe03f8a0085532d8c1ab417382e60aa215ec35917790a8e376827c852f003c1118a93154a2d8c4d983391b390a4693e8a9284fb371c2b88ddb0b6a27842508b9f1bd200647f84279845a375c21b8b9f13c109a654b869f04a22a8212bc69122d5089e13c82571b522a7c54b899714961a4411389d91535089e12b837d1b5619ec33e91b30cf2468c13485c7044d09a613e825704d20dec5304269932e292c12a93610f161a4413486d284fb265c13e825710922a6c2c58a970d3e292c348927f0c7a2a8213eca4b04aa29849b0878322b62a5c530825704f245a454f80db282a2a1213cc56b04ad09a62c38a9884bb154454b425795464db441887091dda2a82123c20701e906d65a8892a8367374c1f5413b8276075205cc3c3017106be123825906220af434881b3068e06bc0da8b2e83671e2c3c286d30f4a06cc695424784b21a443ba87790876478c3d483471a5606c4369423394063412108ce990d8a3a9a105c58f21f1082631e837883ff132c1ba41e5867e4f2a0efc6d1074e4b440af40638c1e018a0edd10f1f3e3afc794910d048e44520ecc029002e48ec132419fa25a13bc89b419b866a30020c7d36d10561e141a389ab248905fe2de88030be5056e79884811c7d052e58283b9161d051656b8abb08c22a8a0a1d0cd21223eb480a910d09ba3b1a09fca45145a0964535412d881a042691b82070f8503ae0499048818718f40a540bd8bda113c729813281730a4415f40b181d203ac7ff408d87460a741e5839c80e726bc22786310aca04e44988b65261a02b49938f4080730eb4055825d0f0d004632189d2801f004401c818f001e42240378d9f0cd251c42ea406f8622))))) (q (q (q (ReplayFast.packedGroup 6 0xf8417740638082001403e88eb0da2002c89484db09e6210c4c180ff08920a54036898b00ae0e5c8ff92a7238a496c9d286bb0d72447a005c07d010a01fc0418f0706ca0a740ca88eb232e3cd2002c041010a01fc005800506f63c72002c00b010a01fc02080831e0e0a7c1b2810d1e46001448c83bb11e9002e368800a808b01fc041837b1e0901060558005010224ec4bd857d12b1002e0058005800a021403f8b97062a1f243f0889e801702040428083123225ec31688110ffe1e6c4288d8d28be29ec47a86a9066a251a002c0851282202449b4003834a0c6c05b800b017e020404280830b361bb400183ad00c6370496880050592070c7e481c503823d547f98563008211ec022820d1d2a1d5424c87351be242a20e1c6ed00c637046de842912f248e41a840058dda018c6e080051c0e4a32002c1c3010a01fc79a807f010a070c1b283ad00c64b4416382c31e260ab40e58f2300fe02142cd81a50446001477541cb9f1e0c046ec83950d5224ba0e1c0630dda3704703417fa5324bd49054063810a01fc04186d11b02018c69b83331a81018e6c08b530da202aca00810d055601d407093f08007021403f8083000636049a493e880070c6c00140418dda07044f387528007070c0bf80630446144c2b686ed0b3606942da8f430396071400184a109323b52001c47b28ce000c05f808500fe3bac0208e3c839715b42898f430dbe075c2558d9d00321bb42da81f3212605da0e1c17f00c615b437692d10a16070c2da81cb03e616620e5c6ed0ada16d41d38321039607342558d9d003205dc0fb90928397253c040807f01063b6c1b287690aee3b6477385f11dbe123477241c3a5a21bb4040807f0b5a072c0e18ee282ff1434031c8890ac60d3496887cd06721bb403f808306860d5c23c8063129e05fc48889411ac6361c931417f81061614494894512d21184351863b02fd0d5e1ab891b129a0204042807f0106358c3b8895d0fc23f021abc6ed0102021403f80831e92221c3b887e106ae24d47e0893686af1614452434386ae2334443834286af11e41a1c8c30b0a232219cc343067223fc1a9c3530ef2207c8a8435380fe020c6b1434d8dda2c2a1a1c081010a231c45e8f630f321fa47e088c8867301fc0418f630f2e10ec6b1889686370c6c45b856301210cce97a87f686633e946c0432d90fa020404289710b0e0cc43f4832d0afd0cc64c480850106203c316432d8a46255a18dc31b062e25c404080851f520c8e4c480851ba50c7e2b38090863725fc18bc56b01210c56042807f01062e5c6bb862c85fb173c357800e85f70f3c4e441a98352294a17bc6d115cd0bbe055898c852b041428a863513190a269f082de84bb2ff46738cdb0b2a30ba128c03311ce19920dac1b50065091e07680f11d4d091688e8a58840b47a41958a82840321940af404f8a7e013c6f741e3848248220dac24504862e8c8eb40db97fe14046148613237102461be8205048e1a4406d86ef0d9619ec8fd81b504a2078c048824704a206d406d86ef0d9619e433e867b0d9e47ec8d18a650c8610bc348844514d220646418bd6836b06d412886ef0d9e1854365867b0ab614520f1c6ef0d9e47ec1d58221040210220dac24704a210bc06d81e30dde1b3c36586790cfa19ec8fd91a3093606d41d5825c836b1a4414481b515690a2697290a5100109e62718514804f009c65d423d847a4b1a128c22d0545091e3778efe81b71bbc365867b0a6e094410281e30dde1b3c06d91fb048e185451f842f14da09e45674247848e036c56486ef0d9e036c30d901f04d21bbc10286910d9619dc33d80db156e153c90d88370b1645f42ad8a0884f30ca412c8bf684bb088420442518dde0ea43658677248210bc06d91fb14da2b546328ace848f1bbc365867b23f609e436742058dde1b2c349825114b1080668f8b03081d078e37786cb024a20920f0c68f07b906ee34084690a6d06265b289b30221059636a84070b69044649889af089e18c44f44047808e4912039ca9d0aaa06ea023c111008e01cc2c2816503122a4c21781e10d32381455641e189fa32720c4c111008e061e54984e515490596088804702ca14344d98a9d0aa63324148862f18a62c9c188946482cb011c088854d02ca2a4c1118aa516c6236c8458137067222540c482f104c201520b2c0471f1a01cc2c28645196901ce0398111008e1a54549842f1c0a2b0a039c54d0222011c0398a93154a236c845852d0a5e05941788afb00a9059634a86b310621c247768cd880e7011c088850d13662a742a98cbc808f01cc08881650d32154c359882922b6011c7258ca70a1a27f2023c5530b0e011c0c38ca6808f161c2c686990d6620ac92387fb0aa638148c28047082a0a3c0d686990d6620ac3fd918504aa0dd42a981e10a1a21645b641e18a9a1a64702842f0a7e1acc41587fb230a095429b852d0d1a20a456d83270b76456c31a842b1af6320421081e127262e320f0ce4f14f10596039854d02ca16ec4cd858d0b0e325c34a89311c0a1acc217882b105214dc29f868916fe42247278b230856307a039c6450222329c0b28553030e161c0398a22830f143464241659422161c65f41118222061c0b241bba78e2a720c3c18728da3e349aa83450d2a10bc70293ee83534d9453d41878b12160c2aa8551152e) (ReplayFast.packedGroup 6 0x3f3c67086a9015b0dec1b74035852a00d45298b61040e02b469540358dee0a5434882850f8e205c0d781cb151600d40dc9283199d0a16630803519a906be14a81af1515087e9b6882d052a1abc34686f3043e0a5c14c82850dfa27045bb81af16a10a6614a86af26da20ac379868d0f8e40bc5534297937628548448601205e26b210fc2950d5e1bcc368821f04db0e94920421f843e2cb44d6826d1645087e9b688310e120a5410f915113d5087e10f85cf26da20c43848c59037233440298cce852b2b0c18b82878c8a2b12142cae10dfe2e2a132d0eb1d6611fc8784247824a1efa11cca2124fd086613182610c66472c7bf89b4842301fc4e6420d835a2afa0ffd3610f163c5a0fcc0c3043107ce0fc83de83db23dc53d41d98c7a30ca0eac63d19dd07361dc884080830ae402041cb8ad601f20e2c1250891070e19589028373190ca2b41ab90da4db20c8c63d0321065e8d781fd07721d9205ec61d01790646405884f1baa3f3a0c6c69126ce478c684417f9386401c4f1401991de00647788f0e81d7099c07541758596019a0b7c0d7156e0edc88c40ada3de1ea204bc53d184a2bca03fc3290d36337c12a814904721d62029c6ab012e014c15683d10d5e01fc31880ad26da20ac3c2830f0b8a290412a8347024a26bc03fc0970b8a1aac520825500a60ab41e8830f00fe05bc0af407f9332094a029c0970da2171435583350d16014c5fa80b11285014e04b85c50d56290412a830f07a2014c03f815d02df1abc14b415d9352094a03fc053012e0c3c2e28a4104aa094c0af8aa680a701fc04b86d10b8a1aac19a868b148218c422783d10d5e014a056d25d052e1bca029c52d0da21aac986805304ca0a0c1ad80ad052e057a058c261111d02860218d0c812f0c3c2e2936d10561e145208255012e0d1c09289af26da20ac3c280b0812f01fc05083ad0b8a2904130830f26da20ac3c282550d5620c4384815d1286025c0b783ad0c6617140ba927505b63b8403a879d110105d67d184b30bc20baa04bc5c50d563f1c04b868a82df4db441887091249057649281d881430574729807f061e4db441587850b8a290412a815d089e485c5ca809708a600cc799844f0c62485c98680a10b8a17b429e8681084e4f9427c889b0a390576023807f061e4db441587850b8a290412a87b9229a0aa460b40978d120c9c467853c80ff0c3c2e2936d10561e142c080971f1a01fc058c2550f72244c12940979dea1b7c2e2844b0a3e01fc05886110d560cd4a2d8901104218147c694110eb9000e0018096821b000c937410b8006369a073c0030e2102fe00187ac8163184407380bf09f2171405840e78c22160426090f70c22160423d85c50b9e123c2438eb5289a2e448768477050e3c8205fc0bf0c2216042e286ab0c0a3524260848b090e46c4a268b91209611dc3d788611b2a2d0a05fc0bf0c7216aa05fc6111a92122c02390fa816f031c72d40b18d56353c1428602813343b496c90f2812b05d403a408b928612fc29c408583224332041ccd5181a318203dc20111f5016ea348a38809708447514035840e016a00ed337098500664778e45056640d200bc0ff21fa3e8c72d807b0032012c00e8017263643ec0b7849f0b4e31440e7912903e6482a00ecf5d1e42069488d81ab03da06747eb401780f6007427b8017239243ca00bc07b0032005c70e8fd6802f000c7d18f2100f6006c00b8e5b21da012c7ae8083200a03a420984f70992412401a810b010a43ec0ae849f1f32132c2a2809906921c640c686f521c637b400440858a9a11f441c880703fe27fa041c16f1902039a040c3010116237414c407f95d6052203ec6a928b9018e0558d508073049401c405b91560aea022cb7d13860254574400b848e02c477740038006002c35986950005002e005882b0fc601f2005c003010a020c6a9936c800b250c6f2400380060c6c44b400380060d4c4414003808a000c0408959010a00147e08948800b0114001805b12b2161c6b48a5280070014376805b0102021404180631022203c3cd87e900fa000c00585871b11002e18d8081010a020c48b895d1b1a4034482858d205e24da001c05b000a1bb4031880f0f9e20443cd800306620c6c040808300fe245c6c6800b120a24dc1d2847880ff016c031880f0fd21f7c04080850b0e15fc333883a80c7021404180630c5a01f6040808512d23f044a84063810a020c3f080630c5a25a44c085870589018e3f5879b000a1bb418d8081010618cc795891f1b1a3584485405b80060214041805b0fce1ffc316887680b7000c4358081010a3f0443440458006016c43b8003008a21aa02dc58b0102021402d81b90e961d3c3f08fa91e22238202dc31b122e247c022c0851011010634786d28017021403f858d09ad00161968003800625c41918003010202147e0895680070c6c001800502be001444b800b0082213444890031145010603f80830ee6358a005c081010622fc45e87d10d3e231a002c041000a163c03f80851e690016002807f0082020c2c78f0a800b00140bf858f0082020403f8ee2800b0104002804500163d1c06580df267210744d882ee808b010400283ad008a2c5c0ea808100fe058c76e4045800a010402d8395131601144b9405b90ca065c0208005001623f47a38063019a21743c3805b04d6)) (q (ReplayFast.packedGroup 6 0x4c347a283db001e0ddc5e4813d2406053c7ba82fb1a42006444240578106015c2228569126218d498680a3011e35ec640935522c614dc344842b014e04e409285070a1a030405a8377046d03062b4831f07b6072c36e8b9f0182078c13f40c186f61a240c1808124e2095437b8179071e2952041c057088a15a44988635261a028c0478d7b1902458c29b868908564d540538685024a0a0c4eb85070a1a020c85f80b59c4628840bf86fd0fae2a548f1874d24a606a2041c37705f6283202bc569088a24c48b185370d1210ac09280350d1a4db4415882d0f0a143468481a8800301cc43880010106018c02b80a796ca044202bc063000218c42b2805700e3248427a93a280af09a40318001089e020c4d7816b0aca48048c6826480031454035856500c601cc05385e10886178c02b808304d20f8c10c86f1045a375c6ad8ea5016a279c68d86590a3226d40829227048203040a991c900e2050c0ad8481000239e2053c08300e609540538b31024a063a053c0830435015e041807300c6115402b8b310435020e0318073014e020c03582190a29029e03583ab010601cc0318731044204dc0af90af12122e540d0408380c609a44d98e53089e04cc47e815f0106294c0f48a7a8107155425180778b0600d2039c063029240c44f783ee80c701ac0398077014e09a40318dd7244a031409280830192154c5f140c58aca1bc45d78b308107029c72090a7094501ce1488063814e01cc357806300ee099c30f80350b1e1fc4450906080c7018c04180a704d21554062911d14450316134855517e1018e0318083014e1a3450e936d1056236401a408380c625ac28a40638106018c11486f1075201dc9b6882b0f0a04340ba8651024a029c0628bfa82eb1b4403182290de20ea40eb82d100cd0436041806304520ea4086812503ae05d41fa8c02821b020c9b6882b0f0a018c03b80a71ee62eac062c0c525c5018e11486f1075218d481780631b8202ac58b92cd16a609ac970408380ee020c080c0350b0e4912041c0a713a24db4414915b0d2e1bc4817918313bd01de0538269048a154c5c14035852a00d4545405b83a60e2c16d403594a2016c01a8077147100d60c2805b01060eec35083290d2200d40c4810d02021bb4a3f81370a42083c48181fd0b7637341a24101835a0eec19481a50b36049c9b0820f25160d5408080f11fc249b413b410d830a016c04186a10652043401a41ada8fe4604343410d8b7251fc08694268313095c041ca6700b606141bd8ddb030a00d42c7856b157a2ac404190f91582153c8168268810751ec40c405b806a0614a13805b0312020c205844f0e6214520c4c035030a0624010d47f0d1215ac3768b63044600846de89e715e1062655f83bb006a04dc0c2942728fe15ac2278257127a034420189b881072fa402dc189035a06c402d803511fa06bc28a405b830a020c0c2837b165a163c591854f00b506c665e82a119b106b60c481ac835f102c0c241ad855a51ac0d683b914f106b60af80348313376c0c2c287158505761d58a5902be1bc43284121874e085c95d410d8a4210bc1ff4035821a2b1401a8ddb0242299a093c8f90f050486528812104ae366409083bb14a2213442a87850f5648b41f481b11339048614a8a8a821b00d4086936d105604841ba8255024e26ac13941278f0a1fec3058341024a19c486b8b3082430a5408685cf0d5e003c01a8565052a1a54086936d105604843fd88290d1a049c1958adb15164db42f38a18824f043401a8695035a4db44158121202633a412a815d0aca320419b812714f1057646586e70f95048608681ad11c600d42b28c8102ba09549478b8d0842048414f8b57052a2d8452c8047195d0576086843126d9048614a82fc821b00d40868b8b0aca062434a810d0d6620ac34689ab0f8d043601a86950242285435b8255021a1acc41588310f0a1f041a3812512b62cc4507805304d210bc2a99147142d048601a812102ba061472986e2830b05741ba825504c206140cdc58d04a5061601a89390aca022a0aec2950d1a06141ba825526da20ac41a882d0f0a1eac1a38ef902ba094c5028c42830b00d4094c5650311048614a86af001e08344af80350aca0484640833726da20d414a8c5b024e0ae46134127990200b400d893108560a7c1288e6b05e904861ba922904aa094a086c9bb0422083200fc01f037902b617886ad0eb100d655e80ad052a00d460489eb001a313a056cabd006a02b44dd8b57001a2dfa056c035157a267434882070b16073453c4035957a267401a8295213e2a2a01ac03514cd020e2058268806b00d44ce405b8ad643e201ac295043e00d4528869100b631844e08b0901060ec462f8691052a18f4909869f189d020e19a8295252a048462f828f18b618f48c5405b843e00d419a805b19aa2cb4354808324d649ec056408380b629441d88cd30d2218f437b87c7109a1baa002c0b10009016e5288691043e00d414a83350b16081c0d7805b1a7a0ec41df83bd24d64a540c0828f024225b4670863d0f8e45540db8083109a19a42df85c10252049c18981850219048619a9295053e49ac93d863317ea0e9436886a903360dbc15e89871bca1004090897480b7081c2c592b5052a016a0d7ca39040e162c3488335157e0b1442087df076249ac94a927b051e) (q (ReplayFast.packedGroup 6 0x1cc4077407380c601ac0548073148a28ac523830301722962039c0ef063201cc001807f00cd01cea10807280c701ac023809902b604440318a5500060572088c0a10432019a04cc06b008e0a4404c40a980d6011c0a780a9034a0a440888ac68153053c035804701321b441378067015208640aec06704aa011c3468a6b134207fc554414f80d6053c0ad815d01df03bc031415d87461b44571806702ba01fc46a898e80ff09540ae807f033626420aeca4d00fe298a0adc0470131053e0358047029e02665298099158d053e0a7815b2562018a0adc2290de20e8c27f806704aa337c3288a6e829f08a40ae40a9808e295444580a8822301ac0888291027b1914565411190b6267c054c0f70001026603f8a68808f1a34023936d105a380c01a406d8b0a00d2023c04726da20ac3fd806d00ce09548c28aac808f01b4266806d01521c1c1d68047223a0262054c707074a01ac19a936d105a02a40368aac81531a540c84099a6da20ac3c98785183629640cb8c4a80db01b4217815b08d501b6383813d074a1b440018635069601b40bf80ab029d01b609e830f26da20ac383809900da262c12a829d038a182a04cc707027a0e941a58bf5061e4db44158635013209543058125162214f4986852f015206d204cc7070c6a04f436883a506960cd45fa80030b9e1abc16f83c101520a7c44a81110a6e05a45ba82691bce05ac04c415b869604f438383a517ea0c3c9b6882b0ff618d4674825502b605d403682df078202a414f8895030e14dc2b2891c830f0e9431a82df01520f04036842f087e174c97285b705ba289c0c2c587006905d60ad830f069633a412a8707027a2fd4001936d106a1eac41587fb061605d40a7842f087e11442e992e50b6e061416e8ad4830b0cd41d28bf50da2373c1cf929503e20ec43ae83e7127e31ba0a7c635066a0e94368817f0582053a0bfc4e909e64cdc2d7908482eb18d41d286d10f0e0a7c1e480c10b5e041417740c1887e03020adc34b26da20ac9238707061e33a412a87fb233610bc31a813d1ac20cd41d28bf50da2000c13485cf0d5e056c27480a902ea0a7c44a8c9b0a6e05a4098816b0ade02661098617013105d619a8dcf278a07c40c986f282b718d425384df271e352a0a7cb45073e07c43ae853c827b06ac187936d10561e1409e87930e0e00e40a7936d10561fec2e9842f061e20a434a8e4e829f00d42c385bb134904f6187870726da20ac09e9245006a161c4c9413d8c6a0eb4055813d16221e24986802d085e4b8412a85d6827b02ac1d687fb0c6a0494305825525c200c4986842f23362a02088cd7b193504368b88adc81df000c399405595262a940c38054819345e4717927e8183114457940bf8a9e160c10440bd8c660e9419a8261053e508c6e7827e812f250c04b400597ea0cd43688004816b1f0c52f8a8f14924aac548408f8002015e02980bc80731ee49b28255007100ee9228c56803309a4001c50d00ae1114a138002800f0f640b7914506c5000e02b85670122469c296868914360064222813900063c04003842b136221ec7a0400787b2163c49690e08007015c50d8567234e14b434486850cf611140b380030d8e0b6436e8007168a10ac3d780e2800f111402b8567234e19ec00186c70db635ec1da8a1b02ce129427a852d05b2054c0b180910b1e1a1400c83d9179a07ec475828102260cf2001c0571436059c0a981630ace02442c791a70d0204942058019088a132c23d86130d82143c37b808f1af60ed424684af016a0ab46b083d9179a34ec0fd88eb05c20a6c01d80031cda0b444968f268007132c9388fdb1c924cdc003905b20ba413c7f6905509da000a003c007018100ee1ec8ec91d7a397450f8ec4800f03b4003803b0e1a1c3c05f87b1033e13b4951912481833ff47fa8e77203a03bc80440b580ae286ca1289b0811f163c31a82670106294c52c808f268e26fc7f6408f8f8604fc84f840c81070e3ca27813e80af1434a368083006a00642b49163024a015c3188635016a288471187d710761fa4979808f01920b5c0608a710d4a2caa064ca5313862d6480d8b8681831bf43fa883b05ae29c45a1832915b5023e6788b9b144a30bc8a78b3e80af458c092850d0106006402b80c1011e13549cc825e811f030400c805706961114a3691630272023c7a084a7010615a429b8521024a00d42c180c90af21f948f193248193015c01a80c1003201fc2568a648183015c8b1850d28da26f434684450272023c7a084a70ad214dc29091790069015e041946d0a1a00d400c805714a6270c5ac8b7316a9015e02b946d0a1a288422291630272023c7a084a70ad214dc2908125006a0cbc891857880af51b402b408f888a35ec1da85c90ad214dc290850d28da020c00c80b51c4600d42cf8a21118209743eb85bb0fd245d42bd823925ba0e0c0ec4083a8da143400c80830c62023c05ac34b008e2d4425140a391e633b2047ca210032167c04186310dbe00d4222856922c604e429b89311c4614843eb883b0fd2456c2bd818125ae2392041c035088a35ec0418a2100ae15a48b18139076a14dc57a85211e82129c2bc87e91c461f5a041c0190d2a0d2c34680470d6220b402b8b510df9015e2b480a6803311142b485370d1219ec8b1813912624d54053805704ce143c2838873266e) (ReplayFast.packedGroup 6 0xcec8eb824303e2067207bc7c3027e04b410740c18126187c82440bd83362a2404b83111f0900ee01d8e4b024100ee725803a813f1a440c4819b035e015a046c05300560152029c15f0057015c089808d0522027c02983b1006a065407b8001005625cc4c5859f013212c431e8db724922b7a015c113006a02f4291809f07a603dc000808d052206540c0802b0d1e341c0c98098817b03dc000809f076200d405e81f9030d027e0898035032a06040468291005603042918057013e0cd494a828f02ea08140c3409f811a0a4401a80c10a46015c31e80f700022a24294852b0ce619ac0d283bb0806423c04f80bf038e096c1e640c1811a0a440898035030200ac07b8001074e08941cc80230d120c9c19a859f0182015c34785bb0ffa1f9442791650275030681780c11b2508960468291022600d40ca8181005603dc000828f00ae16ec0ba9477101e1ffc3f4885122ca392c0c34175853a064a09dc63d02fe4b3c0c74121a8be0692089c08d21161a24046829100560e9c1cf829f0276029444a408d806a044c1d381210c6a02ac89486f3052621d40464121822603dc000823700ae18f4090888d02e9048602b80f7000216ec34791e5030e148c34f8185109a491c4118b5f28ed044e07b80010226030c02b41138302044c0ba857d00ad044e07b80010226160c34791768227044c2c181810242015a089c5830302044c0c3818526c64efa090c4b11f52452c0cf4113a25225ac379408d815604848948635074e02341128293051223ac060898c81ef00d407b805711fa0e9c31e80bf0c6602642c284b10d22380c3eb883b23c61fa43ef862922de19bc338828f22ca0d040c08255073a4ecc32040f7852223f47c68514808b045c02240a184a6095c3198e5704ba094c31980a127e20a4407b915304ae0ea42f084a102263e5c8e540f784ae094c31983a9186e03da12ec0d504a603dc12bc61d04a618cc0d883931c72472a129c0010522045c34790a3036d091e0d2809707fa0682062cdd7024a03149124045871e0112122cc3102ed08ee9bc8565043a08ec7268176847708746fc40618d1e018211cc21706f108de2c1858502e906b623d81ac835711ec0d541a988f606a2118c45b04d108b622e8268845311fc1344221890209a210fc48304d1086e23e82688433118413442178a9e09a2069c0dd01a502f62c28230816302c405e401d89e60072089c5c90475034e06981128423015c71189c4817f00d405f821100ad02fe02b80bf1c461f1c4268e4b0335084605f8001022e16140618188817f02fc02b8189033606ce01a81af896206ca05fc0bf035e1b8a05fca53017e00d2106c20d00ee053a106c291022d08262c4814e817f015c8f28189000609a405f819a840b16145a641859c96015a08bc18502d5010e81885c51ca6010c57d811705cd07fe4ca921283f744542a18f9e81df0cac19480ee83d30b6400c41d9831209640c541d7800602620eace1104d1016e0018269075a016c53d81a10a9e00d409b84e680b702ac1d681d503360ee484a80f520060c2c0fe884d0f26016a0eac3ad0bd500e63c287930071074e529815d03121a7c2c48d5c839705fc0b48191032e1624803810f824a043a0e2d067006900060008ad28147000405141bd80020762075c00101d501160008044837300041024141800205020a5c001029505160008144836f000456b40938002024a0dac001247906c60008cf2835f000447441ad8002155a0d5c0010ab906a6000855e834b00045f241a18002308a0cfc001198d066e0008b86832f00046084191800231a20c7c00117b9062e0008b20831300045be41878002327a0bfc001189905d60008cb082d700044d3416980022da20aec00116b1056e0008b54829f0004566414980022cea09ec001161d04460008c1c8203000458240ef80022ec205cc00113e902b600089e281530004541409980022aba04bc0011655023e0008aba80ff000457440738002270a035c00114b5019e0008a7080c70004509405780022b62029c39525e1011e32181d48033062c1344001808e01cc00c86330b5604ac77a80050001006601a805700a600643f8805280af011c029859b02be014c2cd821a8033155400c404780ce09a4031804700ae29f49b6882922b620c43848ab520062a3c02983770b45019e187804700ae29f49b6882b0f0a1ee412a882922b6000c0338ab520062a3a031c04700ae29f49b6882922b629ac8c38ab480af0c3c02b936d10561e1435b8255068e04940358993105a1a344d78ef914ed015e03f86af0006023a029c101012e015c031936d10561e144c7899f01320dd412a8341068e19c4092895b00a6266c13484571345026602b898f012e018c35786310006113c13492fb00a6266c2a982550c3a091c89a4097808e015c08089a080af015c039d36d10621c240238eed15a1015e09e829100ae23f404b83ad0c660524131826104aa1e349b6882b0f0a20b434686fd00e64a4204bc05711fa01fe0a48255012d015e031805300ae01fa04bd36d10561e14416868d006a40f470192910f7229da03fd36d10621c24416868d006a380c51a8a8703722aaa02bc0630d5e000c02b4073868e049404b406b8f720954056814880c701ac054806300e601fc5298a3b14d229ec18c83c305e61e545ce8aca80ff)))) (q (q (ReplayFast.packedGroup 6 0x205c01581bd0cb500ae00780bf0d221f1c4268042801f003400781690d222a2401d800d001e05a4348802b02fe000c000844f15260034544819100ee0752015c057001e00340d98a88801f00d4007809f001e00e40158585013100ae015881a8073025c03f818b0a461a44028400f801e00340468117007201fc6d28709036a198201cc00f23de1ea4046811700021cbc34880731a56081c0948a52801f00e4020800f0342057434f8691037a49fa007c00d077202f47b08691001d010601c8097020201fc3488f608073003400081170b0a00e404b818b0202052c03f869f25be1ba41958255269d00e608b85830b0a000401c8111136629ea01cc585022e0004007806304aa4b7c84c8186801f42640cd40018002003c02a80350072010404682110b0a07640888063031100e605f8065006a00e4000868f001a00140328055022e20ec3f08035008a016c1f5805680cb0eb40068005017e00d400780010d1e015c2dd80650b0a061c02d81110d3e148c0e1406580aa00043478db5025a456c03281a080b7015400783b902210156006800f00a705fc0608a88808b0ee40d04039801a001408b80010d1e1f1c01c884d008a014c98981a080730004347800d151202e48338196801f003c020402b8c7a015a007c06b012600ac001800100ae030c000808d001e1a3c01c81a114f6085c01a8d090faa151a01cc68f077200d412680971ad60522015c08d0056023c02a802b811a00340cb8001032200ac09e825900ee23da015c003001a204c04681971512003c01c87d30a8e00d2007c00d008200ac0078067012a028c00180390fde02a402d81911026167202dc041011a003c04a80a30c6a0004347805a81530104046800f012a028c31a80010d1e016c00680770321028e04a800100560104347808d001a003c1d681cb00ce03ac09640958082024e046800f011f04dc54982230aca49445d681ef2055019e020808d015101960de8ed680c71ee43c1915b00870ee49a8808e805700ac05f807e805701041568055008202340ae800d02d20ee40cd800100ca1a3c0158a5303a616242c180f5212a4d4400180f104060c34426822d0462039c9238147096e0252020c00d001e001408b80010d1e20ec8ad8043017e011405480410001014e369879b0dfa478c0d38840808b00340028063015a1a7c1dc81748087003400280010d1e2a2405c81c5032d00ae3479312801f003c006c00d011e00ac05f82910d2200ee02b81171e5900ae015803b001a010c35583d1022e03140dc806a808701ac08b800d018a019a015c291001b003401a80450056066c0cf81a50d221652015c045008600d4006859f0056294c0ad82170b0629ca015c02b001a00d40a780ef0d22148c2cf85830192015a022c043006a00ac53d81a10b0606f411c4043800600d4015800d008602fc3488057046e1f1c022884d09622024051404380ae08dc03586910da620ec022879b0fc212c48a58246805700ac029811700860004049934700ad010e0218053074600ec8188113100a26ba021c0530132010c348819b018306cc02b4043822e1f1c4268185011d003601d86ab001a047c1e8400d80860034035863100ae03ac34889c4801b010c00680030c6a099c060400d808603ac71186df013201ac0a780a9200e043c00640eb84120262060c377018103862b4852d112a2dd42ed4043806a0ddc021858f0132015c2588e0721e901468bd8056808700ec355800300a21714818844f00e221c40708043124e14b417683731bc61472070c377089e000c433918d21e243ac1148eb281433ac4874822921dd0146001861f00a20ddc075405192d600360b5808f029e00340544045830e063c1f8811080770e4c0b2803b0142011400181b7036204ca022c61d05c6145201dc1b1072605140db869d02ca00ec022800312b601446ce40458006046a01dc03b008a03820a0c52d0a6d01160a2800302ca095490b85df00ae05040628d5f02c23ecc33d8689006a026402289470ae505060db8145000604ce34e811b806a163c11b8e3324fd03860a28003036e015c2de80e1012e062c0e8803481c306dc02b85bd01c218ac9238817023619740b28057036e051422582b503ae370c82884d30e41046e02b8d47041a4552070c0e11df60abc78c941d047e166479e40e185660ac4822941d047e1664831403b828a05942258393036238dc07081410bd204cc01d40e18006485c07090d9047e0c94261811b03ad038600180e10986075c23b811a81c3000c07080cf01be355c85684771306046c79f82b1031505160b2861d03260fbc0a28bb7243217a20c9c61d02ca485c23a82e3028b06dc30e8643028a08f489c416584a6000471181b7011e053c1c88145121a075a0b0c56100061a040b28539098e05841fc41759b6e015a09dc77d1cc504b61dc86d3039a1e2c3cd865e812b374402b4075862e1b54353887f0da21a0430986c50a6e01d4211809512c101d633f86a7231201d4943933f0c1904866098241250101c60388514823f047c015c0bf00ae00ac31e86910077045c6c14005800a000402b803b066a18f4347802b022e20ec42f915b051e51d494a4005817e00ac3488117074a015c01d87c710760cd4002884d0fbe1afc0db403b817e00ac08b86910f8e213401d805680cf513c0334113805a) (q (ReplayFast.packedGroup 6 0x2ba026d25f021e1e44029402b805212840158029022e1b6c36e82df01e6012400181a5015d00ae01480030056045c36e923b005201e4026824300c5013608b86dd0db606946d94041966a028a015c04d005202b424d826b00561b6c36e828901e6000c03380ae805700a424d8b35013d00a607d802b002e043c094861b0c6600a40e3402b81f6021c059861b021e027c33d802b0ab60712015c0fb04260104059864f021e021c30d80d90efe178480f82df074a03140154087825202ca00ac01501ca0bfc081808701e206ac04f81e32501021e00a80e5010e0a2c182896f0036023407fc12b01fd039600a80e5020706bc0d98f6c81cb040c07a809f0dba1b6c05181a101ca0482081c0f5014606840824015820603d40d0809f01461b6c36e8015020b38b405f8016802b067c16d81af03660052081c2ff05d203c40d5809f0db61b746f5812081ff06c487240a183d607d40be40418082028207dc0f1023e02fc04f810f002d03e610d82212162485474c40e5815a005a042c017010a30847ea89c7019b04ac87f4085817e047a00bc515010a511c00b8b9f00363202063c0c700323202042c0850167082c10985150082113c30d90f304423ad2042c0f1013e1b6c038820b2402463487882211d6501f60fb81888097043c2da404180823abc10f90e68083086c1108eac805303ec0878129013e2c0c2648d66804704ac0ff401981fe006200ec207041202140254019808200c4014801b003a01dc08180cb0032075c10086db1cc5006600c81030196052c03e40198046186c00c40b1806200a400d807703ae08042888636803b0064011861b008205940588041019e032c2cc801d02be01f60538514803b043c0d140198032351405e8023019e033432b803108e6040c07280cb00fa03e428a810f034614540b580f503de062c02a828d003a20340a181db044213c473c8e5f1d22150c085407d964a00660118031003201043318511020a03e427180b30dba0a2403e8031003600a447380cb019a00b40ac8195054e0672059c0230062006433180cb019e040c28885970052041400d804111ce11cc0168147016605940a6819d1d2e3b348a08221028501060118041019e033432b8169006211cc065802d00fa0534146814f0b2e06c40b740418206032c0a585150046186c22780cf0c6200c499c8040810b08a4042414f8196040c0a5c10f1cc5008e0118283003600c401488ed0306008c1418031019e00a4016801b130a053c067932a8047033c01891c9040a040c06580230a660912011c20502ca00e40d88165005200b400d8985019600c4692814b05fe0e84011875c8413086c10f8e9e840f3a748628221218d0816014802d0036261407880cf019a00c40b28b37049619540a7402b836200aa101c533002507e62f08a7e83e714040f8c1070b260502021c043247d07be02181f2803f010c00f41df80862a3207bc04301ed01d60218640800301d400040b5808602d2086c043021900860108000800f010c00341d980862e020ebc1df0001075676980008097012c000407d80fa00020e9c0430b990216042800081b7036c00041d180860bda0e6c043160d072e1518000838f09f400041c5808608ca037c04300dd070e0218ea0837b010c4b9410980860422068c0d1000106e60218af68027000402180128307060c00041b7808614220dac04313f106ce0218a028363010c49641af80864eda0d5c2a50001069e0219210834b28a400041a1939e00020cfc0430f19066e0218748832f010c35a419580862cf20c9c2e5000106460218736831f0c1c000418b9b9200020c4d0930001061e0218aec830b010c696417f80861f0a0bac04312f905ae8ee800082d3010c169416580862c620b0c32100010576a3f800082b714c40004159808636c20a7d0cb0001052e99480008293010c9cf4147a37600020a2cdbd000104f60218d908267010c67f412d8f6e0002094d1d30001047e8d880008237010c1d741178d9e0002089c6c7000104463608000821f1bb400041018d7a000207ac6a9000103c6353800081df159c00040eb8086297a073c04313e103860218a8e8193010c44c40c580860f62061c043045d030602183de817f184c00040bd80860c7205cc043152102b630a800081531b1400040a38d9a000204fc6cb00010266361800080d3010c034409786f6000204acaa70105024e20580008123010c544408fa3521c5c0d540458002158c17291d3164a0112046c03100ed01fe12789fb05a901de473829f252901ce82f8e890442415a036c56b000101ae2b1800080cf509c0004065a4323c22031c0e12119016e5278879044d015689c80552285015e00085630c36056417291392286059c02ac2211d9d014e184800080a300042b58b31008b058c0024043862e0002020d3a70a2900ee2a18ab6807300e401d8eb9043e442201dc21b04523aea01cd1051d6e0884881402b9d56437c110821f21ba486486d401f863a035c2e690c0801f00040488f7713b50036000840b0a29001600086ed1e3e398a000c00f017e1a4400680050002173c02b802b099623f41738117024a1f1c31e838f1af211b480391e9102e213432e8235032e02b43368db707ca007a015c00d00a600ac01c806d030d00e602b8035035e0262015c00f017e1a4400680050f8e) (ReplayFast.packedGroup 6 0x125c243918f000d015e02980130a72003c022801f0d12000c2258001092e121c8c7815b03261b7400a8fd5032a001a029c001072500260b8800880a3070c004404d82e60022024d1610011011e0a98008808b055c004404382ce0022020c16d001100fe08880088077040400440258152002200ec0990011004e0b180088003002400980bf02220004012800f003a37040e64025802602fc28a801d8012004c05f876b02c60514598877f0039004e004817101e2044c00786dd0db6067c0098d450115004e00f80f10226003c00a8009004a058c29f85391666004c0018ab8804b003c07881130dba1b6c0cf80250366052461f80d2804b03c408986dd001e1b6c0cf801f004a005494e808a804b00240b1800f01e2044c36e86db033e055c01281c1014a048c0559429021e07f4302860901c6140c4aa9281073a00d412a853901a200ec0f08274807744f40f68a52804b03c408986dd001e1b6c0cf801f05b60bfc61f80e2803f025c004401d80264de2007c009012e02f4036802500520444007803b003e14dc033853f0d12058c0b38139003a21cc0ef80510b6a398c09d8039007e1b7c28281b0807f302c274401f803e3f9c01f401f805200fc42585c7001e007c002c06d0009007e0048029007e177404b803b031e007c8ae80b8803f0024007806d02ae08740fe8029007e025c01d884b0b8e007c31383111459007e1dd85ad1a2e030400f403f8012003c0148111004a01b404b861b007e04fc0bf923700424854093805b245a04949bc823b1cc608ac04d8202807f01b400780270052212c217803b004a00fc0e981df036e008490a868f0bb21fb4397842f0bb21fec40b87f922b6211c8c487a30cb6192432380411dee3a14829905909a208c425c87c526022be2020c69f0082017c1108ef320aa04cc03e86e91fd63dec1f281dd057d010674085431d0e01f4728403f801200ec007806d017a40fc81d822102e639fa01dce31001200a4007806d012e108c0e881010a6e1a245f9400f8052003c015c00900da126c138400f8126099c0148003004a01b405e802b03be48dc81f8e7f03521f74389849700ce003c81c80bb1fd100ae00480210052000c04980bf012e125c598812522ba00fc02d4029801201b405e803b0052043c0c9816102c6054c70081f322ba2adc01590cd21a6150c7c8403fa34a020a01dc009012e01b4014819302d601140b3867b01e2099c29b8065085e0e4c02b8073008e04fc632894a8053009401482e3001900a62c78267246e4182012c009012e166c012803b007e099c014858f01ee4182014c009004a00a408d803b007e000c088861b00021b8459c800900da025c29f8035024a160c041805a807f01b4053403b8b36003401480250012166c036809700b61a440208125006a14fc2c18d09085e1f1c8f187a5007604fc206810902fe0ecc5b883ec807701848f54029804a00a401d8093007e049402d80418012166c04b8094807f00a42cd8025007600fc70b800900da14e429786890cf614fc04b8c31033a030c0bb849b02261b740ac403f801201b429c803b0a7e00940148953006a160c049859b012e032c03c8c3102ee07f400981e101ee05e405a935714d500ee014859b0a2900a6012859b00da000c0148089190200b4900819c80530024017800300da00942cd8097005214dc29f8689284a48044c686df02b100be001806d018d00a600480350b06113c133842f004a166c04b80bd0b1e03dc8e181b7208100962cd815f001200a42cd802500da163c09b8067012e061c062802f02ae38c400f402f999a073a014c00900da359409b8067012e37740148653042a40aa014c59b02bd0096004806d1aca00d43448521012e02f401483110b36163c2c1928b1bee192c5328f611bfe06040128a5c805300242cd806d1aca00d42c78583026e025c05e8091005201bc06480eb0d22063449580e101a202e2014c09121a2085c049826702fe4102011c643056d00260368008802f0e940ac40158dba1b6c17f812105f24ef403a4009801200540878129013e125c33d9238802b00240018084802313d40f84009802e004400480bd01f600540118029043200ae51f8311017100a600481d2804703e485b401581f6084c87840118b5a072a004c0090022000c00481a1010900460d080168013002400880fb072603fa004c0110012377401483a528660e6c19d8062802300246ee80110336059408e80c501020e7a004c011005203ec00483b10336059406283a500d22f7c050817d116605ec00a8043037e0724097813505b60b5412886330f6500560878129205e088c0568fb103c20b54011825524ca237c8d24009801203ec1c9400981f600240f884f5001303ec06684f7002a03ec0148009074a50cc008802b021e027c33e929507360a7444e81e702f900ae07d8011019a46d40be4011805203ec00a802b035e06cc0ba80fd037a22d40248011005e002494a867d0676027c05181b9015a48c2017c02b005206cc07d859309260102004c00903623e5402e90dd0076437a008c049005603f40d981af116a06f407d81750616005400482ad02a237740aa814d039e027401781990322041c850900121ca01747ac8f1b0022039c074803f16f62112024c029000600a401580fd009206cc0c282cd059e013470981450a1a))) (q (ReplayFast.packedGroup 5 0x5da000c019001a0054007861b205e0004002801d801e003400a902f0a29006600686d1002a09b4007401180da010c027853f0032396a006c01f0362003400080110b3603140368041002614fc0038065007d0036008938d001a004406281b101de166c8899009003a3af40769117092e14fc8838047007a014c047401d81de00542508499166a044a006c06d002a003408980f100ca00442cd80c50b1e445c0cb81d9042e44c2006c0110b3600340268177240230c2006c01d0022166c13c801523120744370803b067e14cc006844f02ba046c013877f00b200ec0fc81a705aa1f2c1278032801b00340f2401d807600442cd80c50a6e14fc34086890086163c00e8197042e3b24893822917e644ba00ecbf3007100460d880c500420074008800100d601943b591130082008c75e401d80420314008806b009600d400e802f1ae6011475f91150442443201ac06b0096064c29f85391c9a4854028401180222aca010c015025a031400880351566144c07784970a7e011c3b084a1091a000c0098df90042398c2fa8faf01ba06bc4e3805b035a015c3ed8f671ee23e6c7c381191f41016e792899a80af06b43ec87dd25361c4c1fd8e69009617d47dc80bb1fb100d60778015022619ec24a8537008e004c24c91151f3e3afc80581ad01da07743ec808f25363d32008c0c5002a004401a80ef00a6011c29f8539092e056a029c00301de014c2468c2101ad014e0778015022619ec29b848700ad00d6062805300da0054089867b01e214e4032803480af07ec8864053818a009401d80530a6e14fc340868917e600ba029c0111c620094062804d007f163c75e9113004708848854011818a01ac008804b003a008c01f80450a723934815404580d6031400a89e7037600ec24b853300b20cfc0fc8021009204c40358015000a003c2e3810d1cc633040d7807e807f01ac0c98035a21a011c0fd402380d60314008804b003a005429f8537006a398c06e803f005e143421489c7024a008402d8691018a008c4c985872625008e803827b0b0a15d40119110807f01ac29f8015025a00be0218038803b01ac00a8e310282036a008c06b000216b458f801101ad00560078015003a00bc00380130a7d00be00a8003021e00bc709802f002a1b6c36e819f00c6000c0878daf051100be00a86db0dba067c03180310036000c00f801d019e037c0cd81b300ee0a245d692a5015d005636d86dd003e003c0cf803f021e007402681a70a2a01c45928045126200bc00a82890a3a139427c860703d101160368c80800f004c29c800f089a14bc21e844b021a00cc02b8053003e0a7c12480450002) (q (ReplayFast.packedGroup 3 0x1ac00385371c62012c095805512de04f40a1880d0442397c1a7854314c9003e0068015036a35840074003803a001c0778537087a0054000811301ea14e421b800d0006035406f819b00f61d8c00080ef002a044c07a80df0cfa004c0064003802203bc00a8001022619f407a8003001a385c009c017001d004600380ef0a6e10f400a8001022603d429c84370006024c0068089022a00cc70b851b033a05940584009800e00240098538800f000400a867b000b01b40894001804a00040158043002202dc29f4001804a006400f800d0002003c0868063003600b4018833b011a0a7c1288e6b06ce067409b8067000e) (ReplayFast.packedGroup 2 0x2a000400180f10009000e00080030326002403580070a6e05ac07a8437002a00340ea804300320124007843d005204348fc839300ee01a4005812b0002064c023806b000e14dc71891391d9e3ed479f91430a8600dc047400f8006003c0008193008605ac07a80470012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37418 : (runProg 6 (evenMask 217) (s37418,get4 s37418 0) p37418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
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
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h47 h52 h54 h56 h63 h64 h76 h84 h90 h104 h106 h107 h109 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R Z7444 u28 28),(R u1 Z3 1)⟩,⟨Z762,(R Z5003 u107 107),Z762,Z762⟩,⟨Z1650,(R Z5504 u117 117),Z1650,Z1650⟩,⟨Z2658,(R Z6548 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4122 u20 20) u84 84),(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z956,(R (R (R Z5111 u20 20) u84 84) u117 117),Z956,Z956⟩,⟨Z1827,(R Z5678 u107 107),Z1827,Z1827⟩,⟨(R u121 Z2959 121),Z6799,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4376,(R (R Z7768 u28 28) u52 52),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z5223,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z5942 u47 47),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3324,Z6965,Z3324,Z3324⟩⟩,⟨⟨Z599,(R Z4679 u117 117),Z599,Z599⟩,⟨Z1447,(R (R Z5383 u90 90) u107 107),Z1447,Z1447⟩,⟨(R (R Z2321 u47 47) u61 61),Z6244,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3550,Z7216,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,Z7490,(R u65 Z25 65)⟩,⟨(R u76 Z796 76),Z5040,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1695 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,(R Z6641 u47 47),Z2731,Z2731⟩⟩,⟨⟨Z288,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7643 u28 28),Z288⟩,⟨Z1060,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1060,Z1060⟩,⟨(R u104 Z1863 104),(R Z5725 u109 109),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6833,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,Z7802,(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),Z5266,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨Z3378,(R (R Z6999 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4915 u20 20) u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1499,Z5419,Z1499,Z1499⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z6308,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3613,Z7264,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R Z7519 u47 47),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z5599 u107 107),Z1744,Z1744⟩,⟨(R u56 Z2829 56),Z6731,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4208,(R Z7702 u47 47),(R u7 Z314 7)⟩,⟨Z1105,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1105,Z1105⟩,⟨(R Z1919 u109 109),(R Z5796 u107 107),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3115,(R Z6860 u47 47),Z3115,Z3115⟩⟩,⟨⟨(R Z515 u12 12),(R Z4539 u117 117),(R (R Z7849 u47 47) u52 52),(R Z515 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5303 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2191,Z6080,Z2191,Z2191⟩,⟨Z3430,(R Z7050 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z680,(R (R Z4948 u90 90) u117 117),Z680,Z680⟩,⟨Z1564,(R Z5439 u117 117),Z1564,Z1564⟩,⟨(R u57 Z2525 57),(R Z6392 u47 47),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3656,Z7313,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u90 90),(R (R Z7564 u47 47) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R (R Z5090 u20 20) u84 84),Z897,Z897⟩,⟨Z1773,(R Z5630 u109 109),Z1773,Z1773⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z6765,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4283 u90 90) u109 109),(R (R Z7738 u28 28) u47 47),(R u71 Z332 71)⟩,⟨Z1129,(R (R Z5200 u90 90) u109 109),Z1129,Z1129⟩,⟨Z1957,(R (R Z5833 u109 109) u117 117),Z1957,Z1957⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6926,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4630 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1375,(R (R Z5344 u90 90) u109 109),Z1375,Z1375⟩,⟨(R u106 Z2279 106),Z6172,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3501,(R Z7155 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R Z4975 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R Z5474 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2602,Z6460,Z2602,Z2602⟩,⟨Z3733,(R Z7381 u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R Z7458 u47 47),(R u1 Z7 1)⟩,⟨Z778,Z5007,Z778,Z778⟩,⟨Z1655,(R Z5513 u109 109),Z1655,Z1655⟩,⟨Z2663,Z6576,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7605,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1847,Z5687,Z1847,Z1847⟩,⟨(R u121 Z2963 121),(R Z6804 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4405 u117 117),Z7778,(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R Z5239 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2058 104),Z5964,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3335,Z6978,Z3335,Z3335⟩⟩,⟨⟨Z615,(R Z4715 u117 117),Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5390 u90 90) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 Z2362 62),(R Z6256 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3568,Z7240,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R Z7502 u28 28),(R u65 Z29 65)⟩,⟨Z800,(R Z5052 u117 117),Z800,Z800⟩,⟨(R u65 Z1703 65),(R Z5561 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6661 u47 47),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z292,(R (R Z4162 u20 20) u84 84),Z7661,Z292⟩,⟨(R Z1074 u117 117),(R (R Z5142 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1873,(R Z5730 u109 109),Z1873,Z1873⟩,⟨(R u121 Z3048 121),Z6838,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z457,(R Z4483 u109 109),(R Z7813 u52 52),Z457⟩,⟨(R u57 Z1239 57),(R (R Z5281 u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z6028,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3386,(R Z7007 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z654,Z4922,Z654,Z654⟩,⟨(R u126 Z1541 126),Z5424,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2487,Z6324,Z2487,Z2487⟩,⟨Z3617,Z7274,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R (R Z7529 u28 28) u52 52),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,Z5603,Z1751,Z1751⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6738 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4223 u109 109),Z7714,(R u71 Z319 71)⟩,⟨Z1112,(R (R Z5173 u20 20) u84 84),Z1112,Z1112⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5803 u107 107) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z3119 u122 122),(R Z6878 u47 47),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4595 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R Z5316 u90 90),Z1341,Z1341⟩,⟨(R Z2212 u47 47),Z6100,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3446,(R Z7065 u47 47),Z3446,Z3446⟩⟩,⟨⟨Z689,Z4954,Z689,Z689⟩,⟨Z1580,(R Z5446 u109 109),Z1580,Z1580⟩,⟨(R u121 Z2542 121),Z6408,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3671,Z7337,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4087 u107 107),(R Z7578 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),(R (R Z5095 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1791,Z5636,Z1791,Z1791⟩,⟨(R u57 Z2939 57),Z6770,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4308 u90 90),(R Z7744 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5206 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),(R Z5843 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6936 u28 28),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4635 u109 109) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1386,(R Z5350 u90 90),Z1386,Z1386⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6188,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3519,Z7181,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R Z4982 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5482 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u122 122),(R Z6484 u47 47),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3739,Z7400,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3809,Z7470,(R u1 Z17 1)⟩,⟨(R Z783 u12 12),(R (R Z5025 u107 107) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1659,Z5519,Z1659,Z1659⟩,⟨Z2695,(R Z6592 u47 47),Z2695,Z2695⟩⟩,⟨⟨Z265,(R (R Z4135 u20 20) u84 84),(R Z7616 u52 52),Z265⟩,⟨Z1032,(R (R Z5122 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1853,Z5696,Z1853,Z1853⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6816 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z410,Z4427,Z7786,Z410⟩,⟨(R u56 Z1197 56),(R Z5249 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u104 Z2071 104),Z5980,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3353,Z6985,Z3353,Z3353⟩⟩,⟨⟨Z623,(R (R Z4906 u20 20) u84 84),Z623,Z623⟩,⟨Z1476,(R (R Z5395 u90 90) u109 109),Z1476,Z1476⟩,⟨(R (R Z2449 u107 107) u109 109),Z6272,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3589,(R Z7246 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,Z7508,(R u65 Z33 65)⟩,⟨Z811,(R (R Z5060 u20 20) u84 84),Z811,Z811⟩,⟨Z1724,(R Z5577 u117 117),Z1724,Z1724⟩,⟨(R u126 Z2815 126),(R (R Z6704 u47 47) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7689 u28 28),Z296⟩,⟨Z1079,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1079,Z1079⟩,⟨Z1879,Z5736,Z1879,Z1879⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6844 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4506,(R Z7828 u52 52),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u57 Z1253 57),(R Z5287 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2164 106),Z6044,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3412,(R Z7020 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z665,Z4935,Z665,Z665⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨(R u104 Z2498 104),Z6348,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3633,(R Z7288 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,Z7545,(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1756 106),(R Z5618 u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6750,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4240 u117 117),(R Z7727 u47 47),(R u71 Z324 71)⟩,⟨Z1119,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1119,Z1119⟩,⟨Z1933,(R Z5818 u109 109),Z1933,Z1933⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4607 u107 107) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1360,(R Z5321 u90 90),Z1360,Z1360⟩,⟨Z2248,Z6120,Z2248,Z2248⟩,⟨Z3469,Z7096,Z3469,Z3469⟩⟩,⟨⟨(R Z701 u110 110),Z4960,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1585,Z5452,Z1585,Z1585⟩,⟨Z2570,Z6424,Z2570,Z2570⟩,⟨Z3716,(R Z7355 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4100,(R Z7586 u52 52),(R (R Z162 u12 12) u20 20)⟩,⟨Z917,(R (R Z5100 u20 20) u84 84),Z917,Z917⟩,⟨(R Z1813 u107 107),(R Z5648 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2946 57),(R Z6776 u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4337 u109 109),(R (R Z7751 u28 28) u47 47),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5213 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5858 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),(R Z6949 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4643 u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1391,(R (R Z5359 u90 90) u117 117),Z1391,Z1391⟩,⟨(R u76 Z2287 76),Z6204,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3527,Z7193,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z745 71),Z4986,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,Z5488,Z1634,Z1634⟩,⟨Z2632,Z6500,Z2632,Z2632⟩,⟨Z3760,Z7419,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R Z7484 u52 52),(R u65 Z21 65)⟩,⟨Z788,(R (R Z5032 u109 109) u117 117),Z788,Z788⟩,⟨(R u1 Z1675 1),Z5536,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6620 u47 47),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z269,(R (R Z4140 u20 20) u84 84),(R Z7633 u28 28),Z269⟩,⟨Z1049,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1049,Z1049⟩,⟨(R u104 Z1857 104),(R Z5718 u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3021 57),(R Z6829 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4443,(R Z7796 u52 52),(R u65 Z422 65)⟩,⟨Z1222,(R Z5259 u107 107),Z1222,Z1222⟩,⟨(R (R u104 Z2079 104) u120 120),Z5996,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3372,Z6991,Z3372,Z3372⟩⟩,⟨⟨Z637,(R (R Z4910 u20 20) u84 84),Z637,Z637⟩,⟨Z1495,(R (R Z5404 u90 90) u117 117),Z1495,Z1495⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6292,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3595,(R (R Z7255 u28 28) u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7514,(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1736 u42 42),Z5591,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2825,(R Z6712 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4184 u20 20) u84 84),(R (R Z7694 u28 28) u47 47),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1894,(R Z5748 u117 117),Z1894,Z1894⟩,⟨Z3103,Z6849,Z3103,Z3103⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4524 u109 109),(R Z7832 u52 52),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u121 Z1277 121),(R Z5294 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6060,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3424,(R Z7031 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R Z676 u30 30),(R Z4941 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u63 Z1557 63),(R Z5435 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2509 57),(R Z6364 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7298,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4050 u20 20) u84 84),Z7553,(R u65 Z70 65)⟩,⟨Z882,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z882,Z882⟩,⟨Z1765,(R Z5625 u109 109),Z1765,Z1765⟩,⟨(R (R Z2877 u117 117) u127 127),Z6757,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4258 u90 90),(R Z7732 u52 52),(R u71 Z328 71)⟩,⟨Z1125,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1125,Z1125⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z5824 u109 109) u117 117),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u126 Z3199 126),Z6919,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4623 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1369,(R Z5338 u90 90),Z1369,Z1369⟩,⟨(R (R Z2264 u12 12) u42 42),Z6144,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3489,(R Z7128 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z705,Z4967,Z705,Z705⟩,⟨(R Z1601 u127 127),Z5459,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6444 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3725,Z7362,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4108 u117 117),(R Z7590 u28 28),(R u76 Z185 76)⟩,⟨(R Z941 u20 20),(R (R (R Z5107 u20 20) u84 84) u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1817 u107 107),Z5658,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2955 121),(R Z6791 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4356 u117 117),(R (R Z7763 u28 28) u47 47),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1161 71),Z5217,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5898,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3319,(R Z6957 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z595 76),(R Z4658 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1427,(R Z5366 u90 90),Z1427,Z1427⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6228 u52 52),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3534,Z7204,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R Z4994 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,Z5494,Z1640,Z1640⟩,⟨Z2646,(R Z6524 u47 47),Z2646,Z2646⟩,⟨Z3775,Z7437,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R Z7449 u28 28),(R u1 Z4 1)⟩,⟨Z768,(R Z5004 u109 109),Z768,Z768⟩,⟨Z1652,Z5509,Z1652,Z1652⟩,⟨Z2660,(R (R Z6560 u28 28) u47 47),Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4123 u20 20) u84 84),(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R (R Z5113 u20 20) u84 84),Z958,Z958⟩,⟨Z1833,(R Z5681 u109 109),Z1833,Z1833⟩,⟨(R u121 Z2960 121),Z6800,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4386 u107 107),Z7769,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1171 71),(R Z5231 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z5950,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3325,Z6967,Z3325,Z3325⟩⟩,⟨⟨Z605,(R Z4695 u117 117),Z605,Z605⟩,⟨Z1459,(R (R Z5384 u90 90) u107 107),Z1459,Z1459⟩,⟨(R u62 Z2351 62),Z6245,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R Z7491 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z797 76),(R Z5043 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1698 65),(R Z5557 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2732,(R Z6644 u47 47),Z2732,Z2732⟩⟩,⟨⟨Z289,(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7646 u28 28),Z289⟩,⟨Z1070,(R (R Z5136 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1864,(R Z5726 u109 109),Z1864,Z1864⟩,⟨(R u57 Z3032 57),Z6835,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4472,Z7804,Z436⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5277 u107 107) u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),(R Z6017 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4916 u20 20) u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u126 Z1530 126),Z5420,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z6312 u28 28),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3614,Z7265,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R Z7520 u52 52),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R Z5071 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),(R Z5600 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6732,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4211,(R Z7703 u52 52),(R u7 Z316 7)⟩,⟨Z1106,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1106,Z1106⟩,⟨(R Z1920 u117 117),(R Z5797 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3116,(R Z6861 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4590 u107 107) u109 109),(R Z7851 u52 52),(R Z517 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5308 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2198,(R Z6089 u47 47),Z2198,Z2198⟩,⟨Z3441,(R Z7058 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z681,(R Z4950 u90 90),Z681,Z681⟩,⟨(R u63 Z1566 63),Z5441,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2530,Z6397,Z2530,Z2530⟩,⟨Z3663,(R Z7322 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,(R Z7565 u47 47),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R (R Z5091 u20 20) u84 84),Z909,Z909⟩,⟨Z1787,Z5632,Z1787,Z1787⟩,⟨(R u57 Z2933 57),Z6767,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4284 u90 90) u109 109),(R (R Z7739 u28 28) u52 52),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5201 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1962 104),Z5838,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z3229 63),(R Z6929 u47 47),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4631 u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1376,(R Z5345 u90 90),Z1376,Z1376⟩,⟨(R u106 Z2280 106),Z6176,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3503,(R Z7167 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z4977,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z5475 u107 107),Z1606,Z1606⟩,⟨Z2605,Z6464,Z2605,Z2605⟩,⟨Z3735,(R Z7392 u47 47),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R Z7459 u52 52),(R u1 Z12 1)⟩,⟨(R Z779 u12 12),(R Z5008 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1656,Z5515,Z1656,Z1656⟩,⟨Z2664,Z6580,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7608,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1849 104),(R Z5689 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6806,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4407 u117 117),(R Z7779 u47 47),(R u1 Z392 1)⟩,⟨Z1182,Z5240,Z1182,Z1182⟩,⟨(R u104 Z2061 104),Z5968,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3341,(R Z6979 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z618,(R Z4716 u117 117),Z618,Z618⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5391 u90 90) u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 Z2364 62),Z6260,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3570,Z7241,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7503,(R u65 Z30 65)⟩,⟨(R u76 Z802 76),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1704 65),(R (R Z5562 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6664 u47 47),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R (R Z4166 u20 20) u84 84),Z7663,Z293⟩,⟨(R Z1075 u117 117),(R (R Z5143 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1874,Z5732,Z1874,Z1874⟩,⟨(R u121 Z3059 121),(R Z6839 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4484 u109 109),(R Z7817 u52 52),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5283 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z6032,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3388,Z7009,Z3388,Z3388⟩⟩,⟨⟨Z657,Z4926,Z657,Z657⟩,⟨(R u126 Z1542 126),Z5425,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u104 Z2488 104),Z6328,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3619,(R Z7275 u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z7532,(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1752 106),(R Z5604 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2836 63),Z6744,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4224 u109 109),(R Z7715 u47 47),(R u71 Z320 71)⟩,⟨Z1114,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1114,Z1114⟩,⟨Z1924,(R Z5805 u107 107),Z1924,Z1924⟩,⟨(R Z3120 u122 122),(R Z6879 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4596 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1353,(R (R Z5318 u90 90) u107 107),Z1353,Z1353⟩,⟨(R Z2215 u47 47),Z6104,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3451,(R Z7072 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z692,Z4955,Z692,Z692⟩,⟨Z1581,Z5447,Z1581,Z1581⟩,⟨(R u121 Z2547 121),(R Z6412 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,Z7346,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4091 u109 109),Z7580,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5096 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1792,Z5638,Z1792,Z1792⟩,⟨(R u57 Z2940 57),Z6772,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4322,(R (R Z7745 u28 28) u47 47),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5208,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z5845,Z1977,Z1977⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6940,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4636 u109 109) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1388,(R (R Z5354 u90 90) u107 107),Z1388,Z1388⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6192,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3521,Z7184,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),(R Z4983 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5483 u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2611 u122 122),(R Z6488 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3741,Z7404,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R Z7471 u47 47),(R u1 Z18 1)⟩,⟨(R Z784 u12 12),(R Z5027 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1663 1),Z5530,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,(R Z6596 u52 52),Z2700,Z2700⟩⟩,⟨⟨Z266,(R (R Z4136 u20 20) u84 84),(R Z7627 u47 47),Z266⟩,⟨Z1044,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1044,Z1044⟩,⟨Z1854,(R Z5698 u117 117),Z1854,Z1854⟩,⟨Z3018,Z6818,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4434 u107 107),(R Z7791 u47 47),(R u65 Z415 65)⟩,⟨(R u56 Z1202 56),(R Z5250 u109 109),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u104 Z2074 104),Z5984,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3355,Z6986,Z3355,Z3355⟩⟩,⟨⟨Z625,(R (R Z4907 u20 20) u84 84),Z625,Z625⟩,⟨Z1481,(R Z5397 u90 90),Z1481,Z1481⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6281 u47 47),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3591,Z7247,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R Z7510 u52 52),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R Z5061 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1733 u42 42),(R Z5582 u117 117),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u126 Z2816 126),(R Z6705 u47 47),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7690 u28 28),Z297⟩,⟨Z1082,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1082,Z1082⟩,⟨Z1885,Z5738,Z1885,Z1885⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6845 u28 28) u47 47),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4518 u107 107),Z7829,(R u106 Z473 106)⟩,⟨(R u57 Z1254 57),(R (R Z5288 u109 109) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2171 106),Z6048,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3413,Z7023,Z3413,Z3413⟩⟩,⟨⟨Z667,(R Z4937 u90 90),Z667,Z667⟩,⟨Z1554,Z5431,Z1554,Z1554⟩,⟨(R u104 Z2500 104),Z6352,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3635,(R (R Z7290 u47 47) u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,Z7548,(R u65 Z67 65)⟩,⟨Z859,(R (R (R Z5081 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨Z1757,(R Z5619 u107 107),Z1757,Z1757⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6751,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R Z7728 u52 52),(R u71 Z325 71)⟩,⟨Z1121,(R (R Z5181 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1942,(R (R Z5819 u109 109) u117 117),Z1942,Z1942⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R Z6898 u47 47),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4608 u107 107) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1363 u28 28),(R (R Z5323 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z6124,Z2250,Z2250⟩,⟨Z3470,(R Z7097 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z702 u110 110),Z4961,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1590,(R Z5456 u109 109),Z1590,Z1590⟩,⟨(R (R Z2581 u52 52) u54 54),Z6428,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3718,(R Z7358 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4104,Z7587,(R Z163 u12 12)⟩,⟨Z935,(R (R Z5102 u20 20) u84 84),Z935,Z935⟩,⟨Z1814,(R Z5654 u107 107),Z1814,Z1814⟩,⟨(R u57 Z2947 57),(R Z6777 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4340 u109 109),(R (R Z7752 u28 28) u52 52),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5214 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5864 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6952,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4644 u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1392,(R Z5361 u90 90),Z1392,Z1392⟩,⟨(R u76 Z2288 76),Z6208,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3528,Z7198,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R Z4987 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z5489,Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z6508,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,Z7428,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R (R Z7486 u47 47) u52 52),(R u65 Z22 65)⟩,⟨(R u76 Z790 76),(R Z5034 u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1689 65),(R Z5538 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6628,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R (R Z4142 u20 20) u84 84),Z7636,Z270⟩,⟨Z1050,(R (R Z5131 u20 20) u84 84),Z1050,Z1050⟩,⟨Z1860,(R Z5719 u107 107),Z1860,Z1860⟩,⟨(R u57 Z3022 57),Z6830,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4447,Z7797,(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),(R Z5260 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6000,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3373,(R Z6992 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z646,(R (R (R Z4912 u20 20) u84 84) u107 107),Z646,Z646⟩,⟨Z1496,(R Z5406 u90 90),Z1496,Z1496⟩,⟨Z2454,Z6296,Z2454,Z2454⟩,⟨Z3596,Z7258,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,Z7515,(R u1 Z38 1)⟩,⟨(R u1 Z827 1),(R (R Z5066 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1739,Z5592,Z1739,Z1739⟩,⟨(R u56 Z2826 56),Z6720,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4196,(R (R Z7695 u28 28) u52 52),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1895,(R (R Z5789 u107 107) u109 109),Z1895,Z1895⟩,⟨Z3104,Z6852,Z3104,Z3104⟩⟩,⟨⟨(R u106 Z484 106),Z4527,(R Z7837 u47 47),(R u106 Z484 106)⟩,⟨(R u121 Z1279 121),Z5296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6064 u28 28),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3425,(R Z7032 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4944 u90 90) u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u63 Z1560 63),Z5436,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2512 57),Z6368,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z7308,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4052 u20 20) u84 84),(R Z7554 u47 47),(R u65 Z71 65)⟩,⟨Z884,(R (R (R Z5086 u20 20) u84 84) u90 90),Z884,Z884⟩,⟨Z1767,(R Z5626 u109 109),Z1767,Z1767⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z6760,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4262 u90 90),(R Z7733 u28 28),(R u71 Z329 71)⟩,⟨Z1126,(R Z5193 u90 90),Z1126,Z1126⟩,⟨(R u104 Z1951 104),(R Z5826 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3201 126),Z6920,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4624 u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1372,(R Z5340 u90 90),Z1372,Z1372⟩,⟨(R (R Z2265 u12 12) u42 42),Z6148,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3491,(R Z7133 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),Z4968,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1602 u127 127),(R Z5460 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2592,Z6448,Z2592,Z2592⟩,⟨Z3727,Z7366,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4114,(R Z7591 u28 28),(R Z190 u84 84)⟩,⟨(R Z942 u20 20),(R (R Z5108 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,(R Z5659 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2956 121),Z6793,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4362,(R (R Z7764 u28 28) u52 52),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R Z5218 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z5906,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,Z6958,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z596 76),(R Z4659 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1430 76),(R Z5367 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6232,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3545,Z7208,Z3545,Z3545⟩⟩,⟨⟨Z754,Z4996,Z754,Z754⟩,⟨Z1641,(R Z5495 u117 117),Z1641,Z1641⟩,⟨Z2647,Z6532,Z2647,Z2647⟩,⟨Z3776,Z7440,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R (R Z7451 u28 28) u52 52),(R u1 Z5 1)⟩,⟨Z773,Z5005,Z773,Z773⟩,⟨Z1653,Z5510,Z1653,Z1653⟩,⟨Z2661,(R Z6568 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4124 u20 20) u84 84),Z7601,(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R (R Z5115 u20 20) u84 84),Z961,Z961⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5683 u109 109) u117 117),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2961 121),Z6802,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4391 u109 109),Z7772,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1172 71),Z5233,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z5956,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z6972 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z606,Z4702,Z606,Z606⟩,⟨Z1461,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1461,Z1461⟩,⟨(R u62 Z2356 62),Z6248,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3564,Z7223,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,Z7494,(R u65 Z27 65)⟩,⟨Z798,Z5045,Z798,Z798⟩,⟨(R u65 Z1700 65),(R Z5559 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z6648 u52 52),Z2735,Z2735⟩⟩,⟨⟨Z290,(R (R (R Z4159 u20 20) u84 84) u109 109),(R (R Z7650 u28 28) u52 52),Z290⟩,⟨(R Z1072 u117 117),(R (R (R Z5140 u20 20) u84 84) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1868,(R Z5727 u109 109),Z1868,Z1868⟩,⟨(R u57 Z3034 57),(R Z6836 u47 47),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4478 u107 107),(R Z7805 u47 47),Z440⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5278 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2097 57),(R Z6020 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3384,Z7005,Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R (R Z4917 u20 20) u84 84) u117 117),Z652,Z652⟩,⟨(R u126 Z1535 126),(R Z5422 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6316,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3615,Z7268,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,Z7521,(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1749 106),Z5601,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u56 Z2831 56),Z6733,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4218 u107 107),Z7705,(R u7 Z317 7)⟩,⟨Z1108,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1108,Z1108⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5798 u107 107) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3117,(R Z6866 u47 47),Z3117,Z3117⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4591 u107 107) u109 109),(R (R Z7852 u47 47) u52 52),(R Z518 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5314 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2204,(R Z6092 u47 47),Z2204,Z2204⟩,⟨Z3443,Z7061,Z3443,Z3443⟩⟩,⟨⟨Z683,Z4952,Z683,Z683⟩,⟨(R u63 Z1569 63),Z5443,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2535 121),Z6400,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,Z7328,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4076,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1788,Z5633,Z1788,Z1788⟩,⟨(R u57 Z2935 57),Z6768,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z334,(R Z4290 u90 90),(R Z7740 u28 28),Z334⟩,⟨(R u7 Z1135 7),(R Z5202 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1963 104),(R Z5839 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z6930 u52 52),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4632 u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1379,(R Z5346 u90 90),Z1379,Z1379⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6180,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3505,(R Z7178 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),Z4979,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5479 u107 107),Z1614,Z1614⟩,⟨(R Z2607 u122 122),Z6468,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3737,(R Z7393 u52 52),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,Z7461,(R u1 Z15 1)⟩,⟨(R Z780 u12 12),Z5010,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1657,Z5516,Z1657,Z1657⟩,⟨Z2665,Z6588,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4130 u20 20) u84 84),Z7614,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5120 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1850 104),Z5691,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6807,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4408 u117 117),(R Z7780 u52 52),(R u1 Z398 1)⟩,⟨Z1184,(R Z5243 u117 117),Z1184,Z1184⟩,⟨(R u104 Z2067 104),Z5972,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3351,(R Z6980 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z620,(R (R Z4904 u20 20) u84 84),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5392 u90 90) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 Z2368 62),Z6264,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3572,Z7244,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7505,(R u65 Z31 65)⟩,⟨(R u76 Z803 76),(R (R Z5058 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1706,(R Z5568 u117 117),Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z6672,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R (R Z4170 u20 20) u84 84),(R Z7687 u52 52),Z294⟩,⟨Z1076,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1076,Z1076⟩,⟨Z1876,Z5733,Z1876,Z1876⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6840 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4498 u117 117),(R Z7820 u47 47),(R (R Z462 u12 12) u42 42)⟩,⟨(R u57 Z1245 57),(R Z5285 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6036,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3390,Z7012,Z3390,Z3390⟩⟩,⟨⟨Z659,(R Z4929 u109 109),Z659,Z659⟩,⟨(R u126 Z1546 126),Z5426,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u104 Z2489 104),(R Z6337 u47 47),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3620,(R Z7276 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R Z7536 u47 47),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1753 106),Z5606,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2837,(R Z6745 u47 47),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z321 71),Z4231,(R Z7716 u52 52),(R u71 Z321 71)⟩,⟨Z1116,(R (R Z5176 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1929,(R (R Z5812 u107 107) u117 117),Z1929,Z1929⟩,⟨(R Z3121 u122 122),(R (R Z6881 u47 47) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4599 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1355,(R (R Z5319 u90 90) u109 109),Z1355,Z1355⟩,⟨Z2242,Z6108,Z2242,Z2242⟩,⟨Z3456,(R Z7079 u47 47),Z3456,Z3456⟩⟩,⟨⟨Z695,(R Z4958 u109 109),Z695,Z695⟩,⟨Z1582,Z5448,Z1582,Z1582⟩,⟨(R u121 Z2548 121),Z6416,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,Z7349,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4092 u109 109),Z7581,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),(R (R Z5097 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1797,(R Z5639 u117 117),Z1797,Z1797⟩,⟨(R u57 Z2941 57),Z6773,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4334 u107 107),(R (R Z7746 u28 28) u52 52),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5209,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R Z5848 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),Z6942,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4641 u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1389,(R (R Z5355 u90 90) u109 109),Z1389,Z1389⟩,⟨Z2285,(R Z6196 u28 28),Z2285,Z2285⟩,⟨Z3524,(R Z7185 u47 47),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),Z4984,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5484 u109 109) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u122 122),Z6492,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3756,(R Z7408 u47 47),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R Z7472 u52 52),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R Z5030 u109 109),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1666 1),(R Z5534 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2706,Z6600,Z2706,Z2706⟩⟩,⟨⟨Z267,(R (R Z4138 u20 20) u84 84),(R Z7628 u52 52),Z267⟩,⟨Z1046,(R (R Z5125 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u104 Z1855 104),(R Z5703 u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6823,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4437 u109 109),(R Z7792 u52 52),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R Z5254 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5988,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3357,Z6988,Z3357,Z3357⟩⟩,⟨⟨Z628,(R (R Z4908 u20 20) u84 84),Z628,Z628⟩,⟨Z1487,(R (R Z5399 u90 90) u117 117),Z1487,Z1487⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6284 u47 47),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3593,(R Z7248 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R Z7512 u28 28),Z35⟩,⟨(R u1 Z817 1),(R (R Z5062 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u42 42),Z5587,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2818 126),(R Z6708 u47 47),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,(R (R Z4182 u20 20) u84 84),(R Z7691 u28 28),Z298⟩,⟨Z1088,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1088,Z1088⟩,⟨Z1888,(R Z5739 u117 117),Z1888,Z1888⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6846 u28 28) u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4519 u107 107),(R (R Z7830 u47 47) u52 52),(R u76 Z477 76)⟩,⟨(R u121 Z1274 121),(R Z5290 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2177 106),Z6052,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3415,(R Z7024 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z670,(R Z4939 u90 90),Z670,Z670⟩,⟨Z1555,Z5432,Z1555,Z1555⟩,⟨(R Z2503 u110 110),Z6356,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3642,(R Z7292 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R Z7549 u47 47),(R u65 Z68 65)⟩,⟨Z864,(R (R (R Z5082 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨(R u106 Z1758 106),(R (R Z5621 u107 107) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6753,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4254 u90 90),(R (R Z7730 u47 47) u52 52),(R u71 Z326 71)⟩,⟨Z1123,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1123,Z1123⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z5821 u109 109),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u126 Z3195 126),Z6910,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4614 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1364 u28 28),(R Z5325 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z6128,Z2259,Z2259⟩,⟨Z3471,Z7112,Z3471,Z3471⟩⟩,⟨⟨(R Z703 u110 110),(R Z4962 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1591,Z5457,Z1591,Z1591⟩,⟨(R (R Z2582 u52 52) u54 54),Z6436,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3719,(R (R Z7359 u28 28) u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4105 u117 117),(R Z7588 u28 28),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5103 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1815 u107 107),(R Z5655 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6778,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4343,(R (R Z7756 u28 28) u47 47),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5215,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5878,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z593 76),Z4650,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1393,(R (R Z5364 u90 90) u107 107),Z1393,Z1393⟩,⟨Z2304,Z6212,Z2304,Z2304⟩,⟨Z3530,(R Z7199 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z748 71),Z4989,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,(R Z5490 u117 117),Z1638,Z1638⟩,⟨Z2643,Z6512,Z2643,Z2643⟩,⟨Z3763,(R Z7431 u47 47),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7487 u47 47),(R u65 Z23 65)⟩,⟨(R u76 Z791 76),Z5036,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1692 65),Z5540,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6632,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z271,(R (R Z4146 u20 20) u84 84),Z7639,Z271⟩,⟨Z1051,(R (R Z5132 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u104 Z1861 104),(R (R Z5721 u107 107) u117 117),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6831,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4453 u117 117),Z7799,(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5261,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R u104 Z2081 104) u120 120),Z6004,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3375,(R Z6995 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4913 u20 20) u84 84) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1497,(R (R Z5413 u90 90) u117 117),Z1497,Z1497⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z6300,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3609,(R Z7262 u47 47),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,Z7516,(R u1 Z39 1)⟩,⟨(R u1 Z828 1),(R (R Z5067 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u106 Z1740 106),(R Z5594 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6725,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4199,(R Z7696 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1897,(R (R Z5790 u107 107) u109 109),Z1897,Z1897⟩,⟨Z3106,(R Z6853 u47 47),Z3106,Z3106⟩⟩,⟨⟨Z493,Z4528,(R Z7841 u47 47),Z493⟩,⟨(R u121 Z1280 121),(R Z5299 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6068,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3427,(R Z7035 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R Z678 u30 30),(R Z4945 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u63 Z1562 63),Z5437,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2518 57),Z6376,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7309,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4056,(R Z7561 u47 47),Z88⟩,⟨(R Z887 u20 20),(R (R Z5088 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1770,(R Z5627 u109 109),Z1770,Z1770⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6761 u47 47),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4278 u90 90) u107 107),(R Z7734 u28 28),(R u71 Z330 71)⟩,⟨Z1127,(R Z5196 u90 90),Z1127,Z1127⟩,⟨(R u104 Z1953 104),(R (R Z5828 u109 109) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3203 126),(R Z6922 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4627 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1373,(R Z5341 u90 90),Z1373,Z1373⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6160 u47 47),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3498,(R (R Z7135 u28 28) u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R Z4971 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1603 u127 127),Z5462,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2598,Z6452,Z2598,Z2598⟩,⟨Z3729,(R Z7367 u47 47),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z194,Z4115,(R Z7593 u28 28),Z194⟩,⟨Z943,(R (R Z5109 u20 20) u84 84),Z943,Z943⟩,⟨Z1820,Z5661,Z1820,Z1820⟩,⟨(R u121 Z2957 121),Z6794,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4369,(R (R (R Z7766 u28 28) u47 47) u52 52),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5220,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z5910,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z597 76),Z4666,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1439 76),(R Z5371 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6236,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3547,Z7211,Z3547,Z3547⟩⟩,⟨⟨Z758,(R Z4998 u117 117),Z758,Z758⟩,⟨Z1643,Z5497,Z1643,Z1643⟩,⟨Z2649,(R Z6536 u28 28),Z2649,Z2649⟩,⟨Z3778,(R Z7441 u47 47),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z7457,(R u1 Z6 1)⟩,⟨Z774,Z5006,Z774,Z774⟩,⟨Z1654,(R Z5512 u107 107),Z1654,Z1654⟩,⟨Z2662,Z6572,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7603 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5116 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1845 104),(R Z5685 u109 109),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2962 121),(R Z6803 u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4392 u109 109),(R Z7773 u47 47),Z387⟩,⟨(R u71 Z1174 71),(R Z5238 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2057 104),Z5960,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3333,Z6976,Z3333,Z3333⟩⟩,⟨⟨Z609,(R Z4714 u117 117),Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5388 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 Z2358 62),Z6252,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3566,Z7239,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z7497,(R u65 Z28 65)⟩,⟨Z799,(R Z5047 u117 117),Z799,Z799⟩,⟨(R u65 Z1701 65),(R Z5560 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,Z6652,Z2738,Z2738⟩⟩,⟨⟨Z291,(R (R (R Z4160 u20 20) u84 84) u109 109),Z7660,Z291⟩,⟨(R Z1073 u117 117),(R (R Z5141 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1871,(R (R Z5728 u109 109) u117 117),Z1871,Z1871⟩,⟨(R u121 Z3046 121),(R Z6837 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z446,(R Z4482 u109 109),(R Z7812 u47 47),Z446⟩,⟨Z1235,(R Z5279 u107 107),Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z6024 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3385,(R Z7006 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4919 u20 20) u84 84),Z653,Z653⟩,⟨(R u126 Z1536 126),(R Z5423 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u104 Z2485 104),Z6320,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3616,(R Z7269 u47 47),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R Z7527 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,Z5602,Z1750,Z1750⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6737,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4219 u107 107),Z7708,(R u71 Z318 71)⟩,⟨Z1109,(R (R Z5172 u20 20) u84 84),Z1109,Z1109⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5800 u107 107),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z3118 u122 122),(R Z6867 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z519,(R Z4594 u107 107),Z519,Z519⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5315 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2210 u47 47),Z6097,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3445,Z7064,Z3445,Z3445⟩⟩,⟨⟨Z684,Z4953,Z684,Z684⟩,⟨Z1574,(R Z5445 u107 107),Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z6404,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7333 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4086 u107 107),(R Z7576 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1790,(R Z5634 u117 117),Z1790,Z1790⟩,⟨(R u57 Z2936 57),(R Z6769 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4306 u90 90),(R Z7741 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1966 104),Z5841,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6931,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4634 u109 109) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1384,(R (R Z5348 u90 90) u117 117),Z1384,Z1384⟩,⟨(R u106 Z2282 106),Z6184,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3517,Z7179,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),Z4980,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5481 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u122 122),Z6472,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3738,(R Z7396 u47 47),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,Z7464,(R u1 Z16 1)⟩,⟨Z782,(R (R Z5021 u107 107) u109 109),Z782,Z782⟩,⟨Z1658,(R Z5517 u117 117),Z1658,Z1658⟩,⟨Z2694,(R Z6589 u47 47),Z2694,Z2694⟩⟩,⟨⟨Z247,(R (R Z4134 u20 20) u84 84),(R Z7615 u47 47),Z247⟩,⟨Z1023,(R (R Z5121 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u104 Z1851 104),(R Z5694 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),Z4414,(R Z7785 u52 52),(R u1 Z401 1)⟩,⟨(R u56 Z1191 56),Z5245,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u104 Z2069 104),Z5976,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z621,(R (R (R Z4905 u20 20) u84 84) u90 90),Z621,Z621⟩,⟨Z1475,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1475,Z1475⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6268,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3575,(R Z7245 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7506,(R u65 Z32 65)⟩,⟨Z808,(R (R Z5059 u20 20) u84 84),Z808,Z808⟩,⟨Z1712,Z5575,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6692 u47 47),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R (R Z4171 u20 20) u84 84),(R Z7688 u28 28),Z295⟩,⟨Z1077,(R (R Z5146 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1877,(R Z5734 u117 117),Z1877,Z1877⟩,⟨Z3071,(R Z6841 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z467 76),(R Z4500 u117 117),(R Z7827 u47 47),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),(R Z5286 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6040,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3405,(R Z7019 u47 47),Z3405,Z3405⟩⟩,⟨⟨Z663,(R Z4933 u117 117),Z663,Z663⟩,⟨(R Z1547 u90 90),(R Z5427 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u104 Z2497 104),(R Z6340 u47 47),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3632,(R Z7287 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R Z7543 u47 47),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1755 106),(R (R Z5617 u107 107) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 Z2839 63),Z6748,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4236,Z7717,(R u71 Z322 71)⟩,⟨Z1118,(R (R Z5178 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1931,(R Z5817 u109 109),Z1931,Z1931⟩,⟨(R Z3123 u122 122),(R Z6883 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4603 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,(R Z5320 u90 90),Z1358,Z1358⟩,⟨Z2247,Z6112,Z2247,Z2247⟩,⟨Z3458,Z7084,Z3458,Z3458⟩⟩,⟨⟨(R Z700 u110 110),Z4959,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1584,(R Z5450 u117 117),Z1584,Z1584⟩,⟨Z2560,Z6420,Z2560,Z2560⟩,⟨Z3677,(R Z7353 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,Z4098,Z7584,Z141⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1803,(R Z5643 u117 117),Z1803,Z1803⟩,⟨(R u57 Z2945 57),Z6775,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4336 u107 107),(R Z7750 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5210,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z5853 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R Z6944 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4642 u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1390,(R Z5356 u90 90),Z1390,Z1390⟩,⟨(R u76 Z2286 76),Z6200,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3525,(R Z7186 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z742 71),Z4985,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,(R Z5486 u109 109),Z1633,Z1633⟩,⟨Z2613,(R Z6496 u28 28),Z2613,Z2613⟩,⟨Z3759,(R Z7413 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R Z7483 u47 47),(R u65 Z20 65)⟩,⟨Z787,(R Z5031 u109 109),Z787,Z787⟩,⟨(R u1 Z1672 1),Z5535,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2713 u120 120),Z6604,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z268,(R (R Z4139 u20 20) u84 84),(R (R Z7630 u47 47) u52 52),Z268⟩,⟨Z1047,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1047,Z1047⟩,⟨(R u104 Z1856 104),(R (R Z5717 u107 107) u109 109),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u57 Z3020 57),(R Z6827 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4439 u109 109),(R (R Z7794 u47 47) u52 52),(R u65 Z421 65)⟩,⟨Z1210,Z5256,Z1210,Z1210⟩,⟨(R u104 Z2078 104),(R Z5992 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3359,(R Z6990 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z631,(R (R Z4909 u20 20) u84 84),Z631,Z631⟩,⟨Z1490,(R Z5401 u90 90),Z1490,Z1490⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6288 u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3594,(R (R Z7254 u28 28) u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7513,(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,(R Z5589 u107 107),Z1735,Z1735⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6709 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4183 u20 20) u84 84),(R Z7693 u28 28),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1893,(R Z5743 u117 117),Z1893,Z1893⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6848,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4523 u109 109),(R Z7831 u47 47),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u121 Z1276 121),Z5293,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6056,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3422,Z7026,Z3422,Z3422⟩⟩,⟨⟨(R Z675 u30 30),(R Z4940 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1556,(R Z5434 u107 107),Z1556,Z1556⟩,⟨Z2507,Z6360,Z2507,Z2507⟩,⟨Z3644,(R Z7297 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3898,(R Z7550 u52 52),(R u65 Z69 65)⟩,⟨Z881,(R (R (R Z5083 u20 20) u84 84) u90 90),Z881,Z881⟩,⟨Z1761,(R Z5623 u107 107),Z1761,Z1761⟩,⟨(R (R Z2876 u120 120) u127 127),Z6755,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4256 u90 90),(R Z7731 u47 47),(R u71 Z327 71)⟩,⟨Z1124,(R (R Z5185 u20 20) u84 84),Z1124,Z1124⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5823 u109 109),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u126 Z3197 126),Z6913,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4615 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1368,(R (R Z5332 u90 90) u109 109),Z1368,Z1368⟩,⟨(R Z2263 u42 42),Z6136,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3472,(R Z7126 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z704 u110 110),Z4966,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1600,Z5458,Z1600,Z1600⟩,⟨(R Z2585 u54 54),(R Z6440 u47 47),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3722,(R (R Z7360 u28 28) u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4107 u117 117),(R Z7589 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5104 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1816 u107 107),Z5656,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2954 121),(R Z6790 u47 47),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4344,(R (R Z7757 u28 28) u52 52),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5216,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5894,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3318,Z6955,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z594 76),Z4652,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1426 76),(R (R Z5365 u90 90) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,(R Z6224 u47 47),Z2313,Z2313⟩,⟨Z3531,Z7203,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),Z4991,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1639,Z5492,Z1639,Z1639⟩,⟨Z2645,(R Z6521 u47 47),Z2645,Z2645⟩,⟨Z3765,(R Z7434 u28 28),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,Z7489,(R u65 Z24 65)⟩,⟨(R u76 Z795 76),(R Z5038 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1694 65),(R (R Z5551 u107 107) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6640,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z287,(R (R Z4147 u20 20) u84 84),(R Z7641 u52 52),Z287⟩,⟨Z1054,(R (R Z5133 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u104 Z1862 104),(R Z5723 u107 107),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6832,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4455 u117 117),(R Z7801 u52 52),(R u65 Z428 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5264 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6008,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3376,(R Z6997 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4914 u20 20) u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1498,Z5418,Z1498,Z1498⟩,⟨(R (R Z2477 u47 47) u64 64),Z6304,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3610,(R Z7263 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7518,(R u1 Z40 1)⟩,⟨(R u1 Z830 1),(R (R Z5068 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u106 Z1743 106),Z5596,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2828 56),(R Z6729 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4203,Z7698,(R u7 Z308 7)⟩,⟨Z1103,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1103,Z1103⟩,⟨Z1898,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1898,Z1898⟩,⟨Z3114,(R Z6854 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R Z514 u12 12),Z4530,(R Z7842 u52 52),(R Z514 u12 12)⟩,⟨(R Z1282 u90 90),Z5301,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6076,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3428,(R Z7036 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z679,(R Z4946 u90 90),Z679,Z679⟩,⟨(R u63 Z1563 63),Z5438,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2524 57),Z6380,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3653,(R Z7310 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4058 u90 90),(R Z7562 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),(R (R Z5089 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1771,(R (R Z5628 u109 109) u117 117),Z1771,Z1771⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z6762 u52 52),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4282 u90 90) u109 109),(R Z7737 u28 28),(R u71 Z331 71)⟩,⟨Z1128,(R (R Z5199 u90 90) u107 107),Z1128,Z1128⟩,⟨(R u104 Z1954 104),(R Z5830 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3208 126),Z6925,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4628 u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1374,(R (R Z5343 u90 90) u107 107),Z1374,Z1374⟩,⟨(R (R Z2268 u12 12) u42 42),Z6168,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3500,(R Z7149 u47 47),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),Z4973,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1604 u127 127),(R (R Z5473 u107 107) u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2599,(R Z6456 u28 28),Z2599,Z2599⟩,⟨Z3732,(R Z7380 u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,(R (R Z7594 u28 28) u47 47),(R u7 (R u1 Z195 1) 7)⟩,⟨Z954,(R (R Z5110 u20 20) u84 84),Z954,Z954⟩,⟨Z1822,(R (R Z5676 u107 107) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2958 121),Z6795,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4371,(R (R Z7767 u28 28) u47 47),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1167 71),Z5222,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z5930,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z6964,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z598 76),Z4667,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2320 u61 61),Z6240,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3548,(R Z7212 u47 47),Z3548,Z3548⟩⟩,⟨⟨Z761,Z5000,Z761,Z761⟩,⟨Z1649,(R Z5499 u117 117),Z1649,Z1649⟩,⟨Z2656,(R Z6544 u28 28),Z2656,Z2656⟩,⟨Z3780,(R Z7442 u52 52),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37418 ok37418)
