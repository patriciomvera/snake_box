import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s23679 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136352864600136) (lf 90117) (lf 90117)) (node (lf 3288703017) (lf 138004279394312) (lf 3288703017) (lf 3288703017)) (lf 50033349713947) (lf 3522857)) (node (node (lf 1187979) (lf 8043645201829859950636) (lf 1187979) (lf 1187979)) (node (lf 69823350956091) (lf 1130500274633703462) (lf 69823350956091) (lf 69823350956091)) (lf 16040927463) (lf 3359083)) (node (node (lf 12684796045) (lf 918834387998048310) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289221) (lf 104465953177608) (lf 117111747289221) (lf 117111747289221)) (lf 958563) (lf 126453166161960)) (node (node (lf 15436529831) (lf 1008916274808094792) (lf 15436529831) (lf 15436529831)) (node (lf 16040845519) (lf 8781695105466144456742) (lf 16040845519) (lf 16040845519)) (lf 1941725) (lf 136347495776267))) (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 1130494775867523092) (lf 12282388627) (lf 12282388627)) (lf 15101305037) (lf 3408183)) (node (node (lf 270353) (lf 981879283881033772) (lf 270353) (lf 270353)) (node (lf 1581121) (lf 1130525563669954602) (lf 1581121) (lf 1581121)) (lf 16712016103) (lf 3408249)) (node (node (lf 14966841503) (lf 105561572507706) (lf 14966841503) (lf 14966841503)) (node (lf 5973286921) (lf 828753600833699860) (lf 5973286921) (lf 5973286921)) (lf 2056403) (lf 105557411659787)) (node (node (lf 58827026571307) (lf 9150593979034708475980) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728707) (lf 1071961177267748926) (lf 1728707) (lf 1728707)) (lf 3219847) (lf 1032232))) (node (node (node (lf 11074183301) (lf 123151745187880) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091751) (lf 1130534358420930582) (lf 105015777091751) (lf 105015777091751)) (lf 53332690018337) (lf 3195205)) (node (node (lf 12013756563) (lf 1008916274136809524) (lf 12013756563) (lf 12013756563)) (node (lf 141300197695665) (lf 1130514569895690302) (lf 141300197695665) (lf 141300197695665)) (lf 893035) (lf 3408255)) (node (node (lf 3422904355) (lf 119855223881786) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 6272640672762163413028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040055) (lf 1116992772475125814)) (node (node (lf 59926403964965) (lf 1008926171754922074) (lf 59926403964965) (lf 59926403964965)) (lf 990910679573102740) (lf 3244301) (lf 14227767348))) (node (node (node (lf 1663115) (lf 1008918473160097832) (lf 1663115) (lf 1663115)) (node (lf 16644513974) (lf 1130496975696117792) (lf 16644513974) (lf 16644513974)) (lf 15504007363) (lf 3359067)) (node (node (lf 100066162565266) (lf 918834384642457654) (lf 100066162565266) (lf 100066162565266)) (node (lf 1728707) (lf 792723697592205320) (lf 1728707) (lf 1728707)) (lf 69826438324327) (lf 14630469643)) (node (node (lf 11611185315) (lf 9150566950839874437184) (lf 11611185315) (lf 11611185315)) (node (lf 1062970472097464516) (lf 8781695104366632828964) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1121531562716496056) (lf 1008918473160097803)) (node (node (lf 8707709976289488437388) (lf 138002266234954) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1549291054346960968) (lf 3162395) (lf 16643981370)))) (node (node (node (node (lf 286731) (lf 126457528238156) (lf 286731) (lf 286731)) (node (lf 91880723694654925561987088) (lf 1130491476795719692) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 122610245001371) (lf 3260715)) (node (node (lf 1695883) (lf 7822320301741961707564) (lf 1695883) (lf 1695883)) (node (lf 34638576148527) (lf 1130507971215212582) (lf 34638576148527) (lf 34638576148527)) (lf 16040911075) (lf 3539307)) (node (node (lf 990895282853200012) (lf 981884782781349942) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1646787) (lf 130854232637448) (lf 1646787) (lf 1646787)) (lf 974947) (lf 8456044555)) (node (node (lf 57727112241189) (lf 1035937873914544200) (lf 57727112241189) (lf 57727112241189)) (node (lf 630857) (lf 909828291207708714) (lf 630857) (lf 630857)) (lf 69826975227999) (lf 11543085096))) (node (node (node (lf 1089541) (lf 15436071014) (lf 1089541) (lf 1089541)) (node (lf 11363716796102272647188) (lf 1130488178931875862) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1810637) (lf 3440955)) (node (node (lf 11879587985) (lf 1008900882987483180) (lf 11879587985) (lf 11879587985)) (node (lf 175926222913568) (lf 1130507971886301232) (lf 175926222913568) (lf 175926222913568)) (lf 136355080093896) (lf 3539321)) (node (node (lf 158336117121040) (lf 1008916274136809530) (lf 158336117121040) (lf 158336117121040)) (node (lf 15638012101) (lf 828753600967917590) (lf 15638012101) (lf 15638012101)) (lf 1728691) (lf 123154631229492)) (node (node (lf 90068884478223274941366282) (lf 112158642618444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 1044953873154637912) (lf 1744981) (lf 1744981)) (lf 3416479) (lf 109962706092076))) (node (node (node (lf 1188989885118226436) (lf 100062672109608) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 135802102669479) (lf 1130496975293464602) (lf 135802102669479) (lf 135802102669479)) (lf 1153045214564942040) (lf 3342667)) (node (node (lf 14295408787) (lf 1008922871206674484) (lf 14295408787) (lf 14295408787)) (node (lf 9445602264933595545760) (lf 1130534361105285182) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 892973) (lf 1138728)) (node (node (lf 12013838499) (lf 126450951569466) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 7969741127546529169444) (lf 981897982156300426) (lf 981897982156300426)) (lf 2023607) (lf 112159514787898)) (node (node (lf 11068532857727317475340) (lf 1035951066711900256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 2023641) (lf 3211535) (lf 16643981364))) (node (node (node (lf 81000834017446539126980612) (lf 1117012562409111592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638576050203) (lf 1130514567882424352) (lf 34638576050203) (lf 34638576050203)) (lf 15235326117) (lf 3539291)) (node (node (lf 1270064574753816586) (lf 100062672142390) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 46734412161093) (lf 1044925280483049480) (lf 46734412161093) (lf 46734412161093)) (lf 16040902862) (lf 15435874315)) (node (node (lf 30239321546787) (lf 105561572851776) (lf 30239321546787) (lf 30239321546787)) (node (lf 1695823) (lf 7969786164642314584102) (lf 1695823) (lf 1695823)) (lf 1007723) (lf 1117004867103031372)) (node (node (lf 7449485359) (lf 137998775795720) (lf 7449485359) (lf 7449485359)) (lf 16711885013) (lf 3293467) (lf 116561118134336)))) (node (node (node (node (lf 9518817198302440800260) (lf 123159530176596) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11879678096) (lf 1130500272888872972) (lf 11879678096) (lf 11879678096)) (lf 9224371956933029609626) (lf 3178801)) (node (node (lf 1140957193) (lf 7822338316140471222316) (lf 1140957193) (lf 1140957193)) (node (lf 11732696719620923932718) (lf 1130534359494672422) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 1908841) (lf 3457393)) (node (node (lf 10805829783) (lf 100064014712886) (lf 10805829783) (lf 10805829783)) (node (lf 1892559) (lf 1071984262045827080) (lf 1892559) (lf 1892559)) (lf 1007667) (lf 94567328596012)) (node (node (lf 26940786647049) (lf 954875279644983372) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644405983100600336) (lf 1044936280431722544) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 14093884496544902529118) (lf 13422362664))) (node (node (node (lf 4630585349) (lf 918828887084204072) (lf 4630585349) (lf 4630585349)) (node (lf 34638307680279) (lf 1130496975025029142) (lf 34638307680279) (lf 34638307680279)) (lf 1576312652513886286) (lf 3277119)) (node (node (lf 1812127763) (lf 1008906378532012084) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389089) (lf 1044931878425788464) (lf 106115691389089) (lf 106115691389089)) (lf 61030076604459) (lf 3391869)) (node (node (lf 12953329809) (lf 112157300195386) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 6272631660065350516762) (lf 1663051) (lf 1663051)) (lf 958517) (lf 136347495333899)) (node (node (lf 11544125578) (lf 1008922873220038740) (lf 11544125578) (lf 11544125578)) (node (lf 121510330785989) (lf 8781695132953935151192) (lf 121510330785989) (lf 121510330785989)) (lf 3178761) (lf 123156845821996))) (node (node (node (lf 1138699) (lf 119852807700520) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 1130507970409906202) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1153045214564909216) (lf 3244369)) (node (node (lf 152835740327954) (lf 1117012562409111604) (lf 152835740327954) (lf 152835740327954)) (node (lf 5033730115) (lf 1130534361910591562) (lf 5033730115) (lf 5033730115)) (lf 15906480301) (lf 12214951990)) (node (node (lf 15235080355) (lf 7822320312737077985344) (lf 15235080355) (lf 15235080355)) (node (lf 7315497035) (lf 8560054952304818077732) (lf 7315497035) (lf 7315497035)) (lf 1693419988264583256) (lf 136348770959418)) (node (node (lf 97318390243469) (lf 1117019159881777254) (lf 97318390243469) (lf 97318390243469)) (lf 2023647) (lf 3178773) (lf 112162400469046))) (node (node (node (lf 11610988677) (lf 981879282806980652) (lf 11610988677) (lf 11610988677)) (node (lf 11585104751532957843482) (lf 1130496975964553252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 129757943185572) (lf 3277151)) (node (node (lf 981871590588432522) (lf 7822284278442500816950) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13490495683) (lf 855775192826560520) (lf 13490495683) (lf 13490495683)) (lf 16040902862) (lf 1032203)) (node (node (lf 10847144907794660253730) (lf 918844282260521032) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 6375989323) (lf 909828290939273254) (lf 6375989323) (lf 6375989323)) (lf 208915397509228) (lf 119856096428122)) (node (node (lf 4228243495) (lf 137999849668616) (lf 4228243495) (lf 4228243495)) (lf 123709622493385) (lf 3244321) (lf 12885770304)))) (node (node (node (node (lf 1597573) (lf 14228111444) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 1130534357749841932) (lf 3691421747) (lf 3691421747)) (lf 14832853205) (lf 3424565)) (node (node (lf 2214731785) (lf 954857686116761644) (lf 2214731785) (lf 2214731785)) (node (lf 12886466742) (lf 1130507971483648042) (lf 12886466742) (lf 12886466742)) (lf 8121032777) (lf 3506547)) (node (node (lf 12819095707) (lf 981890277923356730) (lf 12819095707) (lf 12819095707)) (node (lf 7047028805) (lf 7453250294686092181516) (lf 7047028805) (lf 7047028805)) (lf 2023651) (lf 94566456066059)) (node (node (lf 10920940892388331929636) (lf 9150566957436944203852) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698586323) (lf 8560262124484747264048) (lf 14698586323) (lf 14698586323)) (lf 17249018049) (lf 15033172008))) (node (node (node (lf 4630683653) (lf 94565113888808) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 1130507970141470742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101321375) (lf 3408193)) (node (node (lf 12013707411) (lf 918839882200645684) (lf 12013707411) (lf 12013707411)) (node (lf 141300197744801) (lf 138002266783818) (lf 141300197744801) (lf 141300197744801)) (lf 109412288176133265261412394) (lf 3506557)) (node (node (lf 1335331) (lf 116556688949306) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 7969786158045244817434) (lf 58829979607107) (lf 58829979607107)) (lf 8523800679) (lf 100064886734902)) (node (node (lf 26941055131685) (lf 1117009264277127252) (lf 26941055131685) (lf 26941055131685)) (lf 990910679573217476) (lf 3293449) (lf 11543756844))) (node (node (node (lf 614411) (lf 8456192040) (lf 614411) (lf 614411)) (node (lf 9076653869361651826838) (lf 1130531060154433562) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13060772241828601151522) (lf 3424597)) (node (node (lf 100615985488019) (lf 123153758814260) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624713411) (lf 1130531064717836382) (lf 13624713411) (lf 13624713411)) (lf 7449960527) (lf 13422911560)) (node (node (lf 1351717) (lf 8265096213702441074752) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 8560081973902582349860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 136904835801273) (lf 105561572507659)) (node (node (lf 8707709976289488486564) (lf 137999045009434) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332287332425) (lf 3227927) (lf 13422362682))) (node (node (node (lf 7527046280383705464964) (lf 819749698637578284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1548461) (lf 1130514568150859812) (lf 1548461) (lf 1548461)) (lf 1892455) (lf 3228003)) (node (node (lf 10805747853) (lf 9150449851752004452406) (lf 10805747853) (lf 10805747853)) (node (lf 13758963909) (lf 101166881308680) (lf 13758963909) (lf 13758963909)) (lf 7449944113) (lf 9328558120)) (node (node (lf 127005875298467) (lf 954873080621727816) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 1071957877524906022) (lf 14966972619) (lf 14966972619)) (lf 2056381) (lf 123154631311456)) (node (node (lf 26941189365801) (lf 138001460477960) (lf 26941189365801) (lf 26941189365801)) (lf 1794139) (lf 3227943) (lf 116561655005256))))) (node (node (node (node (node (lf 155653) (lf 13422805064) (lf 155653) (lf 155653)) (node (lf 4362477613) (lf 138004682096648) (lf 4362477613) (lf 4362477613)) (lf 12765696389844703002698) (lf 3162411)) (node (node (lf 1302673) (lf 8265006130714777223212) (lf 1302673) (lf 1302673)) (node (lf 35738356211759) (lf 101166210785318) (lf 35738356211759) (lf 35738356211759)) (lf 131407277777063) (lf 3391851)) (node (node (lf 846764701211852940) (lf 8486457137089800208438) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13758931077) (lf 107764488110088) (lf 13758931077) (lf 13758931077)) (lf 958547) (lf 9329000488)) (node (node (lf 126456052375714) (lf 9150593976835685220424) (lf 126456052375714) (lf 126456052375714)) (node (lf 647241) (lf 7453277332776530870314) (lf 647241) (lf 647241)) (lf 1941693) (lf 136348770959466))) (node (node (node (lf 1597587) (lf 15033253984) (lf 1597587) (lf 1597587)) (node (lf 100067571941522) (lf 1130507970007253012) (lf 100067571941522) (lf 100067571941522)) (lf 1843421) (lf 3424567)) (node (node (lf 401425) (lf 9150566939844758159404) (lf 401425) (lf 401425)) (node (lf 35738356162593) (lf 1130531061228175402) (lf 35738356162593) (lf 35738356162593)) (lf 15638257865) (lf 3424633)) (node (node (lf 8191210140627843104918) (lf 918844280247222330) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047028745) (lf 1044936278552674324) (lf 7047028745) (lf 7047028745)) (lf 2056371) (lf 112159514787892)) (node (node (lf 58827831877675) (lf 1008918475173527628) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728659) (lf 972885284000301124) (lf 1728659) (lf 1728659)) (lf 3227907) (lf 11543150636))) (node (node (node (lf 13221666949) (lf 8456142888) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091735) (lf 1130491477735243802) (lf 105015777091735) (lf 105015777091735)) (lf 6510338081) (lf 3227973)) (node (node (lf 14161240211) (lf 109959619084340) (lf 14161240211) (lf 14161240211)) (node (lf 141300197695649) (lf 1130522266477199422) (lf 141300197695649) (lf 141300197695649)) (lf 7315742797) (lf 3441023)) (node (node (lf 6644129827) (lf 1035951066443415610) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 6494001601647080685604) (lf 120410282221763) (lf 120410282221763)) (lf 16712130743) (lf 105557411708939)) (node (node (lf 26941055082509) (lf 1035947768177016922) (lf 26941055082509) (lf 26941055082509)) (lf 1777875) (lf 3260685) (lf 15033172020))) (node (node (node (lf 1155085) (lf 112157300195368) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 1130500274231050272) (lf 136352328261814) (lf 136352328261814)) (lf 15504007331) (lf 3391835)) (node (node (lf 1269787) (lf 954863182198292534) (lf 1269787) (lf 1269787)) (node (lf 1859779) (lf 101166075904008) (lf 1859779) (lf 1859779)) (lf 61030076833871) (lf 14630871130)) (node (node (lf 11611185285) (lf 981890280339488832) (lf 11611185285) (lf 11611185285)) (node (lf 1062970472097464460) (lf 828755801064947750) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1153058409375531192) (lf 1008918476045942860)) (node (node (lf 3288719403) (lf 138003608412254) (lf 3288719403) (lf 3288719403)) (lf 1549304248956297288) (lf 3195163) (lf 1032250)))) (node (node (node (node (lf 286739) (lf 13691076684) (lf 286739) (lf 286739)) (node (lf 106114751766673) (lf 1130493675819008012) (lf 106114751766673) (lf 106114751766673)) (lf 120410684874907) (lf 3309867)) (node (node (lf 1695903) (lf 8265042159511796252716) (lf 1695903) (lf 1695903)) (node (lf 69823216705591) (lf 1130514568285077542) (lf 69823216705591) (lf 69823216705591)) (lf 15504007335) (lf 3285391)) (node (node (lf 990895282450497676) (lf 8486511180285328752694) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1695945) (lf 1044939574134423560) (lf 1695945) (lf 1695945)) (lf 974931) (lf 9329164328)) (node (node (lf 26940786663433) (lf 109959619362888) (lf 26940786663433) (lf 26940786663433)) (node (lf 794701) (lf 1044936280029069354) (lf 794701) (lf 794701)) (lf 69826975227967) (lf 426024))) (node (node (node (lf 872488965) (lf 16643981418) (lf 872488965) (lf 872488965)) (node (lf 1387172460461588500) (lf 1130491477466808342) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1826911) (lf 3473723)) (node (node (lf 1204243) (lf 1035922479409578028) (lf 1204243) (lf 1204243)) (node (lf 106115691421873) (lf 1130511270421233712) (lf 106115691421873) (lf 106115691421873)) (lf 61030211084331) (lf 3187075)) (node (node (lf 1297089473536073744) (lf 981896874993221690) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 15638143177) (lf 828759098526138390) (lf 15638143177) (lf 15638143177)) (lf 1126035161941164210) (lf 126453166161972)) (node (node (lf 90068884532267570048622602) (lf 1117004866230616140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 1071984267011932264) (lf 48933972254741) (lf 48933972254741)) (lf 3449251) (lf 112161729380396))) (node (node (node (lf 9740205152083120300036) (lf 100064014286888) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 105015642841255) (lf 1130500273828397082) (lf 105015642841255) (lf 105015642841255)) (lf 1013431976714764448) (lf 3391821)) (node (node (lf 14295408773) (lf 116555346772020) (lf 14295408773) (lf 14295408773)) (node (lf 9445602264933595480224) (lf 1130534361507938372) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7315497005) (lf 11543085067)) (node (node (lf 15235063971) (lf 126452293746746) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 8560036937906308562980) (lf 981897982089117834) (lf 981897982089117834)) (lf 2039929) (lf 119856096297018)) (node (node (lf 97318390292645) (lf 1035951068054077536) (lf 97318390292645) (lf 97318390292645)) (lf 1777815) (lf 3244303) (lf 1032244))) (node (node (node (lf 11611021453) (lf 126450951569448) (lf 11611021453) (lf 11611021453)) (node (lf 32439015923739) (lf 1130525562998865952) (lf 32439015923739) (lf 32439015923739)) (lf 15906709701) (lf 3162463)) (node (node (lf 1270064576834265098) (lf 1116992771199549494) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 97926090784102505085681668) (lf 1071946878649925640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958118) (lf 868363)) (node (node (lf 30239724216359) (lf 1116998269160849472) (lf 30239724216359) (lf 30239724216359)) (node (lf 647243) (lf 8560081975002093977638) (lf 647243) (lf 647243)) (lf 1007707) (lf 112158642372619)) (node (node (lf 3154468903) (lf 137999044263944) (lf 3154468903) (lf 3154468903)) (lf 15101272265) (lf 3326235) (lf 119859653066816)))) (node (node (node (node (lf 1138821) (lf 126458065109076) (lf 1138821) (lf 1138821)) (node (lf 105564995944592) (lf 1130507969470382092) (lf 105564995944592) (lf 105564995944592)) (lf 9224362949183415074970) (lf 3260721)) (node (node (lf 2214731789) (lf 918828889097732140) (lf 2214731789) (lf 2214731789)) (node (lf 11732696719620923899950) (lf 1130500274902138922) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 8121032807) (lf 3482023)) (node (node (lf 12819112095) (lf 1116992771602710582) (lf 12819112095) (lf 12819112095)) (node (lf 126457663258818) (lf 6051225687487578062860) (lf 126457663258818) (lf 126457663258818)) (lf 811091) (lf 864785690750451723)) (node (node (lf 57727649128485) (lf 8265123241897275113548) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 7453340386469849055280) (lf 1728595) (lf 1728595)) (lf 14093884496544902529086) (lf 13690830888))) (node (node (node (lf 1409392645) (lf 981879282806915112) (lf 1409392645) (lf 1409392645)) (node (lf 34638307581975) (lf 1130500273559961622) (lf 34638307581975) (lf 34638307581975)) (lf 12913288357932669026382) (lf 3309887)) (node (node (lf 5570224147) (lf 100062672109620) (lf 5570224147) (lf 5570224147)) (node (lf 141300197744825) (lf 1130531061630828592) (lf 141300197744825) (lf 141300197744825)) (lf 58830516477995) (lf 3416479)) (node (node (lf 15100813457) (lf 1008922871206674490) (lf 15100813457) (lf 15100813457)) (node (lf 58829174317131) (lf 6493992588950267789338) (lf 58829174317131) (lf 58829174317131)) (lf 8523817079) (lf 136348770959412)) (node (node (lf 94569476931722) (lf 1035944469642133588) (lf 94569476931722) (lf 94569476931722)) (lf 117112149942421) (lf 3211529) (lf 126455380754476))) (node (node (node (lf 106507) (lf 123151745237032) (lf 106507) (lf 106507)) (node (lf 9076653869361651925158) (lf 1130511268944838682) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1153045214430691488) (lf 3342673)) (node (node (lf 18656452626) (lf 1035951066443415604) (lf 18656452626) (lf 18656452626)) (node (lf 5570650179) (lf 1130525566756962392) (lf 5570650179) (lf 5570650179)) (lf 1957999) (lf 475147)) (node (node (lf 12013887651) (lf 8265042170506912530496) (lf 12013887651) (lf 12013887651)) (node (lf 5167996941) (lf 828759099465662500) (lf 5167996941) (lf 5167996941)) (lf 1693419988130267224) (lf 8456192011)) (node (node (lf 103915460010125) (lf 136347898544234) (lf 103915460010125) (lf 103915460010125)) (lf 1826967) (lf 3195157) (lf 123157516910646))) (node (node (node (lf 13758472325) (lf 1008900880973856812) (lf 13758472325) (lf 13758472325)) (node (lf 11585104749883086422042) (lf 1130500274499485732) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 127558517031076) (lf 3318163)) (node (node (lf 10805797013) (lf 8043645207327418089526) (lf 10805797013) (lf 10805797013)) (node (lf 13758931139) (lf 972868784883023880) (lf 13758931139) (lf 13758931139)) (lf 16040902862) (lf 94560953106443)) (node (node (lf 10847144912192706764834) (lf 9150503904843137646664) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7449731147) (lf 972878685722574886) (lf 7449731147) (lf 7449731147)) (lf 2105595) (lf 1117012562409111563)) (node (node (lf 7449468967) (lf 138000118136840) (lf 7449468967) (lf 7449468967)) (lf 136903762026697) (lf 3277089) (lf 136352327729216)))) (node (node (node (node (lf 1204363) (lf 14630600794) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 1130485979774369812) (lf 3959857203) (lf 3959857203)) (lf 14832853197) (lf 3473717)) (node (node (lf 3288473609) (lf 9150539918246993887276) (lf 3288473609) (lf 3288473609)) (node (lf 12886466718) (lf 1130511270018580522) (lf 12886466718) (lf 12886466718)) (lf 8121032745) (lf 3539315)) (node (node (lf 14966579355) (lf 1008911876090232890) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 8560054939110678544396) (lf 4899512329) (lf 4899512329)) (lf 2023635) (lf 100064886702132)) (node (node (lf 10920940892388331929608) (lf 981896877409255500) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14295916739) (lf 882809992917844030) (lf 14295916739) (lf 14295916739)) (lf 17248821441) (lf 15435874344))) (node (node (node (lf 10000375941) (lf 94566456066088) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503578646) (lf 1130514567211335702) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1008928926708908190) (lf 3440961)) (node (node (lf 14161191059) (lf 981890277923356724) (lf 14161191059) (lf 14161191059)) (node (lf 106115557171377) (lf 138003608961118) (lf 106115557171377) (lf 106115557171377)) (lf 109412288167125515646877738) (lf 3539325)) (node (node (lf 2617548835) (lf 1008926169741606970) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 1044936278955327514) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800631) (lf 864791188308672523)) (node (node (lf 26941055131661) (lf 8486511200076538052698) (lf 26941055131661) (lf 26941055131661)) (lf 990910679573217428) (lf 3326217) (lf 12885426228))) (node (node (node (lf 1155211) (lf 981890277923356712) (lf 1155211) (lf 1155211)) (node (lf 9076653868811560468630) (lf 1130534358689366042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892579) (lf 3490133)) (node (node (lf 10671546515) (lf 136347495776308) (lf 10671546515) (lf 10671546515)) (node (lf 14161584323) (lf 1130534363252768862) (lf 14161584323) (lf 14161584323)) (lf 7449960495) (lf 13691347020)) (node (node (lf 29139809902627) (lf 9150539929242110165056) (lf 29139809902627) (lf 29139809902627)) (node (lf 112713566560397) (lf 1044936279626416164) (lf 112713566560397) (lf 112713566560397)) (lf 1153058410315186392) (lf 918844284475113544)) (node (node (lf 8707655931444491223180) (lf 137999850315814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66526963769429) (lf 3277079) (lf 13690830906))) (node (node (node (lf 385041) (lf 864785690750566444) (lf 385041) (lf 385041)) (node (lf 1564735) (lf 1130525563267301412) (lf 1564735) (lf 1564735)) (lf 61029942616103) (lf 3359079)) (node (node (lf 12684894357) (lf 864791192469504054) (lf 12684894357) (lf 12684894357)) (node (lf 14295834821) (lf 855780690384781320) (lf 14295834821) (lf 14295834821)) (lf 909361) (lf 100064886702120)) (node (node (lf 12215181474) (lf 8265123239698251857992) (lf 12215181474) (lf 12215181474)) (node (lf 16040714443) (lf 7969849215037097885734) (lf 16040714443) (lf 16040714443)) (lf 2105581) (lf 123153758814219)) (node (node (lf 3288719401) (lf 138001863180296) (lf 3288719401) (lf 3288719401)) (lf 52232909905995) (lf 3260711) (lf 123158724870216))))) (node (node (node (node (node (lf 286725) (lf 116561923440716) (lf 286725) (lf 286725)) (node (lf 4362477609) (lf 1130485979237498892) (lf 4362477609) (lf 4362477609)) (lf 12765696389844702937114) (lf 3195179)) (node (node (lf 1695889) (lf 864785693569187884) (lf 1695889) (lf 1695889)) (node (lf 69823350956087) (lf 101166210834470) (lf 69823350956087) (lf 69823350956087)) (lf 16577798375) (lf 3441003)) (node (node (lf 990879889287708812) (lf 954863183674900534) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14295801989) (lf 118759604551688) (lf 14295801989) (lf 14295801989)) (lf 958515) (lf 136347495235595)) (node (node (lf 26940786663461) (lf 1008916276150272072) (lf 26940786663461) (lf 26940786663461)) (node (lf 794703) (lf 7969786166841337839658) (lf 794703) (lf 794703)) (lf 1810621) (lf 136347898544139))) (node (node (node (lf 1597603) (lf 136354475212896) (lf 1597603) (lf 1597603)) (node (lf 1387172460461703204) (lf 1130525562193559572) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 14832804045) (lf 3359035)) (node (node (lf 10805715085) (lf 1008900881645305900) (lf 10805715085) (lf 10805715085)) (node (lf 175926223028272) (lf 1130534359763107882) (lf 175926223028272) (lf 175926223028272)) (lf 136904835915977) (lf 3449251)) (node (node (lf 1318945) (lf 954873077803057210) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 8560262109091584475156) (lf 57730333745161) (lf 57730333745161)) (lf 1859795) (lf 116553870114827)) (node (node (lf 58827831894059) (lf 1035940071595622476) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 1044942878038360132) (lf 14698569923) (lf 14698569923)) (lf 3252619) (lf 11543199788))) (node (node (node (lf 13221798021) (lf 100059450884136) (lf 13221798021) (lf 13221798021)) (node (lf 135802505339063) (lf 1130493676758532122) (lf 135802505339063) (lf 135802505339063)) (lf 6510288929) (lf 3195211)) (node (node (lf 1220629) (lf 954875276826345524) (lf 1220629) (lf 1220629)) (node (lf 141300197630113) (lf 1130525565012131902) (lf 141300197630113) (lf 141300197630113)) (lf 7315742765) (lf 3506559)) (node (node (lf 11208532131) (lf 123152416636986) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 828753601907441700) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023655) (lf 105562444922938)) (node (node (lf 11068532859376786292772) (lf 1117012562409242714) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1827033) (lf 3293453) (lf 15435874356))) (node (node (node (lf 9887652990688889487364) (lf 116555346772008) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16644571321) (lf 138001058627616) (lf 16644571321) (lf 16644571321)) (lf 15638225093) (lf 3473755)) (node (node (lf 50031738707987) (lf 981884780365168694) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 855774093314916360) (lf 15235375299) (lf 15235375299)) (lf 69826438324303) (lf 15033171979)) (node (node (lf 94569074278532) (lf 9150593972437638709312) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854107422429315212) (lf 828759099599880230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056315) (lf 112157300195339)) (node (node (lf 3288719399) (lf 137998104625160) (lf 3288719399) (lf 3288719399)) (lf 15101272277) (lf 3244315) (lf 109964048269376)))) (node (node (node (node (lf 548883) (lf 136353133035596) (lf 548883) (lf 548883)) (node (lf 105564995944592) (lf 1130494775330652172) (lf 105564995944592) (lf 105564995944592)) (lf 9224371956933029675210) (lf 3375405)) (node (node (lf 113260302041226) (lf 9150485875051465343020) (lf 113260302041226) (lf 113260302041226)) (node (lf 69823216705583) (lf 1130525563401519142) (lf 69823216705583) (lf 69823216705583)) (lf 16040911015) (lf 3375473)) (node (node (lf 990895282853150860) (lf 1008906380545622070) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1892553) (lf 1044953867785797640) (lf 1892553) (lf 1892553)) (lf 974899) (lf 94561490010123)) (node (node (lf 57727649128487) (lf 1117002667207360584) (lf 57727649128487) (lf 57727649128487)) (node (lf 794697) (lf 8560262121186212380714) (lf 794697) (lf 794697)) (lf 69826975096895) (lf 475176))) (node (node (node (lf 1409359877) (lf 1032298) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 1130493676490096662) (lf 1499191) (lf 1499191)) (lf 69825498701915) (lf 3522875)) (node (node (lf 1543675923) (lf 1116987273641803820) (lf 1543675923) (lf 1543675923)) (node (lf 106115691421857) (lf 1130514568956166192) (lf 106115691421857) (lf 106115691421857)) (lf 59930564976683) (lf 3219847)) (node (node (lf 12953329823) (lf 1008918473160097850) (lf 12953329823) (lf 12953329823)) (node (lf 128107668906181) (lf 1044936278686892054) (lf 128107668906181) (lf 128107668906181)) (lf 991349) (lf 7113965579)) (node (node (lf 90068884532267569981440010) (lf 981901274113589332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486623812) (lf 8560262132181328658494) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3482023) (lf 116559775957036))) (node (node (node (lf 1188989886728839172) (lf 105557411708968) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 105015642841239) (lf 101165405528090) (lf 105015642841239) (lf 105015642841239)) (lf 9445746397716005191840) (lf 3178833)) (node (node (lf 116558232961156) (lf 116556688949300) (lf 116558232961156) (lf 116558232961156)) (node (lf 9445602263833815416992) (lf 1130525565817438282) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1941709) (lf 11543863340)) (node (node (lf 11476983971) (lf 8456585274) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 8781397866791225835556) (lf 1679437) (lf 1679437)) (lf 13872496543863466164312) (lf 7114014731)) (node (node (lf 97318390292621) (lf 1117015861346893920) (lf 97318390292621) (lf 97318390292621)) (lf 1827027) (lf 3260687) (lf 12214288438))) (node (node (node (lf 13758505101) (lf 8456585256) (lf 13758505101) (lf 13758505101)) (node (lf 11585104751532957909034) (lf 1130534359092019232) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15637979301) (lf 3211615)) (node (node (lf 10404369013426299748362) (lf 100064014319670) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11953832472922519257092) (lf 792724797103849480) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16040902862) (lf 16643981323)) (node (node (lf 56628540153895) (lf 8043699260418551283784) (lf 56628540153895) (lf 56628540153895)) (node (lf 778319) (lf 855785095410728998) (lf 778319) (lf 778319)) (lf 1007675) (lf 1117009265149542484)) (node (node (lf 4228243499) (lf 137999446966280) (lf 4228243499) (lf 4228243499)) (lf 16711950553) (lf 3178785) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 14227947604) (lf 1204357) (lf 1204357)) (node (lf 12886352016) (lf 1130514566540247052) (lf 12886352016) (lf 12886352016)) (lf 9224371956382669815962) (lf 3375413)) (node (node (lf 3288473613) (lf 918828890439909420) (lf 3288473613) (lf 3288473613)) (node (lf 11732696719070832541742) (lf 101166479269930) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 7047274537) (lf 3359091)) (node (node (lf 14966595743) (lf 918839882200645690) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 8560027917512914272268) (lf 1646665) (lf 1646665)) (lf 111830139851395718072385586) (lf 1116987273641295883)) (node (node (lf 57727112224777) (lf 8486484170782192386124) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107603027) (lf 8191210149419573297200) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902398014) (lf 14227767336))) (node (node (node (lf 2483134469) (lf 1008900880973791272) (lf 2483134469) (lf 2483134469)) (node (lf 65425170161703) (lf 101165137092630) (lf 65425170161703) (lf 65425170161703)) (lf 1576329145188302926) (lf 3350935)) (node (node (lf 10134659219) (lf 100064014286900) (lf 10134659219) (lf 10134659219)) (node (lf 106115691323553) (lf 1130534360165761072) (lf 106115691323553) (lf 106115691323553)) (lf 109412288176133265261609034) (lf 3441021)) (node (node (lf 15101075617) (lf 1035944469373550650) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 828753601236353050) (lf 58829979623499) (lf 58829979623499)) (lf 8121147495) (lf 8456142859)) (node (node (lf 11476942986) (lf 1035944470984310868) (lf 11476942986) (lf 11476942986)) (lf 121510599237829) (lf 3227913) (lf 11543593004))) (node (node (node (lf 221195) (lf 126450682773544) (lf 221195) (lf 221195)) (node (lf 9076653869361651925142) (lf 1130514567479771162) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1859683) (lf 3375445)) (node (node (lf 18656706583) (lf 123152416636980) (lf 18656706583) (lf 18656706583)) (node (lf 6644392003) (lf 1130531064315183192) (lf 6644392003) (lf 6644392003)) (lf 7449960551) (lf 1138746)) (node (node (lf 15235113123) (lf 9150485886046581620800) (lf 15235113123) (lf 15235113123)) (node (lf 7315497029) (lf 7010555471708161441828) (lf 7315497029) (lf 7315497029)) (lf 141303956300009) (lf 9329164346)) (node (node (lf 130303739076749) (lf 16845283336) (lf 130303739076749) (lf 130303739076749)) (lf 1108007568621060246) (lf 3162391) (lf 12214681654))) (node (node (node (lf 112711552835717) (lf 94566456131628) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559213) (lf 138001058660388) (lf 12953559213) (lf 12953559213)) (lf 129757540286628) (lf 3342687)) (node (node (lf 10805797005) (lf 8265006136212335362102) (lf 10805797005) (lf 10805797005)) (node (lf 14295802051) (lf 1044926379994693640) (lf 14295802051) (lf 14295802051)) (lf 7449976881) (lf 94567328481320)) (node (node (lf 10847144912193109426215) (lf 918844283602698312) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7449862223) (lf 999900283486847014) (lf 7449862223) (lf 7449862223)) (lf 2056429) (lf 1117012563684425818)) (node (node (lf 7449600047) (lf 138000520839176) (lf 7449600047) (lf 7449600047)) (lf 136904298930377) (lf 3326241) (lf 12885934144)))) (node (node (node (node (lf 1335435) (lf 136354072559706) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 1130488178797658132) (lf 3959873587) (lf 3959873587)) (lf 1810651) (lf 3522869)) (node (node (lf 139273) (lf 954857687458938924) (lf 139273) (lf 139273)) (node (lf 105565935550622) (lf 1130514568553513002) (lf 105565935550622) (lf 105565935550622)) (lf 7047028777) (lf 3252619)) (node (node (lf 12819095703) (lf 105560230330426) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 8560081960708442816524) (lf 48933166948361) (lf 48933166948361)) (lf 2023603) (lf 3892740107)) (node (node (lf 10920940892388331913224) (lf 8486511192379956658252) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14295916691) (lf 972881985465417790) (lf 14295916691) (lf 14295916691)) (lf 141303889002688) (lf 868392))) (node (node (node (lf 11074117765) (lf 116553870114856) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091763) (lf 1130525562327777302) (lf 105015777091763) (lf 105015777091763)) (lf 1843297) (lf 3522881)) (node (node (lf 10403111059) (lf 1008911876090232884) (lf 10403111059) (lf 10403111059)) (node (lf 106115557105825) (lf 138004682702958) (lf 106115557105825) (lf 106115557105825)) (lf 109412288176132714901618730) (lf 3359103)) (node (node (lf 2885984291) (lf 119853881704506) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 8560262112390119358490) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798647) (lf 1008906381418037302)) (node (node (lf 59926672416811) (lf 1008926170412744794) (lf 59926672416811) (lf 59926672416811)) (lf 972894631594852500) (lf 3178765) (lf 13422362676))) (node (node (node (lf 1269899) (lf 105560230330408) (lf 1269899) (lf 1269899)) (node (lf 136902151184567) (lf 1130493677161185312) (lf 136902151184567) (lf 136902151184567)) (lf 1859779) (lf 3178841)) (node (node (lf 12282159251) (lf 8456585268) (lf 12282159251) (lf 12282159251)) (node (lf 15235326147) (lf 1130534363923857512) (lf 15235326147) (lf 15235326147)) (lf 8523735143) (lf 14227767307)) (node (node (lf 29140078370853) (lf 954868682575216704) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793800333) (lf 8560262117887677497380) (lf 121509793800333) (lf 121509793800333)) (lf 1153058410315186360) (lf 1035937874786959432)) (node (node (lf 8707709976289488486540) (lf 138000521404464) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 66526426865737) (lf 3293463) (lf 15033172026))) (node (node (node (lf 385035) (lf 94565114003500) (lf 385035) (lf 385035)) (node (lf 35738356244535) (lf 1130534359360454692) (lf 35738356244535) (lf 35738356244535)) (lf 108203214782563847118798886) (lf 3424615)) (node (node (lf 12684894349) (lf 8265060179407863906358) (lf 12684894349) (lf 12684894349)) (node (lf 13490495621) (lf 972874282441244680) (lf 13490495621) (lf 13490495621)) (lf 860209) (lf 9328607272)) (node (node (lf 15436406946) (lf 981894677043822664) (lf 15436406946) (lf 15436406946)) (node (lf 1827023) (lf 8560145025396877279270) (lf 1827023) (lf 1827023)) (lf 2105565) (lf 123154631475296)) (node (node (lf 4362477615) (lf 138002265882632) (lf 4362477615) (lf 4362477615)) (lf 52232909905947) (lf 3309863) (lf 126457259802696))))) (node (node (node (node (node (lf 548869) (lf 123158993305676) (lf 548869) (lf 548869)) (node (lf 3288670225) (lf 1130488178260787212) (lf 3288670225) (lf 3288670225)) (lf 12765696388194831515674) (lf 3244331)) (node (node (lf 1302667) (lf 864785694911365164) (lf 1302667) (lf 1302667)) (node (lf 69823350956079) (lf 138001058676774) (lf 69823350956079) (lf 69823350956079)) (lf 15638257831) (lf 3457387)) (node (node (lf 990895282853200020) (lf 954863185017077814) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 7822338331541218279556) (lf 127555697704968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007735) (lf 136348770959400)) (node (node (lf 22542605918217) (lf 1035937872572366920) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510190665) (lf 8560081977201117233194) (lf 6510190665) (lf 6510190665)) (lf 1153058959399813308) (lf 136348771008632))) (node (node (node (lf 873787397950750852) (lf 15033417824) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1387172460461703188) (lf 1130534358286712852) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1810645) (lf 3391803)) (node (node (lf 11879456909) (lf 9150593961442522431532) (lf 11879456909) (lf 11879456909)) (node (lf 175926223028256) (lf 138001058758704) (lf 175926223028256) (lf 175926223028256)) (lf 16712016073) (lf 3473785)) (node (node (lf 158333969637392) (lf 981894675969933370) (lf 158333969637392) (lf 158333969637392)) (node (lf 14564270277) (lf 6272631657866327261206) (lf 14564270277) (lf 14564270277)) (lf 1859763) (lf 119856096297012)) (node (node (lf 90067113590792198824411146) (lf 1117004865827848268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 1071964475802632260) (lf 14698569875) (lf 14698569875)) (lf 3318163) (lf 105564659515436))) (node (node (node (lf 1188972292932182020) (lf 864791188308672552) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 101717107859607) (lf 1130494776270176282) (lf 101717107859607) (lf 101717107859607)) (lf 141302345490593) (lf 3260747)) (node (node (lf 1243039678052057092) (lf 981901273039798324) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9445602264933595545776) (lf 1130531062570352702) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 893005) (lf 3539327)) (node (node (lf 11476967587) (lf 123153758814266) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 7010510435711887654948) (lf 927853687049044106) (lf 927853687049044106)) (lf 16577781943) (lf 112155286781963)) (node (node (lf 11068532859376786292748) (lf 119855224012890) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14967054487) (lf 3162383) (lf 868404))) (node (node (node (lf 9887797105876965343236) (lf 119853881704488) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638576115755) (lf 1130507970812559392) (lf 34638576115755) (lf 34638576115755)) (lf 15906660549) (lf 3490139)) (node (node (lf 1270046982567772170) (lf 1008906378532044854) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1613893) (lf 972867685371379720) (lf 1613893) (lf 1613893)) (lf 69826438291535) (lf 15033524320)) (node (node (lf 1368103) (lf 1008911878103760960) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 7010555472807673069606) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1040507) (lf 112159515033676)) (node (node (lf 4228259887) (lf 137998641561608) (lf 4228259887) (lf 4228259887)) (lf 14564368585) (lf 3277083) (lf 112163071557696)))) (node (node (node (node (lf 548899) (lf 13691240524) (lf 548899) (lf 548899)) (node (lf 12886352044) (lf 1130496974353940492) (lf 12886352044) (lf 12886352044)) (lf 9224371956933029675162) (lf 3457325)) (node (node (lf 1187857) (lf 900814491930394668) (lf 1187857) (lf 1187857)) (node (lf 11732417495893935570990) (lf 1130531060959739942) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 9076870068535266394278) (lf 3408241)) (node (node (lf 10805829787) (lf 1035927978309894198) (lf 10805829787) (lf 10805829787)) (node (lf 1892547) (lf 1071975465952673800) (lf 1892547) (lf 1892547)) (lf 1007699) (lf 94567328546860)) (node (node (lf 57727112241161) (lf 954875278302806092) (lf 57727112241161) (lf 57727112241161)) (node (lf 598033) (lf 855785096081817648) (lf 598033) (lf 598033)) (lf 69826438225983) (lf 12885426216))) (node (node (node (lf 2483101701) (lf 16644030584) (lf 2483101701) (lf 2483101701)) (node (lf 34638307680295) (lf 1130494776001740822) (lf 34638307680295) (lf 34638307680295)) (lf 69825364451407) (lf 3244351)) (node (node (lf 1812111379) (lf 94566456573996) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389105) (lf 1130525564072607792) (lf 106115691389105) (lf 106115691389105)) (lf 61030076801067) (lf 3375485)) (node (node (lf 15100813471) (lf 1035940071326974010) (lf 15100813471) (lf 15100813471)) (node (lf 127557845983428) (lf 8560262110191096102934) (lf 127557845983428) (lf 127557845983428)) (lf 958549) (lf 9329000500)) (node (node (lf 94569476931722) (lf 1008922871877861460) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544308434414017740820) (lf 8560262138778398425162) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3383707) (lf 119858310889516))) (node (node (node (lf 1188989886728896521) (lf 112155286781992) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 105015642742935) (lf 138001058578458) (lf 105015642742935) (lf 105015642742935)) (lf 1153045214564941984) (lf 3211601)) (node (node (lf 1237015) (lf 119853881704500) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1130531063375659082) (lf 1597507) (lf 1597507)) (lf 1941677) (lf 1138740)) (node (node (lf 12013854883) (lf 136347898544186) (lf 12013854883) (lf 12013854883)) (node (lf 5167996997) (lf 7010528450110397169700) (lf 5167996997) (lf 5167996997)) (lf 1693419988264583272) (lf 9329000506)) (node (node (lf 95119232770189) (lf 1117019159479009382) (lf 95119232770189) (lf 95119232770189)) (lf 1728663) (lf 3293455) (lf 109963377180726))) (node (node (node (lf 112711552868493) (lf 864785690750517292) (lf 112711552868493) (lf 112711552868493)) (node (lf 11585104751532957909018) (lf 1130494776941264932) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 129757943185604) (lf 3244383)) (node (node (lf 14698111123) (lf 7527136373262611120182) (lf 14698111123) (lf 14698111123)) (node (lf 11953868503918762827780) (lf 101166210138120) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1958094) (lf 16644137080)) (node (node (lf 10846928735012546469922) (lf 8265060189303468556360) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 909391) (lf 882806693175001126) (lf 909391) (lf 909391)) (lf 2056411) (lf 1008926172627337306)) (node (node (lf 7449468971) (lf 137999715434504) (lf 7449468971) (lf 7449468971)) (lf 16711885001) (lf 3211553) (lf 126456722931776)))) (node (node (node (node (lf 1335429) (lf 136353669906516) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 1130525561656688652) (lf 1466419) (lf 1466419)) (lf 15101305051) (lf 3391797)) (node (node (lf 139277) (lf 8265096202707324796972) (lf 139277) (lf 139277)) (node (lf 106115691372703) (lf 138001058709546) (lf 106115691372703) (lf 106115691372703)) (lf 66527500754985) (lf 3391859)) (node (node (lf 10671579287) (lf 954868679756480570) (lf 10671579287) (lf 10671579287)) (node (lf 5973286981) (lf 828753600296828940) (lf 5973286981) (lf 5973286981)) (lf 2056439) (lf 1116987274916986924)) (node (node (lf 57727649128457) (lf 981896876067078220) (lf 57727649128457) (lf 57727649128457)) (node (lf 1745107) (lf 8560145030894435418160) (lf 1745107) (lf 1745107)) (lf 17249018081) (lf 14630469672))) (node (node (node (lf 4630618117) (lf 1035922479140667432) (lf 4630618117) (lf 4630618117)) (node (lf 65425170161687) (lf 138001058545686) (lf 65425170161687) (lf 65425170161687)) (lf 15101321435) (lf 3375425)) (node (node (lf 10403094675) (lf 7114014772) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744817) (lf 138001461477438) (lf 141300197744817) (lf 141300197744817)) (lf 109412288176133265261609002) (lf 3473789)) (node (node (lf 1008911880453079184) (lf 116555346772026) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979639883) (lf 7010555466210603302938) (lf 58829979639883) (lf 58829979639883)) (lf 8121147447) (lf 9329164340)) (node (node (lf 1417261) (lf 116556689129556) (lf 1417261) (lf 1417261)) (lf 119311307415701) (lf 3260681) (lf 136350985551916))) (node (node (node (lf 352267) (lf 7114014760) (lf 352267) (lf 352267)) (node (lf 9076626847213796245654) (lf 1130525562596212762) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7181492323) (lf 3391829)) (node (node (lf 152835740327954) (lf 1117015860944044084) (lf 152835740327954) (lf 152835740327954)) (node (lf 1614019) (lf 1130534362850115672) (lf 1614019) (lf 1614019)) (lf 8523735147) (lf 12885426187)) (node (node (lf 8338730055520019054755) (lf 918839884214009920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167947789) (lf 7969786163542802956324) (lf 5167947789) (lf 5167947789)) (lf 141303956054201) (lf 918839882200645643)) (node (node (lf 6936768500368374268044) (lf 137998776573974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1777753) (lf 3211543) (lf 12214845494))) (node (node (node (lf 13758734477) (lf 819749697295401004) (lf 13758734477) (lf 13758734477)) (node (lf 1581245) (lf 1130507971080994852) (lf 1581245) (lf 1581245)) (lf 129757942939812) (lf 3514795)) (node (node (lf 10403094669) (lf 864791191127326774) (lf 10403094669) (lf 10403094669)) (node (lf 117111747322053) (lf 1071947978161569800) (lf 117111747322053) (lf 117111747322053)) (lf 909417) (lf 3489988619)) (node (node (lf 10847144912193109418018) (lf 954873079279550536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1695947) (lf 1044936279760633894) (lf 1695947) (lf 1695947)) (lf 2056413) (lf 119856096591962)) (node (node (lf 1450033) (lf 16845832200) (lf 1450033) (lf 1450033)) (lf 1117015867454554312) (lf 3178789) (lf 112163608428616)))) (node (node (node (node (lf 1597579) (lf 14630764634) (lf 1597579) (lf 1597579)) (node (lf 12282388643) (lf 1130491477332590612) (lf 12282388643) (lf 12282388643)) (lf 15101305045) (lf 3359031)) (node (node (lf 3288604689) (lf 8265123224305089069100) (lf 3288604689) (lf 3288604689)) (node (lf 12819284126) (lf 1130522265135022122) (lf 12819284126) (lf 12819284126)) (lf 66527500509225) (lf 3375481)) (node (node (lf 14966579351) (lf 1116998268757737530) (lf 14966579351) (lf 14966579351)) (node (lf 7047159881) (lf 8560262104693537964044) (lf 7047159881) (lf 7047159881)) (lf 2056419) (lf 9328607284)) (node (node (lf 1400875) (lf 1008918473831350348) (lf 1400875) (lf 1400875)) (node (lf 1794259) (lf 1044939579503476798) (lf 1794259) (lf 1794259)) (lf 3187075) (lf 16643981352))) (node (node (node (lf 13221601413) (lf 119852807651368) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957911) (lf 1130531059885998102) (lf 101717107957911) (lf 101717107957911)) (lf 6510338137) (lf 3547567)) (node (node (lf 12013723795) (lf 105560230330420) (lf 12013723795) (lf 12013723795)) (node (lf 106115288670369) (lf 1130511271360757822) (lf 106115288670369) (lf 106115288670369)) (lf 1941613) (lf 3383707)) (node (node (lf 2886000675) (lf 1117012562409111610) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 828753601639006240) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16712130791) (lf 1035927979182309430)) (node (node (lf 24741897609229) (lf 9150593986731289870426) (lf 24741897609229) (lf 24741897609229)) (lf 990909030104334484) (lf 3195149) (lf 13690830900))) (node (node (node (lf 1400971) (lf 105561572507688) (lf 1400971) (lf 1400971)) (node (lf 12886417590) (lf 1130494776672829472) (lf 12886417590) (lf 12886417590)) (lf 1859747) (lf 3277145)) (node (node (lf 12282224791) (lf 864791188308705334) (lf 12282224791) (lf 12282224791)) (node (lf 1663171) (lf 747687700647411720) (lf 1663171) (lf 1663171)) (lf 8523735119) (lf 14228217940)) (node (node (lf 10773096719422698307588) (lf 981890278997311552) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 130305886822541) (lf 8781623046772594769956) (lf 130305886822541) (lf 130305886822541)) (lf 1153058410315055288) (lf 1117002668079775816)) (node (node (lf 8707709974640019669132) (lf 138001460928574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 66526963769417) (lf 3326231) (lf 868410))) (node (node (node (lf 1216014783430656010) (lf 94566456180780) (lf 1216014783430656010) (lf 1216014783430656010)) (node (lf 35738356244527) (lf 1130496976098770982) (lf 35738356244527) (lf 35738356244527)) (lf 15638257891) (lf 3457383)) (node (node (lf 14832377997) (lf 918834386655871030) (lf 14832377997) (lf 14832377997)) (node (lf 14295867589) (lf 1044931877552914440) (lf 14295867589) (lf 14295867589)) (lf 1657385143260479536) (lf 105557411561483)) (node (node (lf 126456052375714) (lf 981894678385999944) (lf 126456052375714) (lf 126456052375714)) (node (lf 1958095) (lf 8560262118987189125158) (lf 1958095) (lf 1958095)) (lf 2105533) (lf 1117019160754192486)) (node (node (lf 35737416605737) (lf 138003608223752) (lf 35737416605737) (lf 35737416605737)) (lf 52232909840411) (lf 3457321) (lf 13422641224))))))
set_option maxRecDepth 524288 in
private def p23679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0c2bc85730b420a6c14f82a1048221b4166808d01ea316c6148a97154e293c0f7805518df0da40518c2a98532a9c53a81b9152d16a635585d48b43168402d8c710706048408e8119022616a402b81ef18de30a40bd8241183131be5398a2d148a297453d809f06ea313a614c38300b631c42d085a903de015c0898121106e298c557837513ea302e0178099008e21ae03f8c290b6120de27d83828c8f09040bd45a982f6090454b45a18af215d402d8c7103b20e0c2b780170042009462385a918b6020c0458121022601e41a5834d0b42047441b45a18042311c09c85790aea31c40ec805703de21ac60585a114962abc55680b106ea0ffc258833f0c8e03a2632c68b0bcd16860c881b913fa07bc02b856f06e612c445081a90c0a16842e4807f013e290c1ff8a6a981729cc5228a5d14f629e4058809f1815316e14f824114ea3066553819113ed21ae2bc857518e20764435829f0482093c51b486b8042311c012856f0116048408e834b146628b45148a3b147a06e425883ff114120de62d8a308b5315e42ba805b18e207641c185a9048205e441b886b10922a5a436c5790ae6020c0528c1890d721ac42ac4dd10d921260d1885909c2215241bc8391076138441b45a98042311c012805b18e2059c2b7827b05320a7c150808b02420474089834b0b5228cc5188a2b147a28b40f4805718c916a62bc857503b2316c63784b10b522122637c1ef00ae2ab453c8a69159a31960dc809f06ea30aa2d4c56f0aca12c441c885710ce21b410e853b047218842d4862704de0ffc53d81b9155d316e5308a9314922a8454e809f03d201540588c0b86ea316a1c1c5790aea0e0c632805b181601bc63781d918e305340da4c6f80de30f455e4c6b8542049a61ec2af04820a62037cc0b14fa2a440378187140501be6058a7d152204ec632805b00de0e0c6358ab5039a2a9402b81eb18de30f414f822d02de17e434e85cb011a0da403f4c3d870631940e68aa503d6015c0908adb184a01fc2e585a50bf230bc1168c3c98df31ac55a8c5914da02645014c3d987a0a62635cc0b14fa2a4409d8c6500b60e0c0db85790aea07dc0ec81b50042311c52d805518d631a404f8a6d18222af2635cc6500b601bc1b48c25011a048456d4c6983ca01fc61585cb0542169414c85f9045a05ba605cc65070606dc0e781d1154a2ad402b81e318d604840898adb14da309404f807f0b9616942fc8c0b152231a46158c2f18db0a84116829898d731941c181d1156a073c55281e300ae06dc635829b0542309a635cc650706074455a8c0b152231a60c58a0298170514605817a8b3f167c2ea80d298cb0e0c62f8c590af215dc6328c6782320422632c38318be30f414d4c5b87fe316a631c6ad0bc531861ff80e898bf15e42ba81dd03c2307e02f8c1e80df0e0c2bc85750102020c14d820b00de07740f08c1f828e06d2037c38301060a6c1058ab50542307c0428081036e15e42b9856f00de02941a482cd14062b441208059152207940c58c2698bb1ab42e44c5b81d2178c2d085c900fd316608982b505350e0e1c18abc8c8f179c345864698af17b40944c558162312a629c29b011a0a841b48c51824e01fc61485ec870730441c18ab5055e0a6c041820c9823044c608438398762a945368a03013e078c02b83830242047408c8adb1482296c6128c4f8162313603f8c4b8b9631262d285d901a50e0e0f18057053e0a6c12082a107062a42623c1191829311605a80e08707062c04f81270bda17c42cf85a50b8e16d403f8383009d310e068816f1883176c34585fa987f034402385d50d5616c261ec2af157930ee02f81b08b4f169c2fe4c398d821a0e3598682986f090c0704c35814e0842619c5fd00fe169c2e74c2d8ade30b2618c05d185930be09f816e985b02f40784c2b841201fc3088c298d56171a613c56f01460824308859f0b8e01fc1b58c22984b15bc1b88c2397d62b42610cc1d14f9307e041829e983b05140bd4c1b83161e22348c4ff0b5b16b43484c19859a0a6a5ddc5330b262eec2a64c17803200940b245af8d7a16bc357c6af0ae130562b78c1380ba03c2608c2b105352ef62998bbc981f148428b8c0d86260df41ea4c0b84822af2604c08b05350bde17b842507712fe65fc862482a30fa42af414f829e05442954bfb8a662fea603c6a1180b1acc30b45ab8d4616ac31d82a49807150c2cc825d0abd30060a5802697ff16bc31b4bfd8a76165230fc6bf0c3d2fee2b3859497f31afc30a4bdd844e18662b88bdd0c312fde29685508cb31a9432c46558caa198635f866097eb1a9430c4bf384ee161a5f8c46f0b020ee25f7c01500460c1a0d7c05f028e06ba5f6c2df17992fae030837705be0d2a5f4c5410ac12f9e13a858697cb1a2c2ed4be386ee2f86189847f090a14aa5efc089004d2f7635286b4829705240a5852a97b715042ad4bd9870202325ebc42106c52f5628c852507a92f4e29f85608cd71aac3354bd188420d9a5e7c0a9057e08525e6c06106ee0d125e5c9fd07fe27fa5e4c571054a1ac43598638978f10a413c8586978b1afc3574bc38ae2183c34986b6978310842c34bbf8ad60cd42034bbd8a9e164c5ddc69f17731afc35e4bb78a5a14dc2a84bb587360e7401344db89b2136c03f4bb382da06622a6c52d0a9926861c4838d1341) (q (ReplayFast.packedGroup 6 0x15942b986390c7618f435986a50c7e189c35186c704de14142868595085633b4216882b104615441eb844c94b3020c10a49d993d61e744ec8a4b0316291c0cb8a5919ae120c27549d993d633f44888cfd192e276411d879d0a46145c689825504ba20b43ef882b0f8e086c113861d0c7e1aa467c4d1399fa08ec3ce85790aee148c28b8d1304a6291c15f8187148a04240538cf69a2708ec1238a4e9a2302a410a4d0f8b621aac2ea80d499fb33f414d811d0242295c5278ced04c934363058d0b8ce61712684ca451a0f029c682c1d10419340e3458609035133fe62c8a4a992f1f1c67f8c971a03159441687df0fe20a0460d4cff992e1e7452789eb0322061c5258a47187a33f65288cfb905a1f7c14087f0992f27ac11d8a4f04ba03144ec879d105a1f7c37587c71056325c35986a119f3126c3144c978436276411d822d0f3a159430b8627044a09bc139815b02ba061c14681a9148e181c123869d1452176464b49c9985a272267bc1d1042133d62a78cf38ae21a8435986b099e3049c677cc490be117fe34985fe84771f7c11d87d5051620b2675c4ef14b532962bb8573089d2726045811b147a163c4e1c4ef148123560c88a44847708ec3ef46238af215dc041810f0c46083231bc2af053108ee11d87d48c5314cc2a7423b8c6e159410e823b02b218a414c89df194a22fa314c629156e0a7c08c8a4e8c5318a414f8629023204740908a5719da0982314c23b19c629443148aa9057e198c46a82608cc701742b7866301e12356067811b19da2b12331c5790aee008400a80b70c460592314c05d0af215bc2b9857503ee0b2c08780f101ea008400a8165036a0772311c1d1021918863598662847720b429d821d0f3a1594310853104de1894314862d0d7e1a9431f86150c461b1c112823b0472061c067816d11aa09844fb48d58aca2ff428f8575116610ac2b785170a42270c2168ceb139122ce25084708c4320b445988db11aa1594677862091ab087429d85650476033c4678bfd19de1b02467c56f119e145c290842b085a33ac46a48b38a76159429688b30a9e1a84677c6b30c4e3042459c51f0aea124423846378f3a1594459821d0c6d33b6215856f0a2e1484416881b085a208c675c3ed07a922ce3ce85651166086c31bc26f0c4a1afc31b8ce9840a0a92673c6a50d4533962e7807e99c729446168a3899c3316462f4cdf946e33766168a4e8caf1acc32b4cdb8a62336610d8226999b06d454c48f7854223dc666894c99af296c27d8a4a99ab0f941dd4cd390fa22bc140888499a323dc48e4ccf985e05bc6448a4892230abc52748f791ee09f4145896891ef244414088f697ff0a945ff8624999b0a1447444e988f213a2664c21b0449331e56083731591330602e81b0990f046414f4c85833e0afc07a8c87142206fc5394c2d822e30b2637c02b005a284c07b8a2298230874145826e8d7b1afc35e8bfa8ba7174c35685b2907729242588a5489a720dc2698a8f10762a1c0c589f697972f2c4f5483b987620ec28b8523053e134c5478257185a21b4379829b054231bc2774a8f891a13aa4edc38109dd20ee26981f70116047408984f3091a3212379c1e303ca29fa269c6f3106e3044269827b1076331c6648ccd0482276c4f88191032e29bc547804102ca00846604ccd906e32fc14f4ccb86e232a2664cc110af215dc0834cc78232311c14f8021002a09044f88165198b0644537483b8de620dc661856f106620ec60885770ae6022c1c0829f089e090441a842d1519330e2778836996302dc6234c69828a059260dc53119611bce41b8c11187615e42bb8c9d0de60054623886d183631a4659803d021130de08e8c368de730ec3798c4710da20dc6088c9d09a609ec60d8c690316063465989d5140233062bc85770aca14843dc8bbd0f6e156408380cd08da0ee260dcc1b13e531a609f8cbd18d11bce41b86f3197f022c27746f3804220dc6088c9d03ca0a6c150816519661bcc6158cbd86d213ba658c21b1949325e06880b1015a2872273c5cd0bf601fc273817698bb06a403f8c5d0c09180e3558602990f32c464b8a0e90ab15bc424cbeb153916960f4807f0b9616942fc813f190e31a423c884910a932ee02f81b1036a06dc09c8c6899731a742fc4cb781a228c265ac09b012a2792659c185031627ba658c1c3037629c2657c5f1195b1a742da4cab8ade2fac4fe4c9583163252654cbeb1515328605580b11941329e051807e994b08945fc826e99471afc3124ca1988e291a64fc08b053d327604f809b13d9326e26e8968993314c41128c070a9d325e0dc8a0a992b00b40234c938a46145c0898c1104ae0a7a648c6ad0b7d2f161168c2e8d2b14542b88bc50d29323e356860498f331e42fc4c8d826a0b324a5c5c70d5616f24a4c94b09ae2522645c5cb00fd322609c81b4990f04fc0b84c858af215cc291851704ae0b3414c4c83804206d2553c22d154e0a62640c0f514c52a9e1588aa698ff15bc1b98c7797d62ab2616c05d1859319e0588c748b4320dc2d04647808e000c06845a18b422a9c2bc857704823044633829e8b4316840a2864718ed31f634e85d890bb217426b885e98f7176463cc69d0b9531de1c184fb154d31d603f85cb18e716942ec80d698b707a46154c29896228ea436c05500ae29222d0c05b18e2) (ReplayFast.packedGroup 6 0x13cc0328a410346163c4764a09810e30bc0b78c89146127266168119001228e40f8810f1456026403e85230a2e059c12d80e300f615e42b982cb1466062c151873b1391002608780091412026464e8a629413002403e80e300f6046c0458a090316061c5398ce114171a2c50d4a0980fa31bc0f885b88c8f021c617816f191229822dcc5b90ce617f40b7800b000a30fa004c07d0236021c5058c6f03e2282400485b90ce617f4617816f19122a822dcc5b90bba191a504ca0b18de07c403e810f0132024450480f7119e287c53080ad185e321662080d08013282c63781f100fa022c687868b0b9a17ec0b781750012321268fc3751849343e03e8a1a98f331e40ba4c6f80fa04640878c6f14ce026468780469417020c50582149a3315bc484828111c932965f58a689437176c06a4a0b821e061c67b807d0236022c04382a1143607c468c8d1f14e229ec46781b5141604e42778053194a29f42c782929a3f046c0e58aa10396022c041821109de07445528a0f06ea163c0298d1d80fe0a4c2e6868b0c61346e53081cb14b933de04180990122297467b8a089a3307c403e80e300f6043c08d808b19c21a2c2f986310526049c535858f1a2f13bc5364a1b80fa038c03d810f023604640458a6714ee02640e58a9919c21a2c2f9812680fb038c03d8119011615bc50d823300fa062c0c38aa914ee072c54c84ef159234562588d1397d62b0250dc0e300f6043c08c8c2d0af215cc5158a39013207c450d82cb18d6062c15189c90e860a2c3ac49c9985a043c515811914720a8c08d8a3d1a0230ac0db8cc11462068c4e48920943730b43118a050056046c51e8d01023228e40f8810f14560264682807f0b8e1aac2f685bd0106049c03282a1036e0832311cc2d023628f46808119147207c40878a2b0132341403f85c70d5617b42d880f7143600b402381870c45341602b80531462340e4678a049a0315bc1b88cfb97d628ea03ec10f023208cc6378a670132011c2d885b30d561ab42e385d50b7e33ec03e81e503d62aa454c8cc1119e06dc0328a1299f7046467d8a2319fb02b40694cfb8232043c533809902362b1407b8a1300a633e61b6807e98d72aa41198a328c47043c6168a2d145631ac3114ce183d604fc02b85cd0bf601fc0bb847909c613cc6704ceb811e02640488a43140e0afc6824ce1984a2b6a60fc0b100ae09a411980e70c2e31f42f2460b8ce6182a539ca73183e2a4a66cc13f194a0a3c149826919af163c6754ca58c5e18cc34e86730bf2173c0bb8c8580fe11e41ba84f11849306e60d8a5a8397051c0e54c1b84d22a9260cc34b1559190e34e864297ff02d461b48db855e0852467c05b039a06c245fc4ef152122de4a5807e903700f40e7814702c91a8e04c809114be03d4506469b815e02b45238c2d145d19e654982691551198e02f8c708397017c0e581b28c53024403280490c4f32b42e04617816203422cac269034d116608c829a82b7015c0d3407b847627640ad845900f506660cc85ff0d4d1166616805d0af2148c28b857501ea338422c82548aa314b431445058af215dc1068083014e127e60a80b70219056e24f815b14ea056c24f807b13b2330453887c70f6a3214680449f93b208ec24f8165185a148c28b8021028a311c12d449f80ba15e42bb856f002a010401e80f1021e043222cc25b18e22f3c0ee415b93b201743ce815902b601ec0878c1501ea008424f88dd02ba22ba0adc15b00f5070614082a482b71e740ca815b0a5a18a435186a50c7606440ac89d9185a017411d8125021e070460a80f50042127c660845902ba0aa445f8c85057e2a4a22cc9d900ba056408780f5182a008424f87b482b71e740c8815913b230b402e823b0aca01ec092810f182a03d401081c108b2057424f88af10fa22b40ad825d1109127e2bc8575036a077a22cc9d9185a08ec2b288dd11b622dc467825d117e0aa414086390c7a1acc31f86270d8e09bc28685948383148c28b825518b230620adc2810436306c137819117fd02ce24684f280f7276403d811b047614142a8825d054230b42b7882d10361f1c41581c10166056c51e40b3813220b429987df043614c43ce8565093e003400580b3015a336430e81270c7e17c4354869b0d3a18a428a8679092e116224fc23b045a33b20e0c56f103620b4535815b885a3294411407b847614142a8825d05422764616805d045a1e7429185170aca305405580b7105a1f7c37587c71056335c6768a1f01a2176c0e0868b00f632743048a63055e198c12d8a5d02b6057463881a914c10a363598626838300b410d85310baa176c355868b0b621824024849f0c521a8435986b10c2e189c2b8822504de09cc0e0815b051a06a2676c099024e034463e85f099af14142a889d90f8e1bac3ef882d185a1e742bc85650ae628ac04c8cd714660b2c0c8827b1835335e4ec8c2d1456017411d82a10f3a148c28b82af0cc6096c6718a2d051a056c0ae8c71024e28c468185f28c4b1a2c30445518a0a2764616823b0af2148c28b8573059a095408c86630a46145c4ec8c2d0476095412b879d188e00840be827b0aca15cc41687df0f8e086c13786250d7e1a7c2a8882b192f12842ae45518a6218a40ca8a748a0b1e7467d87f10a0a0a940c88d010f8d14162b7881b0fbe20b44ec8c2d0aee))) (q (ReplayFast.packedGroup 6 0x21c1348aa1036a06c44678139036e285c0b780910056019468585fc8bdf0a0442245b58106062c10a8aae81af08cc0f881150162020c06b85db0d1617ec323818b0b470854531428994ae0454521416984661f3414087d680fb004406780090ade148c28b8a4714be324c08a825b15122a3403e816902e715bc68c827d050a250203ec08b00fa22fa0b5c56f11e6258c145891880fb004452f8115151a033c6498a890012291c2b7858f00fa29fc134894102d30ffc654407d8022297c08a8a8d019e324c544858f03ea32240048a4700aa022c043856f036a06c40128147036e0d2c5378a8b07fe258c54382bf1502026c2f7401180fa0a24008816902d608b431b8a8682d701f41448011194233b20b4c28900fa00440458cc31501004609080990012022c043856f02e61a8c51285f10be61a7434585a30b6a17642e68c55008e062c0b5816914962abc02a80b100fe00441b882cf1831315600180d2944b02640934a0b8162034a351c173045a048404c80090c6e293c55d80b10d4629d45128c1e8d47002452780550132072c54b8c5503d633e20b9c0090d46282c5258a4f055e05ca60fc187005e011a144c07d00120a2460f8a0b14a1307e60f8289013207c42dc81870d4601f4004808b0ade282c03d8a4b148a072c2778a5b18df2fac41d4c1f8512002403e8a47141702c4676461384d20a3a144c07d14162a2460f8a0d0012291c03e8099010e049c50d85f3051209a43458a7f0c2606d40d888cf028e06dc5408a6f0322082260fc009148e015403e8099010e049c50d85f304d21a2c53f85c3036229c60db827e943702c4504c0551411282e0048099046629440588cf080fb0a8403e8a1b141528962cf85b09443021c09c813f1999286e004822d053208cc52880b10132286c677812894370494004822d053208cc0678123088a0f145614a0b854201f41168299151209f414287e29413039c62485e484ff00ac03241738012020c3518173042a292a0b9c6a302e6026402a86170baa176c355868b0b6217342fd8a59142209fc0158187008d1a8e04c818b03ca16e234dcaa5039629f20b9c09901061a6c02a86170baa176c355868b0b6217342fd81730316061c10a827f811629cc09f81eb00fe05dc63f847909e62ad203ec2a1024a00242bc8577021201f434d80550af215dc092800902121a6c30b85d50d5616c42ed868b0bf605cc0c3818b0bb21a742f280b104fe03a407383ff0d4629cc557819f024219e2351c8cf1a0e29ec5388121183e29da0b9c099011616e402381e503d607cc002802f14e605cc467847909e62a9234dc09900121a6c2dc81e503d6292c4678a488d3700240c581870d4509fe5058125013216dc13f869a8d473424525427f8bf615e42bb8125001204242b78beb005e001453c86a3031609fa351c099011616e40b981f103e611e456084f300dd1a6e2bc857700120424023818b030e272453c827f9a0e2ab203ec0090132033c2b78a4700aa02c430b85db0bb21a2c34e85cd0bca039c074807d1951060e018804880fb0154291851707fe2a34090825b151223dc13f833700fd002604580870ade04640878009141201f40c186a31512297c6658ce114fe33040da81b7004a0d2c54580590d360a8c5408a1b119e1a2c50685c300c91a6e66586a3024e33b42f9869b0d1628842e180f700ca28320c1c08b0cc6060c6828c6f144934162b7805700b22122512c663021e04646828a9914c202645128663011607d40598aa4944b289403f4d0f83da078c5544d058232022c04e8a2500fe302e0f681ef01662b22512c07d1412172c34e85d901a9060e331807d1412043c08d811901062b145358aa10132015c0f6818300fe171c2e586ab0d3a16f42f685d9024e034415082a3000602b45578a25041a03dc0db8065142d060e08d856f050501f6004810f023604642b7822d03062a345628a6b0cc62a8402b81ed183a29ec03e8c0b05070a0c56ccbeb15990a0e045837301662b6a03ec183023608b40048a8d183a29ec3318aa101c601ec04580870ade06540bd8ad9004a01f41a58adb09622b320c1c009021e046404580870ade060c3518a8914be32246658ce114fe33040da81b7004a051c1a58a6f1516016414186ad0b7e019450688cf15020a8c0f385ef832230aa141c5c90bde01fc141812699c30024071807b0116272454584b1117d332e015802d141a03dc5104c898ade332a0c1c08b030631be1ba84ef184912360fa8aa4830708b40c1848d183a15bc5f58a78987f198c60e8a70891b060c2464a1f8ade344a246c663045a043c08c808b010e15bc0bd8181004a0d2c5348ac1153a015c0f68c0b032a121c56741838cc608b4071807b021e046402c818309622a6453081f5183a29c460581950302121c5514183845a287c61f8183091a30861168c208307022c0c184f3028a29f261fc0590cc6043c08c808b01662b245368aa503da302a50fc17b030205142468a7d090e065456e4a098012038c03d8c2d145e198c51889c9147612c43118a40939315bc5f54623811602ca241c2a1042901f6045848309e50026071807b021e046c08c8c2d0116148c28b816704b601f40048a2b147228f404c81f11a022724682862300fe28142e385cb00561aac34e85bd0bf228240c38a2d039628c409f817708f2) (q (ReplayFast.packedGroup 6 0x33c0f981f51511033e54881f1159101f604e8011023a01f40048087019e2a4452d8ac915b6309402a807f0b8e1aac2fb84e7154a06d40d88139028e06dc53e8187005e057a273c00914b60154612807f0b921ab42f1856f04d203ac13fc3ff1845033e04e8011023a01f4004856f019e2a345628a5704fe2a8413484e706e62b62273c27f154204fc0048a5700aa15bc03f85c90d5a18140d6847b89622b6213fc00914ae015404580870ade06d40128139028e0d2c53d8acd030e00bc1b984e6819f02740088111023a15e42b7857304fe0b2c06784e908f6168c52f8a8915162a042c785b48b4717142d1818b030e29ca2e2c5730af2047408882cb010e15bc09c813b144206d4539858f14c22a742dac2a307fe258a2d1c37500aa01fc2e6868b0ce2172c34e85f90ae615e408e8111059605c40b7822d0b8a163c2d185b514d20ffc0b945c586ea2b041ff84dd0869168e2c785b50546168c0b945b580aa0dd42b7896311b6168e1ff8aac89d315cc2bc8011023a044416583750012021c5238a511486292c524858f03160a8c0da87590272236a067c5730af2004408e811104fe0b2c1ba800900ae033c5238a511486292c09f818b0546236a13fc375013a00242b7827f00f6291c63780090116021c0da88cf0396009409c8a07148a014c015818709cf01fc271c1710b8e11e435585b114dd09fe1ba809d00aa01fc067847b0b9a1a2c33885c70d5616f4008811d010e138c2c7843507fe2a740d888cf036e09fc50a44e380aa021c54c81b1119e06dc13f8a1289b7163c1ff843488f7022c043856f046b0cc41a58025036a2152067c09d0ade004408e837500aa01fc2e486ad0c0a19142e6868b0c622fac067422f8886251a067c05506ea15bc2b2822f151228844ef8ac107fe12c449e81a9138e0cfc1a0826b0b12033a117c56f0aca163c1348941052a25341ff83fd095e12ac54589e102d308d4117869481af12c449e401180fa00440048087145228bc51e805501ae34040b48a31036a00940a38a2d030e32fc52081f308f605c404d80911a0628ca23dc08b0a2e148423c847b147e0c4c19583d482e330cc0b841698022022c4e18011145e07ac03e8a3d1a02035c0048a2900aa275c2b78565139228ec1ff84b1138e24f42c4858f04d628e46498a2b013201fc2e486ad0c0a19140d4833f0682033e26582d305aa1a5203ec011023e28bc03e818b146632fc0048a29024228e40c38a2d039628c413480d700aa07c408a8a2b0132033c520856f035a18143568beb0b9228ec1b9807e819f15bc52084b119f501f6008811f145e048451c81151456022c03e89c301ae0024514805503e2026406785fd0ce6173c1b7807e819f07c40b7827d050a216203ec011023e28bc06b8009145201540908a3903e2045451580990a46145c12d808b0ade033c0b8847902d213cc5198a4117d628ec1b9807f0b8e172435586ad0b7a181403e8a3104d212c40d6416981ae00245148055147215e42b981f70596334465f8a4109c6236a06bc087027204fc0da8a30819f004408f81211472002451481151456026402a85230a2e096c04585790ae617f433985cf019e0b2c66884db1385033e08f8011022a28ac04c8009145201545178121147207c42fe86730b9e01fc2fc869d0c5e181c2e2808b00fa28c409f8269052206b427289c280fb002408f8a2900aa04545158099010e06c446781b704fe2812008c5230a2e033c008807d02d2168c13d825b01ae08cc27384e9016207c413d80cf0012191c09185b5117e04ec6214647846607c427384e90162045432346a38ade0dcc65245b584f600240918abb155e0afc35188de81af004403e81690b4608cc06785230a2e09ec12d84e709d207dc04d8cbf0b6a035c39d8ada81af08cc27384e904f615e42b981150596035a39dc05503e21cec550826910891cee04580870ade06d40d88025036e0d2c6158373159916d60f8823309ce026c65f84e900aa002404387cd0b6a163c1ba8d1c8b6b309c60d81b7036113a60f880090116021c1448ccf0bf21a743178cd70525139e11981f10012022c0c5818709ce290c1448a4f1496291415f81cb19d61cec66c8a4889cf061c0c5823303e2022c02a85b514c633dc68d813f04d223b4147862f0c621a7434585f909ce05dc2748a6c8b6b061c0c58233022a22fc2da8abb057e2aba45fc7cd04d229cc45f82bf02d623ec216812f11e922fe54b81cb14e9168e03e80110b46299c45f818b156e2aa415f8c18917f168c0088a67019e289445f8169025a00244798a5098ab12c454c48f38ade2fac56083ff10b5236e0f9809b00fe172c34e85f902e2135464d45a3819e004451288bf00fa00246498a430b4623cc0048a4300aa022c53282af14c6026c68b8a6306ea32ec2d28a608b47020c0c58a6511b6298a0b4c011019e00240b48a250b4629446498a42944b04540908a668b4705a4150807d0022033c0418a250316306464985a29833020c10a8aa8944b033c0088169117e0a8403e808b11e6289405880550ade02741b6807f0b921ab42f18beb18c22b02537c313062a012a34bc6b30d2e1452512c1f309de2b22479c07d0022033c0458c93053208b447981f31a2d23ce0588647990a191a45fcac5192629aa0b4c07d019e148c28b827b04b605a2351c05503e2) (ReplayFast.packedGroup 6 0x3b4134826b13be2b1456084b106820cfc4e3800f05a60b542c48237035108c6520823115910ce654c88551542136c5524231816209a4076407d81ca0024008866310da022c2b7807d0242047c2e28cbf17d608c419c85e30d5a172439d807e867303a407580b104d228e2118c08b002204842e280090cc621b42d1833900fd06ae0038048824728e451d81bd068101f60088663024632fc04585c5070607bc03e8c3d152d048e65f801100fa0a0c07280090cc621b403f8123187a04741c180090022198c436807f0b921ab432280e50ade06ac5f58231001a02c41a08a3a846300243518010835700443318a968247172435686450bc621b42b780eb01d20034091826915922fac1a08ac08247173434586711532298455086471549039600480110cc621b4045856f01ca04440898115107217143e6828300fe17242e686ad0d16178c30286450c6232fc5f581230c4609a42b28141159a27841fe858f129a08c414a414184d2159425883ff080206f44a681ab035a0cf44f1858b0281188e51e83ff1475048e56d83ff10890396008808b0ade048c090811f0b8a03943118beb01661cee6638269143629041b98a3a8c47198c05985a28b8b302c3318a9901660a22072c123023e0024008866310da022c2b7807f0b921ab42f1860517d602cc19c80e501ce002c05881ad18522902072c1230672172c34e85d9024210ac07282690b890ce62e5869d0bb2171c35585ed024200443318a99067229822d1c85506e62a9223dc2890eb1048e00480110cc621b43e6828308f6048c2d1838303de01fc2e385cb0d561a742f685d90c4628f439d8a6a8c47004433187cd001211ec09185a3070607bc141886d0ade0ffc5f58c4f1475168e311801088f7004414186630f9a0024436856f023a20e413481ed00fe172435685e30c0a32fc073800b034e06b40db85a308f62b6a2d1c0090022198c436807f0b9a1a2c318807d01060ffc422858f0b460a42141c08b0ade13bc68f8282908b15bc61148398ade2b145f583ff15811f3642a83ff15411d6654c81ef1591171606985c48e77049c63686168d47198c436807f0b961a742ec80d3146d10d62c784348c8f163c22184328c5f0edc1fb44ab805e0122118c4ab095e08c22fbc0830421168e150820c89d300443318009091b01ec1bac83b14b50d0625883408673002400886631492047c5188617143609f4093428983da123213fcc3d1575050e656865080fb0044045807d02862aa405985a0828701f4045814318fe13bc55a41438022198c03e8a9303da0024525826913ba21b4045856f0aca01fc2e486ad0bc618143228beb155a06f40598ab50962253449e81ad03560cf42c584010283050c0a0823789961a520dec1ed04d2003400780ed067206b203ec08b09de13a400480110cc621b42b785650b42139c03e81bd0022198c2d084e709d200242bc857304fe0a2411b8a4314c20b2c1348921123a12c42fb428986e60dd211bc11509d200442d0866309ce06f413f800910da01fc2e385cd0d561a2c30886310b46163c1448aa104d20a3c1168c1d046e29ea2d1c0090022198c43685a109ce01fc2e6868b0c6206f4149822d0522171c35585b109d209fc2d18c3f0b9f00bc0c880468b470024008866310da09a403d81a3183a235462d427f80120044331886d14da2a9460d811515b6309403f85c70b9a1aac34586110c620a3c6108237832206e410441bd8022198c2d084e709d20024436856f037a08dc52d8a6d1836044408a8a4115b602c4612807f0b921ab42f1827f01d908de004801109d2168433184e7037a15bc2d185cf095612c425783750bee08dc2fecbeb14a917de2b7858f0bee045465245f78ade2b621bac56f0d460dd42fb423784d215bc4a084e900120044331886d0aca01fc2e6868b0c620a5411685fd0c5e044408a823704620ff456c462f8cc615e42ba8c1d14ba07640dc887e846f272451d4231846e08c434a45fd8116021c2b7851f0aea278460e834906960bcc23a45cf90da15bc5308a4906de045403f8aa10b9a1a2c33884db1091168e43689d911ee08b42d18a6106de04446338a308b4715bc134894d0b1e168c2e786050d5a172403f86a30bef045456c45cf835607fc42b45a386e601fc2e486ad0bc6181427cc1ad0016039a0dec66310da15bc2b2807d944a299c52889df15922a64562811100fa28e403f80b10b921ab42f186050c8a287c25883ff06820b4c4e3800f01da0b542c481a904d606f434a44e98022198c04580870af215bc2b98575024a13bc2d082cb0b9e13a4151820515922a6427c8ac70b4600940a2834b03b22b0425888388b470044243817c89d3004404584ef0b4215cc2bc81250596173c33184e7001215d427485f714b62a942d181d9028a004433180091836296c0bd8abd045a091c1478a410c5e02c463945f780120044331886d0bee3142274c0090022198c4368a51159217dc03f84e9185517de26c84df12d1173e04584ef040608042e7885d1591173e1008203109a0804101808b09de0024008866310ba306a274c1910b9629dc274869d183a28e42ec822d0c2d1716562811f147116d62e3807e8b470a8c134887a89d329dc55b82471839139e68781e71531004604584ef0021057e134893a80fb15bc1b88d128023004408e807d019f)))) (q (q (ReplayFast.packedGroup 6 0x34490832115860f2c0698a3881d715bc1b6836b15b101f6003814100aa00242b784ef019e01fc2e6868b0ce201f45468a910b1e1ddc219844314be02a4046407d8ade2fac02a807f0b921ab4322814100fa0c8407581ab04d2250411b80550282172435685e304620f2c56b41ab8b9a1a2c33885c90d5a19140a0805511e61692075c31500aa01fc2e5869d0bf2172435685e3028215bc167800d001e0c4c076847902ee0a2c40f407d8b921ab42f1814100aa06ac075807c846f0d0447d407d8ade2fac2e6868b0ce217243568645028201542d288db0b1e10cc4bf843f00fa138c1c5833a80fb215454f833b064e0d3c54d4007828201542b7856501120da403e8ac513be2fac1bf8ac1019e12bc03f85c70b921aac35685bd0bc618143228927000e003400782d305aa03b44a48a9904d612c44e381a9067e162411b4949919e06c450981b706a601a2493c34106762a641a988cf142524862b78beb1582001c168804b157e063c0c38ac708da29da47dc58f159923ce2bb856f0aea236c2c78433070e0cec4cd8855119e0d8a46dcacd15420cec4678353142d01f60a0837f06d20154067807f06161734345867111b601f4190836902d210d451e83cb15a5236e1b48a8d086a2a4203ec1ab00f90c2e2e486ad0bc6050402a85a501d709a4075407d8ade2fac2e6868b0ce217243568645028201f42d282690616249a03ec3690112050402a843500fa2b341a08aa08357171c35585b1035521fe4e084d71379057e2b98577089e05042b78adb14da1694221815e828302740a0423589de12ba0a0c87f046a236c27784af06de05042d08aa903d223ca0a0c87f028215bc004843b0aee15cc47d8c59123b0f1422948fb846a21fc46d84ef095e0dbc2e288f291b715bc0a0800910fe10ec11a85770ae6236c257836f11f623dc42b83d3078a114c27d8055146602c45538c7491f7033c47948f78ade10ec2bb85230a2e15cc62c829b053e114c15783c704ad23ce0a0823500aa237e1e98c4f1471236e43f84ee91ab15bc45fc061069521fe1be814090bb252426e894c90af07a40f98a80846b027411a4849846612c447444f98bc6181427c475986de1826277884489cb16cc356864105d908d62b78beb04690cde18d8390846b08d4134814100aa1d641b4833707a628ec05880d30bb61a2c30484e501660dbc56844e594760da40f6827b0a46145c545825b027e08cc0d688ed09ca13bc5684337846a1d6413483370fbd20e6151891c8f9b013c657812a8eb308d40f6814100aa01fc2e485cb0d5a1a742f186050bb21d6427c83d3141628ea3acc23503da015403f85cb0d3a17640a0837d09de191e50583d3148105a602a81688b73021410844f984d207b402a84b109f108d60a085b90ade0de403082348b7316e41b785b903ea050402a807f0b961a742ec86470cc61a6e1e98a0b1461191e2dc8141045e191c34d81408e770f4c5058a2e8d4731ac06a8a328d37017c00485790aee15bc2b98575036206d40a381e106fa10ec04683c5014a114a323c05f02820024311c5770ade15cc1be843b011a0f140548452845f07d402a8a7f07a608ba2dcc14113b62b441b58aa500be31c4548827b019e01541e98169148116962e5869d0bf22a9402f8c71152209ec06780090d36061c09d81b502de0084116823301c229022d1c18b046616e213fc1e703e22a02117ca3102d302c41198c74828315bc5f5809d067205a456d8acd06e60504562822f151a09fc2d0422f867205a456d85a315420154274822f155d13a600484e90535168e02a800900be31c454681b5053e07cc09c8147045a29ec0c38c3302dd050619c816915b60dcc02a81f500fe172435685e30c0a19142d1866302822a822d1c33902d22b6c1b9805503ea01fc2e486ad0c0a2a342d18aa1096209a409f81ac8b4705a419c8adb06e601540fa807f0b4613ec55745a380be171c35585bd02d2015446781b114e2285a2c5c4fb1551136e16c80a706cd05a62b78beb02d112be1c18ac887fb00ac0344295857e2ae2148c085042908be0c585a482d30ffc04e833915a20ff468f805500120a442718a9d03de01fc2e485cb0b9a1ab434e868b0c0a17642fc863102d208bc560829f045a136a117cad104d2163c3aa808d045e02a427d8aac845f15dc2b9844f045e29a20b4c1ef00122a2c0b48ac1053e0a6c11685a282d32a2c09f81ef13c201542b282690b1e069c0d68295098a12bc0b444e380be31c40da8a8b004a04e40a381f314f201fc0c3802f09c50a461ff809d06722b4468f8055001202142c58a9d03de01fc2e585cd0d3a1a2c2fc8631052220e414f829b045a168c54582411571168e617818b15720abc556429187fe2b440f782690b1e0a4415084fb042a2ab22c5c08906720ffc5688d1f00aa002463881b51516008409c814703e629e403f81870b961a742fc816f045a038414f862304662b02274c2af1575136e12786170c4501f663881b5151a051c0f8807d14f5100604d809114210046008807e86730dfc27742838372134a072c47906fe13ca03ec07f030e00bc008c5cb195a012a004c09d0022022c2b7800917d602cc274400980120044331886d0116039403e8111022604542e2828300fe17242e686ad0d16178c30286450ce202cc2b78beb0aca0ce411881230162) (q (ReplayFast.packedGroup 6 0xce4014866306a215bc02e800901e202ac0b48349185a0a240238a3b153a015c625807f06d21d62023c3390052198c1a8856f00ba002407880ab02d20d24616828900b21234003807b0cc609aa014c1690672033c0148349185a011c200806e808f0ce406781690052017461683490ade0024078802101560c2c291851704b608241b58cc1036e01642b7805d001203c40558349185a01fc2e385cb0d561a742de85b10bb20cfc1178173199601945068047039e33120b9c05900fe172c34e85f90b8e1aac2de81b7000e01ec0c58c2b09aa05cc0b88175066a001409d823300d228b40e78a04845f28cc1178a80841315bc02e800901e202dc0558023185a138c27482088053001c52d835114962954523805906e6062c04d800700f601fc2e386ab0b6200a4514823309aa08da014c18b0136001c01480b5192a2872014c05f000e307c0238a45005200c40a3802705ae294a135c5cb0d3a1764069826b14810c2e0da830a891b0dac03f43fb87f61a52200ca8b0b4628ea1a4c0990136320420042d59a1e139c5494169800e01ec2b7833905aa12bc68a816905ab0ce400485770ade15d416a848d0cc605bc1a8806106920d2c26d808c891b15bc5f58339019e0b54004816f091913a65208a27154a2a44119802d027e0f1419f8ad70baa176c355868b0ba217ec0638177185e0eac23c818f15960c4c1948adc89c715bc02e800901e202ac616800700f601641b984b114fe28c411980d10bb61a2c2e6807f0132024453080f5141d08262b7805d001203c40558c2d154a2b6c19f80571a3e176c34585cd041201fa246c00700f6296c5238a5506a201641b981cb119e2914503813b030e024426a817084130264048820882df15e42bb856f02dd0d46003848c868328c46768a6085ab022419c80090ade0d04331828905aa03c401080b702fa2fac1a8443580fe10ce0bd85cb045a31ca1a8c6630512001c04e836900f6121c1a8805700fe171c35585b1086612c427b8ace886702745138add005a0c8c0244351954a13dc55143418672033c04e8089001215bc16a8c2d01e2008405581b517d60c2e1b4800700f60c2c02b807f0b961a742ec833f09622a2c1178a3a867f29041178a9086170da4044816b14fe28c402c823300fe31ec65b42d5813a0da4044800700f615bc52d8beb107629540e588cf036201645228a07036e01fc0178353129601a2135c4b1146108be11980d0841329b407a8a18837b07c453f416f80ba03c405b808d014e02a40864169800e00242b78a51153201740b4416b800e00242b78a55153a05a664180f0800f0274003415f854624620a0c17302d5048e02f807f0b8e1aac308823702e208b409c8173036606dc10440078246001a03ec26904662392037c56f18ed001e003833900fa168403784fb000e0ce403e85a100de057c02a8a8100fe00242e485cb0d5a1a7432285f902822a4c02f81b5053e29cc09c822d030e05ba0a0c56f17d62ab40a0805509620d0419f886705a2063c1c48aab15660ca44be407d80fa13ec19c81690cc611ec02a814100fa0b3c03f85c90d5a191430285e30b8e1aac2d880e3037905a619c807d059e01f427d8339019e015403f85c70d5616c403e8a91031608bc025832115ae0f2c0b48a40845f015403f85c90d5a178c0a0800301d106f64228aa5183606f41358389067501f60038339028201545548ab5045e07d402f8c7100fe2a042e5869d0bb20b5403e8aae85ab0f4c351407d80aa07d403f85cd0d1619c403e42d38b1612ba167c4fb095d09ae0a0805501da000c005804b0402069a117c56f0cf2138c55a415f819e215c03740d78de607ac5404007800e035c1b4836f06d602cc42240d781ae001c004829f049e08b461e827b059e198c169823481af0b3c003814100aa00242b785c500fe172c34e85d902be13bc06b84af158a2fac311822f1581035e3318141001215bc06b869b04d21d2c31140d78ade2a8456d8beb04d2035c566415f80aa0b3c00385c500fe172435686450cc605042b7856505aa057c4ef8a99095e2fac1358ac082bf0b3c00386630282038c004856f02be02a4046874b0eee163c60d415f8b9a1a2c338842b000e198c0a0856f02be163c4a0843304d2110c53042d589de0b3e003866300120b3c14f8c3d045a093c1bf838305a7015454b81ef00fe172c34e85d90c2e28da167c0070cc60dfc23d814100aa15bc2b2807f0b921ab432282cf13be2a642578beb06fa2b04562826b8962249c49e89c7067e0b4c16a826b0b120d4434a42cf800e198c1bf847b00aa01fc2e6868b0ce205042b7830b086a0b3c13484e3927a135c4a042cf86fa2a82003c4e3000e002447b827b059e08d2271c00706fe0e0c04480090c460b3e2718c590aee15cc22782cf09d1138e004829b055e316453242cf828215bc221887e846f31e403f423183d630ba117c56f00be31543b8407d828210d2003c12300fa001c02a837d09de033c46f407d80fa048e1b4836f06d6182203ec0070282015400485770ade15cc03e843b09de033c03f85c90b961ab434e85e30c0a19142ec86470e762fac1e983c502d2048c229822f015206ae02f808c81d701841a4407d86fa001e0a080550ade001c075807d15122fac56084ef019e12bc03f85c70b92172c35586ad0d3a16c432285d9124e) (ReplayFast.packedGroup 6 0x1ee00389f313ea27542bc856f0aca15d407b80b713ca077460a81bb19a6220408d888710f612b425980d713fd00a60048c2d0a46145c12d85730af2003c165825e801f00a40048c2d00ba15bc2918517001e043c078802102f62f3c12a400f801e05ca01ac1df014e0852007c00901c6003c11d80290cc6001c4fe89f3151e12c4501400f8052002400389fd151e280c003866313e612c41b981ed00b201ec03f85c90d5a181432280350a0a06dc0d4800f027a0cf44f783531a0e279201ac5cd0d1618c40f68007045a017415082930b1e27fc08d8622805300240148c2d0a46145c12d800713f203d4071823b185a00d4037c00713ed00d615f8141000e15dc2ba89f113fa27a4119833506c600d2014c173001230b4291851704b600a201ac0b311dd00a6071823b185a0174003856f13e227f44f689e903e20164119802914060dcc25889f31982072c46781b5036e27bc4f28021012600d403e8c15066a046c484858f13fd00a602c800700f60dac03f85cb0d3a17e40728177027204fc0da89f2801305d40048029151e06f2004c0090152085400382bf13ed00260918ac10052198c43681a105a601bc5338aa9013e198c16a807f0b9a1a2c33884ef070200245624123800e27f401481a10ae615e41658663000e27d40af89db024506860b980ab0052198c43681a10cc611ec0038a0313e627b41b984f90d5a172403f808f01262794003866313e609a4258885d090e147c2ba821103a211c20d0c9db000e06844fc41a580fe17343458671086106860148663000e27cc13481a4805305d40148172816706841408900805300a405981bd836213ec0b541b1800e280a0d3c00713d9048e0038a0313e627b42588269107102ce65f85750af200a4059805f036206d40a381e1034e029413f8055197a02341c0816b00be06d40a3800713e22f2c0518cb301ca048a0d3c0290166017c0d881b5028e06dc13f8055000e32f44fa800713e227b464e8cb3054630aa059ccbf000e02cc4fe416b800e27d20b4c5cd00fd057e003856f13e627d44f68bcb04d2057a059c0290165033e1b58ca6816709fc02a800713e227cc4fa80a306d609a409f807f0b921734356868b0bc6181431881a70376279405980f913ce02bc07340b384d2001c2bb856f0ae627b40d282a3070210ec309845304660f1c4f440298052021c0b48a5114aa291c02c81f1197e033c52d81cb119e06c41b98a45140e06dc0594169800e27e400389fd0052021c0b481b1036e233c0e581bd02d505a629185170412096c0de816882d701540b542098052047c08881bd0ae615dc22780070ade280c5e589ff13da163c22189c0837b32fc01441a58ae615dc22780070ade2f2c4ff89ed088624ea0d0c56f11d2239419a88e082d3001c4f9826902d100a60148175800e27aa014c02902e7001c4fc402980aa0ce4014805f036206dc46781cb000e27f40b5c00714060dcc00389f113de27940f880b3806a0d4c04b807d916e01a2014c007016601f4067804713f2148c28b825b005209a40b58a8b14762b4409f80b1046623b447484e1190a05da0b5c2690a46145c12d8169800e27c44f48849140501f6003807d13d5035e2c6826707f501f629185170166096c2bb856f0ae615d4023837f09e6120403e86230876016c1e2830d06c6114c06b8ac1158e284c5618353063e1d6a06bc56f04d21ce43aa874b0e9e1d241428335052a1d1203ec5230a2e096c003856f13e227a44fc8bcb00f902ce02383390166033e1ba89d88167001c2b789f913fa280c13484b1127a0f4c5e540ab800e27f203dc007014227b2023c00713e500a601481ed03d62a22014c1bd153100261ff84430861001e4e4809d0052011c004829f049e198c059800706721682003c56f019e017400480f1015600a4658829f045a0a6c150800700f615e42bb857318b205bc1a0810d03de06940d083830f4a0e0403b844f0fb603461c587dc819f0ce41a840b38052011c004829f04820a6c2bc856f0ae602cc02e80f10156033c1668131011a0da4068807f00ae01640b540d18052002414f822d0b961a742ec80d10052002414f8241000e337a067c56f00ba002407880ab004200a414f824f045a0a6c150866318b205bc1a0808506d2015c629807f086628aa059c029008e002414f8241000e293a023c0290a46145c02380b3185a0d2422c8c87055e095a059c09b013200a40038cff1485011e01480090ade148c28b804705360a7c150822d0166017461680f11926095c01080ab055e06d406b8340816700a4004829b000e291c0f289111495011e0238029000e01ec05984d9070502ce65e8047808e15bc02e800901e202ac0108c2d00520a6c14f8c93036a0a84116834100ae01fc2e385cb0d561a742f685d9024e03445154047808e00a413d80071496295452380b306d20dcc11a40b38316001c52a80590052002403f8cbb0b96292434e85f9178a0a7a023c029000e0024291851705360a7c1578cdd04ad00a600380090ade05a40148a51155201740788023008e2b041a5837b059d011e003802919c629442b7805d001203c4055802102d20d2403d8059008e2a243318a9905aa12c4257843500df0da4059404782d200a4554800719c629442b7805d001203c405b8a23069232542d886ab0baa02ac06940299392))) (q (q (ReplayFast.packedGroup 6 0x1232371c423026a042236dc4c50ecd074e070806100b6004c02f801d0b3205ec13b85c9057e0ac409a80090da21b6c38f86f903a6059438786e30e5e068c3a58587085210743918727066a2c640e18b828e971ca4266838b0e451b8e02f874a83a70ac415f827700be133c0e946db80c209dc2e482b100120afc2cc805b00ba1b6c21387770b0e042c06284bf043214c4113840d17ea1b8c2b5833c8e971f343a58269168e2b940c58b548e972d3c593823316811b8e25f85310e9615b416746db80b6006c009805f00ba03340858581085210740ee86e304321b6c11286c902ba1b3236dc531081a15ac36d86cd09960cf241cc33508051dde030805d08321dda2e4c05b0036004c02e85c901c91f3602d805f00ba2c4c59881bb16651dde1cc824e8ee308540eb475b8a621cca3acc5990eb11a461bd862a85a71a4416947598e820a2c3c3475583ba020410a474988b614aa3a2c56d05a91ace2b686b28d73103435c473b84362f72379c06100ba0e7c12746278056012431383fc81c3006c04380e08d8b15042af46bf8102084235ec5ad05a50c2e18583ac8d7715ac16a46b98d52123235bc14d02f91ad601f80788d6713140d186af194609b2358c5730d5b054c0aa852a8d5705140be45c585ae1712352c19716ed1a8e05381cd00f11a76054811501191a6e35e869e8d330c2401346958c0212ba349c4ff0b5a1a9a345c02b0d0f0d4c033415b8376056a342c0af14111a0602080cc82b70194686815a8ba702741b58c4c8b0b00e42c243e187560f82063c31d075601242e980c681830304609467f808a009a333c13d037e056a284c3770ccd0fee1fd86c50cca0dec26b84ad0a12121a33ec3e507d60c1a33dc0a700f118ee5fa863a83a707640ee80ff01ea074c0ba804704d205ca33cc42900ee043233bc41f077119d626b84348ce70ee4292846e8ce30e641dc466785be0c4a32fc4cf0b0d196e29882d286170f1c185465388320e641dd464b872e3352318c4c10c6119261cc83be8c8f0a0413844b5898a1abc1a884b48c8b152412a43bd872e0ef2320c2fb078118fe2cd84488c7b0b4c1bd84b28c6b0e5c1dd463385fe11d2318c4d7096918b617d8bf08c53117c0134405885a10122ecc45f0bb118961cc823a8c470e7c135461d826604bc04646138406071a308c37b05a5183e19e850717ed1826357821b194609ca303ccf30a99181610d82728c03339c34245fb99e62fda2fcc395080d17ce02d80a50119179e00a81648bc703ac45f82d917a11786211810c88a313441b2444b88a215f422545db822e03822ecc45d004d17561cf8417086e08ea2e6c097006e0d5c03445cb822604da171c4270b0d0b8617182e10a550af616282bd0b0d172606684270211171e1cb83b88b8b0ca418942bb8576161a2dfc02b06360d5c02485b58c4e019a2d7c11f01c116962d48c568b4707bc64545a184d2039a2cac12117b10bde1f3839705ed164e10d826c8b230d5c03341d5844a301431c82a483a707540e9858685670acc132458f890213c22c6cca30d5d162e16b83068b13104c62b45858756031a2c1c37f0ae30b5c18945058a0a181a2b2c11d1889076e1bf808c83af076c2c181d68aa7310430b454f8b8202c462442dd888a04a216dc2dd05b614aa28ac5af090d141665c823084b3152412d407f815e01fa128c2510a3a096227cc2df17c501fe0f6807e89d3015c2ca4337813a0cda273c0530c51138e2b38bbc87fb014c1fe44db8ada304226cc007179512f602081648977159c5dd44b98ace2ff225bc569097912d62b484b8896715a425d44af8ad212da256c569096910162b58404880715ac20140e780aa039a034c05300d106a602b81a881d30154074406580a6019219dc0590675019e0298066845314c411442278a62089a115c53104550ebe29783ae844b14c4112448d8a5a153a243c5670b2109b62b6826c880f15ac20342738ada09ca138c56d04e109be2b6826e88f714b42a943ad8a5e0eb221ac5670b2510ce352867c85ab1acc16a44158d66192a209c6ab0b69104631f863c881f18fc316440d8c7e1872200c63f0c010fee33b8666878f19dc32d437b8d261a1a1bac6930cfd0d4635f868086971afc33d43498c6a19d21a3c6350ca50d16345865e86831a2c2f9433f8d5a190219ec6bb0ae10c2e35c857085ab1ac42b842d38d6e15c2167c6b50ae10a5634c8514852714c466441518a820542144c061068901e602d807884ff01841a341b380be06ca135c56f081d099e2b78410849f15bc209423b8ade103211bc56f082908d61988028836b017c0da422f800e32aa104c00713fd072e00389fa837b001c4f841ad800e27ba0d0c00713d1057e00389e68283001c4f24139800e2802091c44506421f32082c61b02071a4c30740f1899a161a076c11101c1039608285850205035e1f78bda80ff015c134807f01cd033e02a80ed00ff01fc0d640b388760e7c209407f8c4a179a03ec6730c6501ee31a8648805301bc00482af14b20a6a007c6ab0bc10026037800f0012001c01489fd13f2016407980f5000e27d465a89e513ce079c019807b00ca16fc35685c9019d01ee00381b7037633044f94029800e27e400389fd001e00a433185730af20b2c0048c2d000e27d464e89e913da0a8c03d89e7015a001c6168cf113d1) (ReplayFast.packedGroup 6 0x161a31ec3510d19140e29d8285086912ce2b685310e75101e31e85010a0612cc38884068c7b1abc31e866111d90b9617282d908dd05560aa814708e123960da8025117d100e463840311951b5629a88e50da91cfe249873f12761b0a4b4c3db07ba260248cc4990a991bee17c86fa919b159c48c48c98d421232201c40311991dd616a82cf0d422fd43ba848c8eff12843bf473f8a721cfa201c4031191258e26e89b28cab0e542fc8655075918163028bf90525138626a89b4896f115c27084b68977135c25d494b860625260b184749277339c2a8422797ea089a493c10f01192486181836692330b5435085508c7b15a431e49118ace0b5435087009213159c47dc5330e3d184631884c10c21180630086308c1315b430448f78ace14cc2fd48f399e611ea46ec5670ad2237238bc4230e2d00160f380048247027409148ef813204a2201c4d708050fee26083fa8b23025c2c845bf812e16fa273c02b09cd138e29684e287e3107c1f8433b86d60cea3b4c11b0ed1211601988448ecf10a43b346d589821b522edc0bd0bb50ff604883fc8bfb01542b780590bf91b3e2cb86ce91db144c20348e987ce171a375c05500ae18120e3c6f7038e1baa396c0c5045512d609a844e838f12fc0e3805900ae12d431884cf0e3112d625f85690a6218420e3c5690a62016402b84b500a6015c5e184fb038d1bde39684cf0e1a080437b472d8e5a133c38684bf00b2014c02b81c70c1a0d44318873491cb18045fb48e18702237e090843a8e4704fc39148db89922262467c8cf131213544c548cf89ba135c4c348b7873209aa274c463004d0cee168834f0675120624084e88ed30de43b44887817a30da43fc14f02f921ee21283be82e30e541d6413b827605c2078c42901e121b615d82648f07109c3c140fd81fa161a42ec36d086121160498066907711bc3c3c525077d0fde1fb84250f070e5c1df477f88b611ba160c4310692177a15dc2c105751df62468c07044d1a6e34d855082e306140b84677872e19da3bcc6b910750a0e14180468eeb1434113476f88b611c239cc73915e91db6254845b08e91da6204843a890f14cc243476789a201dc1b3476385022fea3aec6a1180a0892272c03109ca01223adc54304ba0f1a0eac21903a91d6610282a88ea306140c38afc8e9f0cfc17546c58b321b123a0c541078d1cfe26e84868d8f0a9420886c68e73061457f467984f219e2399c41d0b0d1cae0c5818716a505c60f281708c17109c1dc45e997be0c4a274c37f0625056e0458085026d002e16c8288800b09a40dd800501ce000c005815a800b17a4632860b0b8613a4002806482b7078c0ad472987420b94295472383d605da38dc305008211d238bc2790212178405b8c128c3b1874227471186f61992385c3970e071524295450b8b362f9a227c423089d12b61cf85090475100e260842d0806144c28584ad1872121a1c1c4eb0705100e21684c107f6100a380c5330a991bee22d876e880710b420146d589aa115c25646d184f2134403b81dc89db0bc417e8026846714c43b340cf83a6033c044801f04660f1c253831284671504067c2330daa033c13a81d30112016c02f84cf09da07740ef81f702b21b4237ccb6316e212c45bc46d1803a05ec368877f0e821c1c3c1816d09aa2de2368c73f091a1a843538c050bfe0a4c38d872b17661be2119c1d3092208cc36883c70df61bf63bf84950e0d1b4611986d10df7126c24987008da308cc36885410e0d1b46248849d092a1dfc3ae86cd8b32035a119c6d503a6022404382330a7e0a7c36887410f0e0a2c36687828da3022424d86fb0e160a2c38186cd89de135c5d042338daa15b4067827500b6017c119852d0936133c38181df0df213040ac87668467074c24883c70daa15b4067827500b6017c3a0821d099e1e0c0ef87330982056429882328d6714fc1e3c5990ab908ce1678bf50449033e1e387290ea2074c39c853701c208cc13d88450a6e14b4388874f00be0174350869f0c3e0b542b585110ad22a5451a8a4d047207ac09f80b1019d08ce1e381d30e721c440708081003a1bf4100817b04222cac5b28233171d0f1e368821d0d9a074c391806100be1ca438b87630eee1dd43598769078e1e0a359c7830e2e1d6c21286b30eb209dc07847638d9a1ca438b86d10eda1e0c3b187868edf128c23747638a5e087439ec28b0d651ca613b859903a6021c040829f04220b1a36dc06100b613341b146cf87da1b12366c1d30d9a1b3c371873d0db61b8c030805f0e5210a420e87630ede1de41e3c1a3066a2e2214ac295078e0eb2394c2770dbf016c00d801300ba033408546db843a1b8c13b805b00ba109c08580c50e52336c30a8ca30ef2068c136828b0ef91b3e36686df0a5a15b402d805d04ee109c08580c50db60cf42068cdb0d9d1b6e213806100b612fc26583630db51b7e36886df07b614b42b6806100b62edc35082d5097e132c36d885788520d8a42ac227081a1aa45fb484980b6017c26781dc87e30fc41dc48458e1e1bf241dc219044d1b8e13b805b00ba1b8a3a7c4c50e9d1cbe0ae82190e5e0892325c41f0c951f36296828b09c51cfe29b85350e7d1d9e30c82928e971a8460282928e5f1034354870e83a7074c13047278a6e1c7e296871e8e47021c030829f00111c7e679870f8936)) (q (ReplayFast.packedGroup 6 0xf6c3d648cd886203a4631866c8f9b137424987cc858f19d413d82c690c714b446646f589ae27f416581f713d91106022892887eb165c1fa855a81ff1304263886281fb03fc07e41d780be016c0eb86f48573110447740c7805a031a156c2b9055a161a533ca670c7122de20c88b694cf0a34532c21b04dd049e04c812714c732bc02442c783ee0b1a3c3c4cf0f0e11d2530c6ad0369297e2a08a5e88a301dc22844b58b3612d24a5c4d1129518ce266863289a7105c2694703883a1c0a526c4cf149925362b3894c8ce3106433841838636060a105c20b0119297e1f6855a935f08145e4497780860c1a4b4c96912ee0f7c4d74a5d8982131c4d34a5b836a077a52bc42d0971280602e805b14012956284836094a703746064a518a52191204ac45d05ea11ba002c09500091b9e23b847108ba0c1a36cc6e707be1b62527cc5900110956293851904a925ae20e896a8bc309dc09a85e0873b0e641ce8c12949b117c0b0847082ab05540da410f821e304a525c10d021202dc3404a458442304a4b5c6f304d6009a42fc85f12d5290e5ae8b0d030e2dfa0e2c1a30389134e21b8622828305ac2698140929b15b42b4894c928315ac2b6894087370bd41cd83be9483067c2c948a78226229c09b4a018102021c500492980c224a2513c56f144d0a0e0b58009050606b2513c89b093d1c0e0778a40893f0e7c38142678b0e127c08440b38166099a4fec27b09c51646022846e89a730ec26981bb008d00de01b8590939b149c0a48a268233046460945e78042179a499c109021a017448980b71962010c004892985b2009a492c92512520f74499492587b62492488c52d1221256e5e6845d05b211d2141cc3b0505253e25881a892270094010856f1826311c04588f991aa0022475c37d0625217e4a7827d122509ae20e83a701de09ac13fca13049d09ae20e8a4304d609fc0778bde90b3151c44d852a909b23ac47c484b9096216413e885e908f057430245ef909a17bc423472b92b62b8c3958b44924b0f7c49249b982ba0a4a453c0830535222644583db1111226e10f89b8911b223445383d91135256e4ad8a4a9373088401349b1972e2c2c0c58b7c909b0a14145884c931b2e345d6826916792616132806e923f29144fe48f9923e0a2c47c496581de093a4adc191030a2bba4aacb071722062c5bb48e18a920e8c110852a8877109c5da802701920eea12cc98d130a26c208fc8e10876047c12c495380ee215a304c5310c1125464a8895512b60f644b2495192a20f741ed8952931b26344dc83d9139926161ee83db1309292e5b2872b15f1245e02180cc91e3245c14588f091d70a1414088ea9493108c3304a47817202ec2954a3f947e2d940c78af8948b0454083445188521142521c41d04751d2e3a5855094830e9c1354a3f831a065c5774a3d898e1c7a4b6c38d071625b2169c20505a528ee3d683dd0f51205640a83dd0ffd123e2a3848e9473159c2b489b6946f0a14152470189ae1a4c3804a35884e0eea274c5450a56118623084e89467135c25743a187421184476488389ae220a518c0e3020d28be1f486348ac30fbc2b04a2d88ae14f426a847d82da11f2515c3d506fa10ea514c107021200ec0664a2788de01140b24a2586620d8247bc52d11ed216e101820110b51b3625386cc9447080427f4a2189ae27b250fc20305a520ce1028832943b284450dc03f02152866276846e942f080c27f4a1585fa11ca441c4d5139520d644182051069284e1bc827e919715a416a48c789ae080c4f648c582ba219a44cc45b08e5224644884cb09862262448c98f098a2242201c8c5118e232c19a84029423041c08580a500f128361ca8bbe938f005c0128306935b15ac2b489bc8c1f15a44e345fb8c1e103411285110a1a17ea34ac695091924862b58569135910d629d843480e710a42668073124126c64d883df12f1236e26088da92b308040e24239843214dc11c495192a22562504c1ff054925461ef8950940f209440083d9102d281650283db07be1fe2502c7fb07ba20421b1c05b00c20d8a487c5330a6e14d44874a0388ae135425748f38a5a23ca2e4c081010e04dc2e445d380b2174a500c137021127fe02d836693fb041c08580a5026d27ee2b585691389183e354860e890f135c24349e38982278a4fcc4c109922282456c4c1115927de250856090ab130442a49f5899221da4f9c9a307122612363c6c7086927c60ae822493df117c22d85e893db1a4c2a849eb884e27861cb89e08df7133437d49e9829605924e3c5670ad6271a4f3c15d138125fe29b897e861715ac18549e585aa18e415448ad899222b24f1c4c9115d1ed626487b491270b645e64855898e13244494227844e141c288885493c30fa41dc49df8a8e118c29542278a5a089a4eec52d0bf5181e29686068b8f0f5c2e3422792fe0b3c28682268277027c09d49d988320e640228041077d275e29882d48b5716ac24641d5850a07524eac40d13a90c2e1ca830a93ab1434112434b86961a7a314c47708e20c0c31449c38a8e095a3a4c5490e910c2e297830a8ebb1d745db444987da11224e0c219044926260fb81d8930f301c2a6497f8a6217ea4bec2df06ee09fa3aec2190eb924ee22d88ed8a8a14aa472c76d08ed1cee01081b48e23022c472468d8046006406646618b2e) (ReplayFast.packedGroup 6 0x9e40ef463b87ba1ef21dfc093077d0706149863b038119de1f28676897301dc214810884df0a2c5dc8ca3097210ac13780e3116d0b2e2cd81350595285e09a8ac685c30b845f0410f821e042a501cc1314dd18f60d184d5140618f450b4b2784f22c9a01ac03503b12cae10186928c3b022c30e42a5854a067c0fb86d0964f134403b81de931714d455c448f8ad2159c4c5410f821e04320bcc179091d1df610c80c50ef92c762cd82771919192620c864885c7133c17144ad886e12b258dc27900ee13440f04b1984f2133c524441f883e1bf258ac3b7122d2c4e0c88af29437010c50d4b11871a0e2c491483b843a086c4584673899a0bfc212883a8187030c50843f3894e0bec1f9855b0af615f43394b0b8a3211ca316c5190a360fcc3164af9948e0ecc049414588be05142384af786a60ff2493c05d124d26ae4d586350b021dba4d5c307099a1dba47bc4d713550e961d383a5004d1a1e01986868893165c22446958a6a1a520d4c13f03d606a22b0c4a70ac10c7e47b831f10c52bd602f8bd895db23ac5ea488b87ba0f6c44549cf873e0f52072c0e5021a107408c4365939e0d92575c11b06f2305401188d495032a042928632854f038c1534ae98f7a1f0c1ec87c095cb0fa45564ae3871a1f0a3bac52d0ee9299e251876e854f299c1534ae1870e2022539c4c114e510e621c8a969433293450c4269967209a45c24adf8a4e2afa41ec52f0a6220f24c7c4c1131d2b76293822114312b6e23a8ad9865211c2569c4c10f8d2b460f881ed16c52ade28e85230a52298253fc3891325285e2648a1694db00c455b4a33898228ca0e2c4c50389005601080148d4b062c352402f864600ba226c59b0899050662f814087eb16641fa49ef812229b2025c02b0095189620c86248bf70e5c53f4117822e30c214ac52f05290e0613a8a5a823f0e0408f426b8a6217ea00ac01504d524ce2bc8932893f15bc24f49df88ba27ba160c21f13bd0ade1608cfc832b14b429888d081270104600404d812604a2017c02f032a0132155c2ab056e161a567c421159b133417c8360959705f4355845f08e123a621388e8959305e40ab4ac78b36108c22946938d261232518c0c514612b1622d8632889b108c2264ac38a7e12842ad49d389920b3a4e8c4a10eb5256626489588e03130438049cf89ae13744e7436593a213544e94343883613341a182f306c92b0602b8c5c826f02a409b4a2d892a28b2066c043076e2fbc0664abf90fe095a55ec3e918052aee29b8ab98a5a33d234cca3f01ba1a6255bc31d05730ae465785ce818f02bc063403b821200ec0834ab5808200f408546918346280a136c4af0d2209b2473c5d908e521ee2988bc8830f21ec5c08b61030e2c4243dc8e715ee06545a6419989361c3c102819886030c0443d4a1588b6128c50a4ab38afa0d9a557c279020d2a3e5cf8b8b04d22cea409ca8f102506fe0df8b1d162a06e458d4aad872e2a02501c4c114052aae26784748c3318644f3495389a2254a554c5270a32094a553c35b11250b2e13b82ca837f2a9c5c381bf16b12a9e0e181bb16a12a961ad86b48cff051433f448185ae1202551c36f03ea322a550c391069a2fb44a7c3f90861173e04c80488aa707bc4a7448b8136173a0bbc55302ed092e2a3824b091614aa54fc1e7082519fe16d867e8907120c0954a9988122faa240c32909012826504863b13e1281e5028a0692370f7c408485f87920f0c295484d909a217a47ac8f50516246a3d6c7ad0f6d191644d8644952f037c51fc54907a9257621483608c4f0244313418983122d6c5bb8187160d06264ae818f03122b8a4aecb45032a2bba4aaca3f12a9239e0c4818f15d51ce6140828511cd064e39c8193152e2a6439c8193152e2b8249cc907127209f44ae4a9b8a820fa42ad41938e72064c0ca818915d92a660c68ade95170a0454548ed872e23b2364c4cd1531074e0e9849b0d912a6621282ff13fd074e0e986ee8dfb0bec47441d38922004c00f801d0036074c2f480d70dfa166450041d38dfa0204009808703a6124409b805b00ba039400d8a0117b60fa40664a018afa15fc500475f80b6017c2bd857f03bd074e248875b03a61aca37ec49114be1bf2383c4d1178d1bf637e830d0ebe12743834a97831e065c0ca8b4287eb021c14d40b38112021c030805d0a820fd42ad857d016518a62668628952b13342374a938356077a548c56f1279252626783051291277617f8766938315a426089dc904b20941c5880c8d7314dc35c89c0889b04d42264183813a060a547c3db104109ce10d81a304e511f629e847c8d2b115c26a84930d292a360cf8988951715b45e442e384f20b8a53eca7d0c6915ae2b582ce9513133c2384a81884a0bfc1dc473995021ce45744a819502062c0c38b5895032d2c0c88b6a8aaf15e42ba81d905050ace2ab82b291f323e416c800894ff192c20f83e514fb010c1dc4a7b8a6e1c3a53cc52f0a621f0253bc4cd08ed29d621383be8097024402544078ad2101a1e0c425078129ce29782d48493133c285414f830205f4124814e94e302c40744a6f84ee0422536c02b0091298e531812a84df08741374a6b8b2e114a16ec0a105b922ce22d88b294d30a442784a1385b2284a52fc59714bd15862a0856085130de414449fd8a5214741ea47ad8f62))))) (q (q (q (ReplayFast.packedGroup 6 0x1534350852d135e086439781851556115434b845b083a0e541d689970696265226dc9bd069626ea0c8c98f12421c7a0c2c2e7083a13d439784cf135e256c5a885370a9a1a7c30f823916b2183c0c8876f149a13ac0bf84db131e13843498b61030a2e0226dc5370a9a1a9c1ba86a10cae05c41d68995145a265a1d6c537147906465a884cf075a263c0c88a67169d06462a584a909d613841968693161e06445af43ad85ce2d442a686a10d06195c2678279075a05c428984db132e266c3808a8d1465136e3078a3c8473002413d823900de32cc31b816a883b1cbc2678279135e14dc5a8852d083a2d3424686a119ce301414687ad09ea25344bf877911c6336c0628aaf01c6136c16784c116ad238e4928a67126a0f6c471492f899e117c2ec80710701248e498892d06960e344978a6712451de64d78b510e5e107413c8b4d099e13d44bf894d0a6e1234350828d0ef2031455780e315ce136c38f89c116af131c4d44ae7929a29ee38f89c114af131c498497f84f20b140ec8663058a0b0c39547ad883a15bc267850b09e91cbe4d785370e5e295c2a589af0f5a21545c2897e94af13d409a859b04ee152c1308bb694a30f5c50b4a2585f622624d9c28b14ad143e28788f291ff130447f49af8f8e13045a8853711ba2ae244cc4a311311eae1c587aa930f098439549798a6e261c4f3497190c61e82488c85516a22e42482c4c1098e25c41ef899e91231304263880a90cb14b416a89110ad226a2257c3ad112224444bc40358d6e00d223ec4e1131e12bc48289b308fa21924c8c4c7135d25e64c8838912f1125e41484971059287e1f58a1690f30d2c43c42db895204e416d48199032200a239c4a908e528462cd8a5093eb13044fa49b7831e2da23dac4c10f6924de49b810f007a24e2205c40b12a5262e4c588f2837f017c0e9805b037d262e4c588128ee326dc29541d780be016c0408770837f06fc0c981d6936f055c5da49a7903a0cd440649a1904620841a587d2928b13244d0494385e61db249bcab5142124d64a1834b128919ee01e867a91c724d449b834b11c523d61ca869690a723cc47a8ab8869729ec1a58a2c909f214c1c5884e9343080434948318992131c4184739821e1ce450e49678992287a4b1c0f908a5201e4038ae683db07b40f58b7a928f262c4318828920714d441446d5944a1b5247ac5350a6e240a39cc03f127109f613e873911e923de47b89a69273043c03c80831825138627084d712c51cce2b7873284fb251c4b3827d1219138627089b68a2b159c28a489d89922272478c93911e20a0414288e292e726844b94a518ade2942589c8eb13f923e62bb856f0aea002447c8ba4960f23ac1898b1307a918961e2897d0c49217e5d78b07171911fe23f885e96930ac40044b1381163112430c38d071221824c1c3b90b0211d24b9c9730716260a573c7f707161fea403c38d0712201a3a8cb130ea22b9c0c58b5696272da45898b48974b0d9c0754b0789622ec218ccb0706460c645814b07960e0c6c5d246b389421aca12bc17d04ad2ede16682c90bee0a7a5a6c56f083a197a5a3c5d9168d192618280cb0c9126d636482ff136909fe32584d3086e2d32127c39904fe0b64127490b8a6a14cc4854bb38a661f2a5d0ca61164d1cee58d86d1028f1d9c4a981470e76110247fc4c711fd2e7e2648ab8946f017c3aac05b0ea90ba6174848e8fe3017c02d81de8fab12a4526476d899a1db453b4503851612ea13fc39904fe22da27acb9f0faa2e7c5a885370fe2123434f86a9177210444168503146e13d44314b9f96a22e7c26087d790c61f5a5cfcb510ad2130455d4b978f820f6c3e14aed8a5a232e26088ca953f116c4764a9588da1d9a499cd11163524a62ce82e2912f032c06485d88d2b1d9c49489528d0f116c5764629812e1a1a24bc4c10d29118e26084968767117431440bb876602ea0bcc46302f118b6253862c802b008c00a488d8aee24ca22ec45d1529222e2bc857514b51d162988744813f027c54f40b38ade02ca24bc49710c508ce2b6823291132234444888b07be225a3f4c7e907ba1f9216dc52b05b60ecc4bb481987ba20625c4c56f0de62e225c8c94d11e50b1e26b868f0d820b1c27f4b8f826a108c2f080b714dd030e2c085750a56291c0614b4d81e6112a4e5c4270df90486090829e8cf7074433d49b58a4a2d342ec4839872a20e2485c9b507b6272a481c90b07b6240a1dfc2ff077d2e2e1f28a1697130e7c2744b8785ea10ea5c2c56d0ad221f25c1c2790cbd2a561798a94931f131c4c74b7d807a010408648e78192032c4734b6b8746294a598c2f5166119ce17f8a94877f109c24884cd0ce629dc06483be96b7127c22f896a96b3108c2cd8bf296a725f42ea48ab8982132445549a58982131c4d24b5189362d4c5a84b558d02245c2394b53861a2d4a05dc0bb122d2d4e24c87909433133c50c4b5189261e6a5a7c8110ff20e1c4024b3188b60c1459843bf892202540e9846f0a4a147c28c83be828305040044b4d819229d25a5c0dd04b5294e2a48a52968f226c38543bb8a920e5c1dd4b418a4e2d025a1c52716852d0628c8b40968727342384b419596095a576c45d15d92ce635681d894a3105c2c3487f94a221fa1ddc52b0aee0eea599c56f073214aa0a0c02902812cc65da8858958f) (q (ReplayFast.packedGroup 6 0x11ec350865702e10a6e2a58259120a218a0b8c60f099e23cc4d2853502e20b9c4724171931e05c44e084c7132d047642a894d11e6152c44489510186242c5954035884600d437e854b000a00d45a886770c9617ec17a80c9023a08f600e85e8823b0bd42a480d99136176416d4035884600ec002854b047a047413c86df01b20bf41948034823b2d4442a894d128d0366555845f04ca047201aca890bb22a2428c84cf04ca067c01a8aa901b20a6a11ecb51129a08f440a881909820aee2998ab8847b2d442a58455099e23942678b5304f2108c5f78917075a043a0d6c8150fd220644638a3a833f099415d41398a3e11d208ec17d0a920aec554811d053502ee47985070175030e27083dd119d02ee2a686a10c0e21941748a388077001401d813908b622642518a1514ce2a242c0857505e20bec2a3845b04ee1b7c42c889b0176030c50e8b89127104e601d89cb02710556292889714e904e601d8b51066a04e40fb83b1099e285c5ac851f035904e619a837504f6133c13b803b16a2076409c819f0d6e05541968a17073a204c11e84e3092d0e765a8847b0ea21a84146884f0b261f1c25d884286eb0cd4267839d06ea07dc5a883b18702242c409823d11221a4a1c0cb51129a0e021cec27716b2284420a4381912223ca1bac03b066a133c13b81d910921adc00284cf06ea2b6455543758a92149c5a5892e866b00ec5a88855129a287c4c542bf929a2d4442a898a8577149428f8ade852f12342a889028273133c13a813903b109165d5823d89ba1354416423996a225344488946835b2aac1968a8882732aac22f81b4807704e41eb80050a9600ec13b8a170472133c4728a07060a0bd40d6805b039a10ec0108380847304e41eb854b142e00145a88c3b140a109c36c85c70a9218d418282f50192226c21d85d908e60b6a0f0c4c1144105be1cb82f514a604ee18282f5168d00ee09c83d7000a152c0b78277084e00ec26781d903c2017c331807106b20bd421d889b08be18d424f80f912b604ec1ba403b884e04e41eb80050a9600ec36c85c70a9218d418282f50192226c2ec8b47166615d426d403b807609120d3c45b047a260a0b7c13916a2152c50383d70596113413d842b0d36206209cc277034e00145a8854b0472109c0b784cf11ca0c1417a82bf12b606b402d81cd11360e0406e8139052e2a7a09cc4a902720aec19a4381925e009c5448473095106b626781df035a12a40aa42bf899e239417a83050ade00543bb8399125e216423e416f8472069c002838102de029c35a807901961e0a0b7c5f70b720afc1d88117073a29140b787490a922afa1d8c42714de04c410842bf884e09dc15f8a6f021a032460943818d7e0e041cc82f5084e18941dc43818c92226c5ad429780120abc03742398a96244426788e517de201c2678277084604d45ac8a11111a2a9c0048c47145106b6267827503be017c22d8aab0a8e252417a889b0702198c599895b00521ab41d88238834f0014256845b0a8e09dc48884cf03b20784555884900e2144c17a866311362ccc449813b034e01bc38541a785860ac400482e2827711e4385816b035a02ac0d381bd00b20dac09d423d860a0bd42a3845b11362ccc4498283166230ec239403b884e09dc2a3845b163a04d437182cb047a0a5c1208c3b0a0615d43b88749073a00ea289c9c70369140e2cd85871422136e4ad828288e7087c5644467861e009a122c277084e166c58e86e3059608f41228241187612a420e846708e614944738a7488cf15d418284670ee112b62a58911099e09d41ba81d888fb12a4544445590aa2e4220ec4710a3e161a20ac95b00110eb625488e5007e1b9a1bac4a9069729340da4335968211c2137c13508462e3c5014253882e12b211cc2ab0576094a0c8c26100dd00160028b5111fe1f5a07fc4c114ad00164a680050a6e2d4407f8ab8830b25245c340058a6e2d444d78005032209bc19a8185099e256c246869f0c3e08e4171875f06b20bec48285370c1e1c7a0c2c3d7084e14dc42a81850efa19020c2c5370a5a1c3c3508ce7180a279c0c283df0f510cd6137853716a2153434f8bb90c1e0cd41c5871f0c1e14dc2608a7b135226cc4cb4335935e00140c8826f16a20cd4267895b0a6e153434f861f04720b8c3af835905f60d2c26784f504ee152c0ec8663130d0d662138aab112e1e1a137c005135e14dc5a8826f07ae1df4329426f800a1ddc32480150bb20e642b7819109ea09dc4d7853716a2152c2a6869f066a133c1718aab15120bec17a84a9004e0d641c5892304de0e344ba43598a6e151435881d9069707dc1a589a3125a140c4cf434b898e1a4c4f9838909ae260219ac85512f22e14393419189ea2e2c00241858ad6227a002c9af043214dc39784cf083a13d44ad81850e1e1a8434f861f04722d640028aab08aa116c0c885370a5a0f6c4d688f509b5001620e8537032206141ed83dd05ce107427a872f099e26bc4ad85370e1e1a7c30f823916b21a843418621082a2d442a5834b14ce25a412c890512f625bc19a84d709c627b41ac8a0d000a18c21a5c4f50e5e133c4d7841d12b614dc387869f0c3e08e45ac818507b626820c2c72f030a2aac22d845516a214dc2a686a706ea1a84341841d099e09e4307834b131e11f4270819f13121a4a1a5cb510a6e) (ReplayFast.packedGroup 6 0xbe10581e3010202140178187167e1a745b28aef02c204b4313426786d62dc20f1c34d03c600ba0c3caef0056061c5b98161088a173c026c5b7068201320f1c35316e20d5c5098b6e830f0f14017c085150e2dd40178443087e2cfc5b980a916ca061c0e1c32b07920f0c170418789fa2dda096c1b7038604b2097caef06da05840478085025e19443378391069a0d4c1ab8b7116de253c005412f82c232b44f7402f805e082a01bccad006e2bba017cb75030e2bbc0178b7106da058404780370b6216ec3358347154100de0b089ee805f0db40b0812f0ca2193c6568643192200bc5b280a702322c5a017c16103d2078c5bc802f162e00dc5b7848115de1a94025402f96c62bbc1338b77005e206c5a2426796f205842408b6f00620d3c16882ec825f0584047839106a60d3c58b8b6f014e2d940f4812e830f061c105cb17028f029c0a38b64834b0f2c5b9414789f613f45bc814716ed04be27e812f16f1061e5ba805306da05840478413034a19341fc8391069a0d4c0c3416182c22dcc0d7c32115dd05860b08b7706462bba0c9c4fd16c9061e5f68b7082c302142c7808f010a2a1c5bc836f078a2dd40ad8b6f0b8a0b5c23f83cb16522bbc0b08b65014e02a458b8b3f00a6110c0c98b210086061c5b681f50b45064e2d28cfc830f020c040889b053d058627d8b7882b70c6c5774147810a163a099c31d064a2dbc097c48116ed04b60dd8b45035e2d8a08cc9ef15dd03be352846d0e55026e2f6809b088a081409540c1874a259401340b98702293425389c68047061c5348192803309e403b80190cf212e405b80230e0e03641338119011623e2011c0190cf209e425c80b700462c9c4ee86808047008c2b980190cf209e425c80b700ba01dc05c816305e60d0c22887290e22030205cc0190cf209e425c80b7025a2c6c05c8279003212e4011857308162982011c573003219e413c84b9016e017428d851d0a32252c01183b31556155417c84e9095102e652c8c128047051c28c894b003219e413c84b9016e2c9c0b08694803302e4012802300321a5205cc077099e215c05c842906c603bc09682910e7503be099812f04f2133c2f18733088e1c0c0b18a92817304b40ad80770172167438388a711f102e64a9820b08ba10a436d80ef025a056c45f88d50171082e0968a95126503be0968163126502e60968077085209e407783a70e06042c08a80b90a821d9c09b852b08d22c6a096c12d152a082c214807716360d64153867904f212e405b80770852133c15f42a784f2133c15e85210a2e147c291888b122610240108917021504b6096820b80c2254a096c45d04f20eb40968679016e12e2096c429099e04b41a586d1057a082c1bb8a4e854b0a9c0628cdb0c2a30146518639054a164a153c42900ee09e433c810b024a0a9a31ac15d12b1168e04c8588881311d42ba852a85131024144455780ae168a258c0af07fe23320f9cb7d02c905ee03783390ade05ec5f5802882f705ec0de81b103e600940b589c9001202ac14c81b505620dcc0238557193a04fc2588c17036e2b020bdc02502f518b62a58943000918962118a4a8c4314fc4fb461f8992288a30ec33d13aa2ae2303c1590ed917ee319867302b212443a545f78a7e325a2f7c39707d215042f4c9eb146a0bd4583426d851609b2082c1ff0209161e10081048a9b126c4a2454796a2218a0eac20503a907162608b51144104160ae81c5020a26e20b1c16302c2009a0c7c099009d06364d8818d032e063c5b3418d95f6063457845378af62aca28ac57b1165144e2508a8885772d4415d450f840a0702281c2990011138e2cd847289b71edc0d187e089772d4424644af8f2a0f6c3cc44ad948e1a0219bc36b069e0cda251c201040a1e9a24bc5ef109511f60c68afc88e713345e0445585fe29da226c78904061e3a21dc27b00110ec627581b0875b2934013816307650e762678163060a23921c0c4cf08be058423a435985fe0d621bac3e515590d9e1cc856f13b227a219ac4c90d7a288a133c429099a099a196c88310450bc62a1887f04a10ba621380cb143629d216dc4dd0a290b0602f805b03b90afe48b83668537336c5188a6484ff2ffc4438106849f046c30e424587be23ca0efcabb120d075e2b382ce835b18ec3e041a787ca09fa0cfc419049d05c60118b6a829f18b41f9411d8ade2fac527800906fa237c2b98577123902ee26086f480d7087c56e403b829e096a01ac2770e6500162a58005007600d405d806b08b6252455582f503ae226c4c28a9e80d700d422d80bb1556133c533803b04f2271c52d851303b201ac10a40d984f22d3205dc0350176289401d8b51000a00d405d885512220f5c06c860f041e0e5c0d386d90c96031443187750e6d03662b78777073219c41608b30817700d4186803b16a221540d68855017611ec35086570a1e12ba038c4c7112900d601d803501b2047413c807105f617241ac4071823a09e4267803b000a152c0b88aab03ae146422f819f01ba06d42ec807103bd05c601d80d9070200d45a8854b09d6204c13283290489047606c89cb006a0afa06cc0350076152c2ce811d02e2152c0028035023a109c5a8891107ae171c36c86350a920c1417a80c901b105c621384cf04f212a420e411d8a9600d401d8b510b3a047413c8b4d0536))) (q (ReplayFast.packedGroup 6 0x244005cb7316e2000c5908aef005a0c8421f80490b6e0d1404b800b07c22dba04bc37716e1002e5b9843f15de0c841b68003164200b402485bb068e0e441a6800b07f200ce5778b730642000c590802d009216c4335843f10b900c61d587f8801b000c59080330062025c0278aef001a0d344be4097812e2dcc0018b2100662dc41a98aef0642003204bc09715de027c5b8868b0b8231f4031409f80ce00c60188b6e80d3000c590803313de00341a68bed05120fe40348b3480c7000c59083cb00c5020e1ad897c80cf000c590804f07962ca467e8be50b6e0462027c04f01062bba027cb7500ce0ddc0538bed07f2000c590836d009e2ca415b8443070e027c59f80f5162d029e1bb834d06b62c5c04f804f1651027e0018b21000233f42eb89271922211459f406795de020c18a8003164200b459a809f069a0d6c0278b17012e2ca42a78066813f142416c8bed09a622dc31183070b020114459808f800a25ca041c3c506422dca034c003164202bc2d8800f01d1018e67e8b28809b0d341a98307007e2c5a025c1d3000213dc0ed8b78805704540948b3e8023060c0a183368007000c21e802b162e03e459f801116de028409485f1195a00be0c18aee80232bbc0158b1701f22cfc001843d014204a42fa83470be232b4017818f09562d14021867b0021010e1a6835b04ce0e42017c2d700562c5c07c8b3f01ee000c21e80a102520d04080831506460c845bb8b73076e25dc23684b9009500ae001843d00622dbc577802b167e010c59a80b7005e0c8458a8b72808700ac03180030846038c084857f0846114c1e2844e80572bbc015803116de010c00180f3166a013459484d305ae013c006834d06a62f345b8404f95de0c840d2404d8162167c577802b012216f42d8868b00ce27bc5b8834d06420b6433e8b72806316fc577400d93de02442da4003801a02a45b9844500062cfa006c00d0007000c5ba811500622dbc041800106520df45bb81d3011900365778b3f01522dcc0418315005e2c5c07b8b3505ba17c463e800d00d100be02689ee801b000c1e98b74800700340018b29016a00c4017400381522dcc0188b6f01060c54577804f0b52027c0698b3f00060ae2027c315009e0ca45bb404f813a10fc2d8865d009e126c1f1403181522dcc0188b75011e2cfc5368aee806300c459f83d316522bbc0c185b1013f16a4053403195de02a45b984450142020c18a80010062027c1508799040a030a054c0a915de03545b781830b6e0d0459f80a10252110c077c3c516e9035619380828153020c047832716dd023e57780f901dd020e0418b6f011e2bbc06a8b3f030616c42d483cb01510356577808316de0354077c5bf162d03560ad80f7166a0154050800115de00c40c181270b6216dc150834102520e1420981fd018708545b2408f801a023c5038b72811f023c2a58b7301062dbc18b8aef030616c42db85a9068a0f8c22283d3167e02a659480a7941603cc59a408f95de2dd45b9843f16e6020c5b7831d0ff5020e006804305ae0c1c00c80830bce023a04dc6f90ffd023e010800d00860b5c1838019011e119422d8189036614242c186f90f39023e02182d7060e13345438a4708e212142408b79079215045b980c306c9020e0068916809716dc0008b45091608445b2400d801a2dcc02581af0ff62bbc0068b7301062ca40d78445167e03cc59a8a0b17ca16dc4f780f9162d020e0068b73035e00345b9804b07a601965ba843f0ff5012e032804a80d3282c5944065865223a2025c00d05f60cba006c3e7001a0fa4025400d876e2dbc0ad83a915de00c40c185b10b6616a419f82eb001a0f2c0698b2880970edc5b783d7018a0d54577831b0f7a089c400403783060d3c168874f0b6500be48b8b6e802311b44aa4001841600045ba8011167e110c0974011805e021404185f301522c5c5b28011036e06ec5b181530365004601b85c1010602142f98b1715de00ac008808f0b9a2bdc0348b6f16e20d340054037810602142f98037162d00461fc800116ea0db40b0808f028e2c5c04d8b3f01522bbc5b280a7087e2dcc1e58b29009629c40088b34809700ac02985e518ca32b42e18169009607e4032401181522d9457781610022139a053c08f02c200045ba836d028e2c5c04d8b3f15de02a45b28431005619bc3368cad1922012c1008064813700045ba836d011e110c21883490bea04a2008c1b70376026a000c00116de2bbc0c185b10b6e16a41a083c507a62dcc5948a0b166a33f4590801101e62cfa008c44511dd0006000836f16f212041e28b7316ee02140408011167e1a740c9409b99822d8a008caef088a026c577816113de063c58b80a712a9000600083c516e50006000802f15de03540088b2881ab03bc59f844504f605840478a83150a03542ef8c7d17ca0d1c2f885b7072204ac4c8818e81ab03bc59f8161011e0354069822d00060a64150809e81df058404280830be62c5c4f785b10b5203bc5948a0b166a04c422c40ef805e004612680bf0b5d0006042808116da000458b8123167e1a745b281e715de00ac5b2805302c2023c077801082472db45778001162e058401583c516e61114052c5cf013716dc1a088ee8003058404780a7014a2bbc5b28b3f05460f145b98123013e000404d409f888a298a04dc09f0135) (q (ReplayFast.packedGroup 6 0x1f1c26b84cd0ace10841f68a5f09221284275878b15ae0cd4032866080970d343e087cb0ace1f2429980490f7a012c48c86a114e61f1a032c2790f45018e19e841105520494535404f8f7e0e2c3e1404d8f7e131c20f87bd063e1f2a025c3d7155a06b2024c7bf099a1bec17c87c50092012c36a87c6809710a43df40498df61f1429a8049091a1aa420883d705ee2e5c21087cb0e7e10ac31f844b0f161eec09287588093126424987bd0df61f12022c9a71055010e2c88470807f14e4363403b811213ca01cc4cb059d003e39e8501001d00de33982ff0d920552019c77f116601142c54031864e1dfa017c5310c3100b60ff82850d8d00ae26084c91149004e347861e801f13140d1821d04d9002e2678ac680070fbc06b857d0a82002c00189cf0c46003c2ed401195e611f4586400f8016035c2be80030a820fbc4e78623017a02cc5f4823f093e117c00740038016035c2bf857b0a8216641f78be9000609ec00883d513fa2f541d1847108de00ac17e825f18d2096a008c011079e035c2bf85730af616642a083ef17d2091c06e823f0a56117c016805f002602043aa820d02ca06fa016c45f07de003e276832e80070fbc06b857b17d6002c2bf857d0ae615041f985990006003c14c83f5005a12b44708acd005624da007c0030016035c2bf857d0ae615ec2cc854114be0fbc0088a0100d600b423788e10cfe003a016c52517aa117c34c81171569004606b859907de097c5f4400f8006004400580d70afe15ec2cc854107de11a4007818d07aa083c1d1802a8023002c06b857f0afa15ec2cc83ef17d2297c001802d08de14945ea845f022e2ad4008402d800605642a083f3107a035c2cc83ef0c1e15ec0058a5f0afe15f417382f908d2003c1ea8393074600ac39c8831018a0b3c5fa865904560ebc201402b946e2862007c30901ae15fc2b9857b0b3215041f78be9079e003a001c00b01ae15ec2cc83ef17d2297c23b800315b60bf4292801184be280434c400b81ae16641f78be9001615ec2a085730afe0c241e6832f001f0bf4234852b139a097c006ca371135002e06b857b14be11dc17e832901ae15cc2bd8599078a2fa41e883cd07a60c3416b837d00160be417d800f15b6003412f852711be00ea007c46909590036001896a80170ca406b8599140215fc2be85730af60f141e883cd07a60b5c48f811b0ed228ac060814b0007117c56d4001800600045ba400380162dc40018353162e003459f80f5166a2bbc04e801107fe00ca000c00d167e00ac5b780010652003c5bb400395de000418a8003164200b40158b6f013a01242dd834700162dc41b5832916ee00445b9800d167e0e4421f8b75001f0454007402b80222dcc000831500062c84577802d00162dc41d580368023000418a8aef00162dc41938b6f013a0d3c16884e480032bbc0008b6f063600045b78aef0022018c5f285b7030500460008b6f00062c845b983bd006100060018b2115de003459f800b16e20164000801109022de41b9809d00560f2c5948063015a175c63e85d31546155c64881e916da2d8c5b282b5041a06dc0e68af7162d00ae0158aef16e60c840328aef16e60c8401782d700162dc400183cd0fee28d4026402f95de02740058b71002212045bc837300062c84016800d167e00041a6802f16e60c8402485bb068e0e4421f8b75022a0df40d5809a805f2bbc04e800b16e2000c590800d167e016400083cb1652018c0568c7d0ba62a8c0f48b6d16ca0ad44a9820c805700ac008800b005e11ac5eb402f800600ac21e800b16e200442408b7906e6003459f8b21150e0d7c07e80f5088e2cd42588b74805700442408b7905ae002c5b880030c961b3c026846d000a23da008cb77001a2cfc0088b290222012a008caef16ee0c8c0018b21005a027402485b10b5233f2006c02b088602840058b7106e201642c4800d162e00445b7803f005e016c015842b0006000454380391652013c5bc81e900862d92027c2d70b0612041bf8545091202341e583cf0a562a5c06d89ab0292088a01cc02b08860284000803916ca013c63e85f10905013e0018cfd1641010e0068b1700222dbc01f8001150e07d40f78b6d16c61a8c0e6835f06ba0aac109403980062c84056802b088602840fe8cef02550046015844300162dc40088aee805f0c54015844300062c84577802d014900ae0058b7106d603bc5b9804316f200ac0998aee8057010c5bc802f16da03bc5b98b7500162dc402c800316420004577802d0132173c01c85b715a20d0457a84450055010e0778b73035e00bc5b681f500162dc402c800316422bbc0168099007321ac2e7402f81de2dcc5ba800b16e2000c5908001001a02842228b1700b616545bc8aef005a004419085cf16de16c42dd84fb007e180c1a38b65008601e4351867b036e2d8c5a2813d0aa5003e0e9800109ee2f645bc400b801e2dbc00585b1005d002e00585a900c5003e005808300ce2c5a005c00f00162dd2007c04f162e003c1ad8b6f069a000c5908b73075600e418b8aef030616cc19f82ee801f025c5b7837900062c840348b35015e2dcc2c285d1001e03ac1fc80e8812f013c0418b1680d3002c54c8b7480170cc4577809d0015013e198809716ea2bbc5b9804f15322cd2027c2df0122000c59080c700d2013c5b7409795de) (ReplayFast.packedGroup 6 0x79412181a100b215bc116815f015a09941588c9d18ea20dc1b8811f041100ee2bb86fd0a3e00642b78573001a0e5c1dd83b905ea224c004803b00de090c1888a3f023a237c4b18c5e807700ec037401f87d227ac17f82f505f6007c2b9856f02a22b0c449803b8012090c607401f899e27ac1f4800d04f20e5c385893b08d21fc404d400d801a27ac0068527099e11d401d846f0922056400f8677042e0e5c2138a75012e03144b9847b0d423014114804880770034474401f801a088410f842509a227fc00f802705be1142006c2210a46003402d813a801b00341cb803b07ca10e40d3871680770104110821f0a4609e4267813b05f6296c0e9846d007628dc55e86d90ddd01060068279076e0ed4086401f84f20e5c26880750602010452d400d801a149c4a4400d801a148c171400d84f215ec00f86770b360b5c006401f8af609e400f889b05820b142e4401f8afa0e6c2be857b0a46007c15e854904f20e5c07c8a6103b9007e10f801f01ae15ec110827901b6039c07c80d301be044c12884670d55039e2be839a81a704dc06940db8afa087c2bd827901b5035e110821f04f20b0c2e480d7004d036e52d80f90735035e00f82210a4604ec2be82c313c2099206ac5c9004d019606e82210042152403240d3956e0772061ca5d003222b2057c6810032179a048c321004501fe05780910d9a01fc50b882115c21ff203fc6cd00fd02be2cc8ac281231b3423c809100ff09dc2cc80f1085215bc03f4091942e201a025c4dd009501fe3628c0302f609dc5f58009056209fc607406184020814442405f82da23f2028c2930fb900ee5d4822d00ba017c0308b3d171a0144597824704862dfc5d6898d027e024459280af00fe039c42f85e5197200ec23c872281232ea40288b2f047e017c5c68247048607b402e898d00b62c7c00d8ad5045a02443408427072e1c2c23483b881232dfc5ae8a430a0a199a028c05f171a017459e8ba9045a185c05885d718c6030c5928051048216845d6405180ba2cf430b85dd0b4e175c6488c8f016201845d7805b163e017c5c68051003a2dfc0f58231148612f40db8b0d035202441fe833318e9030e116805d167a185c2eb8c9100c22ebc02d8629163d013e02787dd0186031e1c680228187000c05e404f817a013c2538a5f0179013e06387df009e1f8c2b380c300321e9426b83350149031e01183890fb5030e05280bd093a000c01140bd8fc61f8404e87de816b143425d409d95da14cc5a888c88047008c3ff402f82ba08ca016c53110f608cc19e81f702b2103c52081d88047029401187a9018602743e7802f0fca00b4401402f816a1244011802f0f5102d604e87cf0186029401187a90c3e1a3c60289e700910276061809d017a029401187a909221d6c3f28049020a1f6204ec0a500461ea410080bd091e02743fe84a113a21f941078ab112cd027601187a9014a187c34786830d221f62011c4c1017a008c2cc8275009202d412e875b13a212443ec88030ffa14e43a2809c816b02d4061c4d7100502d606180b51005030e3e78049014a02f436086c3180a10cc51687fd018e028205ac7cf016a1f62011c023092202943f28205098202f424784a10ffa135427f868f13ae0122011c0a50fca081426080c30ffa125426a84ff0d1e30140248023018f056414987d88047133c565802281871f944018049017a02840ac80a5040a07043ec402f898a029405e848f0eb6012401787ce817b200424780bd100503065408004817b130415d40b7840a071205ac28b086902ce39580a48153108c5c140a5814a02a420f83e5155a1e441c48792815302cc3cf8b51015225c2059c7950a5e02a40528a5f09421e6c001879107121e4c21084490f4210ac29c82da815313043ce40a58f320294001838d0f21029e0a789eb013617ba052c79f014a029c1eb8aad000a2d440ac87a10f3e01243a5878c814f1e7c0528049015205640538793098e09aa053c79f014a012405986a1180a029a059cb5108f502a60028455158a2a041f384a8814f1cb417f83c107ce0fda052c79f095e02943c9800502b2131c3cf826b009102963d084cd0f3e12bc3cc838d0f221bec17c879b0e7e10b43cb841b0daa1e72034c59700d100b629d802c8143116c289409f85be0ddc46a84f8813b1304163409b85f605ba04cc4c90c25025e2e38a06811b28bc2be8a9a811314b430e408396a21542040c20500c5004e2608726801f004c04188d7011222f404088730f8e1f744e888b11076003c46c4013810221cc42087c711a612543ee86910d06004a044c87310821f1c04488d3092a18f43ee40899082020c46b8089093a000c46040898f8e21cc04088410106235c25082a1041e08042b48ab10669020604087c6810721cc3e384c50a8e2362040c4d711b101ae251844c80d3166413e406584ca095a027c531009101363198004809720b426a88288093012c03287c900920134027404980ca1f24025834d05fe01243de838d0cee1f0a032c04b029e2b940324067840a2a2a025c06700061e2c02587bf098e1f2c2b388fb0f91019e02580658f7e0e243de404b80ca000c02540658096019453c87cb15d2297c2cb849109421f143c584dd00ce0ec423940678f96159c13c83350f45019602580650f7a000e253800280cb012c53c8ae30f96)))) (q (q (ReplayFast.packedGroup 6 0xe45a8847b07ae0dd40608159015a00345a88551014e21d4038809e814f12ec5d984bb0a0e14b405389d2807302b40068b5108f60f5c2a88039115203042648159013e003a01ccb5108f60f7c05880ad001a2d4423d83d70976141c2a8852d155a0304186897502b2223c01c88c281632d4414b40ad897614d45a8855110522d4423d8551061a2062055c07d012d00e601c80a797ea339c05a82248143056404fc0890a0e144464c401f803e168a04cc01f0b11025e00f8ce481272c443ee408f899e006420a40878a2a17da041c4950c3d01ee42d8833110101de002805980e626d4026405580aa062c0cb8b7e80ab26dc5cc4053847e02fc076404580522094415804900320152014c059101a014c3f9859b084604d402280d9002a1edc014839900ee067c1f8807480ef01243db882b01c6013c26d82730c56040c31a879e8053012402987f304ee20ac2618569102e28a401480e3081e09cc0274045903a01dc40b8059008a014c3f9880d105612d4215883907f620ba03bc059101a19dc17d80758712008a02ec1350846166c537824f04dd016641580530fe6016400c87b7098a09dc2cd80f1099a1ccc28f881d0c6611d440b82e714a20c2a02dc4b30091016602d8bf500b1016e0ac805780ae012202cc0491056130429881d7105d015e149804e80ab1edc02785870f3d014e41780bd0f3e0a04024821b14121edc02982a51019014e26380490a62019a014c52f0679007e00f80290976007c29986f080771a8429686ba80531a84014803b0d4200a43e3403b8d420a34375874c80530a3401487350dd61d4a014c01f00b2015c3008082803f1bb4014803b003e015402986ca80ab007c389874300aa015c02e405380b6014c369405d8e4218140ae86fe80a70a0402a805704e218ac08180530131016e00f87190ea6015402b8735108e1c2200fc019003e017402d805500ae1d843bd87dd1022131c2b386470a5e163202ec05500ae1d5c3a184c70c121c8202dc38b00aa016402b87570ed61d943188689081e191c3a3403b80b609e401d85fd122606d4682405b8b2e0164029805700b617f46608a0f153a03d4575844e80b700a41f6805b0e421bdc3868a490e3a017439284230b2e28bc07d845280bb15b4297805300ae02642648bc280b7014c02b86d70d961b4c375862b0206026201dc1c7149100a6014803b00830fb403f403b8f0200ec014859b00aa016402b80d90186101c3b9403b8e2a1e043828731098a014c02b815d007618340e4403b80b2015c1a886310f0900a6014803b0f0a00a4372803b0ee6015402c8405085a1e0402c83fa807701fc370803b07d21b7201dc1c700fe0f5c02a805900ae17e432a866505ce0dec01d87c70e6a12dc3bf86e88077016402a85f90cd2103c37586d2805300a42cc81c7006900a639885310f0a159c02c80570c221e02013c3e900fd002e006801f004e00a401d800b084e09e4013810b00ee272c1cb8a75020e192c00f8041099e116c03782bd11da0ab402e80bf12e600140e7846d16a22c8c5478b3b0d0a2cb2020c01f008100ee00f800d04c200ec005842704f2009c4e58107003e003426784a900de293415e817f12aa029201dc027003e0034014c26300de00a2013c05b1396007c006802704c613d414c884d160202445ce4027872e016c30582f5001a016c03a8427072e00ec064801f1396009c0498ba10492023a013c545072e09e400582e90192003402d8075004e272c00f87d480eb0e5c04387770dc6038406785451455016e006805b00ea0a6202dc05b00eb133c01d83b70192003403a845b11da0e041114075801609e41cb82e90192003406785d9001a033c1db803b0192007c1cb827900160ba44e5800d070211bc0138223074212a202ec00d04f20e5c2a288ed0446052459c405b876e272c00f800d04c613d44268b9b1602011e18d80228077002c006839700760edc01d81cb02ea15bc1e583c517d608bc0d084d914e217ac03d833a807715bc28b8beb0012159414c8c9f07aa285c46f401f939600341cb83e900fe007c2b9852305322a6c04f8008803f27ac2138a2f072e15041f482d7019201fc5c185971402024c05080a68017109c1cb805d0076032c06480f701e6002c2a089eb111a0b5c5c18027012615ec00f400b807603dc06480cb00ba00341cb8041008e1514230806f11da088c0a486ad0015011e4e580231396011c25480410631011e01d83b7001a176c02e89cb0d0e1f540c24041801a098201dc0190c96272c4034029884e28bc32589288037007400d80d4803f1ab4563400d8052272c02084cf04f21fc400680dd0276007a006c279001a00a438589cb0076117c1cb893b0a921a1c02383b50cbe05f4159825a808f272c02084cf003f007c4724041801a00a4385803b003e09e423484cf084e055443682c08077272c2a4800d072e00a449d8abf01ba1c2c00f839d13bd00a6037804700760f9400f800d00b600241208243045a02ac02081a1028206f40148059196203e40b58175193a07940588c75106e0da4278405b808e15dc37e80190ade133c00f8bcd09520b92023c03b07ca15dc37e80190ade007c006847917da01bc11680090156090c1208235034206f40b581e5008218bc658838102ea06d40bb813f008d01060378009048206f4055823502d6) (q (ReplayFast.packedGroup 6 0xfa4026814f094205c4006807f041e0c1417a846d0a120a0c11e8b46809b00141f4807f0a9200341cb8a5f0ab615ec2b9857d0afe2d0c04a89e114fa006c3a4809a808b15d409c40418082001201ec03700b9008e1ec802280771274011403987f2304a013c237004d00de1cf8026802b15bc013401385ce0c2a005cb93166e0ffc5ca4005808a004c002801508b601340ac800b00721a846028051061a031a00ac005002a009c005800500ee05642a5803b05ee00da01dc0390d423014673852d017a15aa005c0051396002a002c049000a00ec01e8061099e01640ac8b510982027a030c4cf00b205645a887c7013e1ae400c88fe80b3299c02c403d800a00ec009803d061a01643e3815916a201c404f403d8ad200ec0098b5109820274186854b04b223ca01dc00500262d444a6803b007a22ac429403d803208e201dc239000a029400c890f007a00ec45788770f9a21f201ec94d121e2d445cf403b807a118c43c4005929a001401c86a10a5a1ed416a4005929a00e43508c050a5a006405f80048027004c1ba803b00c2278c00980a50a5a01943508c0505aa14442b488af13e22372032cb5100720a5c246847b0df6141c03640618032004e5a9800502b200ec052860f00c2004c26380650e4e22d2032c4c700c9004e4808013135101965a8808880c300e4350803b0a5a018446589a880c3131c053403d89aa153201dc0a5007600f40308023001e2d4421e806500ce00140ac80b7071222e43a5891480cf00140ac8b5100ce0e244ab40678aa21aa420886a70bfe14cc10287590b560a1c4f6819d06de007a032c00502b22d442a886a1180a02f2030c03d001e13d401d80050a960c342678279001e28dc032830902c500f601d80a510aa242201dc073004600ec264831e807701cc0118019007a2d442a886a1087a02942a5803b0b3609dc09a80bb10fa1f1c3a580ad0c0d00ee0138b510aa21a7c5dc84f500c2121c442803b0ec6030a030c07b09ea08b40138b510aa21a842178061016e0714260886f040e07ec3a280aa80c301ec2178b510aa21aa42088061110a0aa4143806680f72d442a8869f177214cc33a80610b562212039c01901ae00f62b784cd007a2d6427a403d807a133417c8bd1086e134c1f580f5089500f620b854b007a18b43b6830300e611943798a2680e713343b78252807b0e7c26685e70ade15242ea814b0882059401e8bd0802b005403982f7001615241b3807680e70bdc039401588321bf40398005182e1ddc00a89d9083215bc37e8b47001501ce006800a80e302c40514035806a009a02ec23b004d00a6037801912fa0024157816b067220da007c4230b361b8c12480d900ba02a400781d102d620dc4ed84b4801f108c124851f1512003c03f855900dd003e00c80050051002e0058049001e215402c8b510141003e266805902b2152c01184f5001e06445ac400f8d920bfc0aa8019077e01c400787dd0d7217ec486407180e22534122407181460f7c0154059800a0164002801916a2008c03880c9018101c627a8277000a13345ac81351422148428b851f0a4610244468aa7096a0484004406d80460f7444e81de80cf0e3c04c40558a861572013c0670fd6009c02a834d00e2201a02ac04100a9009e02a807f07da01542cc807f04ee009c03d842901e2006426680730a3e01bc2ac846f083a02bc2f38165021e244c0368aa5169228a203dc07112da264a013c02700a9019e0338048805b0a04016406780ce1ebc03d80551632006440f807d01fe0a0452f817309420e0c26e89a480fb029402a807b07da015440f8567084614c4040407b80ce1ebc0388023003229fc038801912d901c6001805480cf207c052815d0a1e013a02ac06700aa13d45a880390d4e1aa42ff841100f600640028159103e14cc038895f132e219c26382050eb20e2c0cc8ce913da06740f884df003d01c640f807b00aa0064002815900ce13d401c869f17721a84602822d16a214cc0f084870cea01c4149808f03ce0a3c03e809680e301540338071117501ee068807b00aa019c27a80390d4230141498aed127901ee068806700f6015440f81c5118a2282068c05500ce22ec3e388710406071440f408f80aa00e43508c05003200140ac808f107e0a4c428408f80aa00640478071103d023e02a800502b200e43508c05044a0a4c288850d147a24aa033c055103e2d442a88ce700ce14b44fc81d680cf015440f8019000a05645a880490e96015440f8b51099e019c13b859b026a2d6405d8a9080cf0064068892a80ab036c4cc84c7127e21a446889fb032a0354267827901b6266435782cf0466328c5fa815900ce25841c589bf0846142c09a8055011d019e033881e81ab228c4e280d5127d036e49f80191146271406ac0d511a1035e5f58ace81ab161c43440d3862e008a01bc4a9006d02a600c859b01b202a4165867b011d033e13b80f0819701242c987dc81930f7448d40c38992130443e40c18f6a2e4205fc15905aa02f6569829301fd02d64308790816300ac1ed88da80a3014402440a395a61d744fa403b807600e204bc0a306da025a055c0ab051d00be264802e80ab09ec14d401180aa0042056cc0519b60314214828d04ee138c2f0813506b610ec14d40a780721a845a8852d05aa218c4a04071907e02dc3e34039815a) (ReplayFast.packedGroup 5 0x8400e80731136002403d8b550af615cc2be857f00ee051429583cf04b600cc04481068013005c012801d113601cc22f80210922005418988eb0a12022c053808f001202142958167029a00dc01c8a7900fa0064055407d814a253403587b500160cf403e84010122066a047c02501620c4a042c07304b600241e7852a80fb027c134804e806b00d403e4081802e007401085d900ee15ec23a853702b201240498855046501a6042802500d20c4a011c0a10132023c0118750808b00d40224069802a021403484ef02f101a601a80808023063400880690046023a02ac181006a02ca007c00f1069001602a8004810f021c00240b1801e3022057cac3000902b6007850280d301a4002406b801e01aa031c063000902ae05c80048153003c45340a7801e0a42051cbe9000902860078496813f003c251409d8c42001204dc2f100090266007827c812f2c6400240958ac20012047c00f11e102360078a008113003c22c408197a6001203fc3ef000901f62b1800480f7156c00240778b2e0012039c543000901c62a0800480db003c14c4067801e0a72032c00f0fcd018600787ec80bb003c3fa405b801e1fba02cc4a500090146007820e809b156400240458abe0012020c00f0f4d00d6007825e8067003c2e5403194be001200ac4a10009000e001800480270a04027400f801a003c00a880500820e2c408400f929a01142678015006a004c00782e7112200ca007c005001e09743e884cf0062202429e804904320e5403f83d7052a115c4054013800a0114267803500fe0f5c263801300670014267807f001e1564024803308ed011600a8041014a0124022802f805e013a022c7ab0f6100ce0ac8233009d0056002807f001e156400a8599019d00c6002800d00660014018807e80531b3c002400f800a00a4007813504ee1664253806f01e2201a014c7410009003e002800f04ee1664166804d0cf600a413b800d0c49003e022800f005300a40268806808b00142cc827705920b340268029186a003403f804517de03340724045800a014402286b304ee166416680290b7230d4006805908ea1604086868d06250166002807f04ee166416685b90a4e070a028c00516160f1a026c0050b3209dc03780f0806b00142cc803480531b340024015800a1d6c28b83c7000a00542bc857700fe0f14117833109b200244898637056200a40f982828037001429f855d0af600c45e9400d800a006c0a7854107d200341cb85e8803715041f4807f1586128422d830f0af615cc2bf8597011a1c6c237847100362be2006c005029e0fa40068ae5009a19dc1de80c510aa016c049404d800a))) (q (q (ReplayFast.packedGroup 4 0x15ec046830f00861912005c00100de001c004800f000a15f42bf800b04960f2c4e18221015202240068a28801f0054003400b87860022003c007001201fc2758b09018e0cb2003c007001201fc00783cb001615c2007c00900fe201c023800900fe14241e2800d07ae10a44ae803d097e13ac18584e1174d002e00080b101350006052802900160124000808702b2209c03081d50fa5002e00080c700b2006a000c00900fe00a4007800b03020002007c0a5030210a400c805112aa1cac266846d14a9002e03a80b5018e017c4ce4009812a0274005800d001205f2005c095001e002c051846d0165002e04a80a7013a002a007c00f01a60244581400f9746011c582400b80162c1402385711745002e06980910ae22c0a004c025006623ac0088b130012112c02980288013009401988eb002225340a4852900120c4c0458067030201c428480ad014e008c00780c7102214bc005400f974202aa005c7dd009200ac19e8233081e032c53280e3004e002c0dc800e80230024038804500220024019802506260604053850900d2008400e801702c6015200bc57d0af6117c00b8c3b02ae11b41b0807901010046004802500660c4c04580670302029c00880348067002400a80af149a15ec028814500da004600880a4801301a400b845f004a) (ReplayFast.packedGroup 3 0x201a004c479012e13ac02581b0800b00243dc8049001202940ae84c9000a012430d82250a22196a002c5ad000a20b2004c0a509ba002404f8013007d0026003849109ba159c0248531066a0102003c00700120064407800300e9002602487b9005e0292003c00d0012159c024800714f202940358051000600ec57f800b10f62794169828709be031c00f400b8f6a0026003804900120064448400984f2133c2b3802d009d001e003803100120064032400987160182003c00d0082132402e856714f2012419e840d014a057402b4001809a0002002c4d501050006014800107960022000c007001600540008255000a)) (q (ReplayFast.packedGroup 1 0x54002800100ea00644044001800a20a42b38049014a016c1028007000214c43d984c90846018a004c007002a00140638820800b001400180090032) (ReplayFast.packedGroup 0 0x18009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23679 : (runProg 6 (evenMask 217) (s23679,get4 s23679 0) p23679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h3 h12 h15 h28 h30 h40 h46 h56 h64 h68 h76 h78 h84 h87 h90 h93 h99 h107 h114 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s23679 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4847 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u56 Z1195 56),(R Z6024 u68 68),(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2313,Z3515⟩,⟨⟨(R u71 Z318 71),Z5239,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1557,Z6408,Z1557,Z1557⟩,(R u99 Z2645 99),Z3801⟩,⟨⟨(R u78 Z695 78),(R Z5463 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1756,(R (R Z6839 u28 28) u68 68),Z1756,Z1756⟩,(R u57 Z2935 57),(R Z4172 u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5689 u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u71 Z2023 71),Z7632,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3207 126),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4884 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1277 121),Z6120,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2388 126),Z3574⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5288 u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1606,Z6484,Z1606,Z1606⟩,(R u114 Z2694 114),Z3859⟩,⟨⟨(R u71 Z751 71),(R (R Z5520 u93 93) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1836 40),(R Z7097 u28 28),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u121 Z2959 121),(R Z4263 u90 90)⟩,⟨⟨Z1027,Z5736,Z1027,Z1027⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7740 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3320,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5081 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1372,Z6232,Z1372,Z1372⟩,Z2461,Z3633⟩,⟨⟨(R u65 Z430 65),(R Z5356 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1650,Z6580,Z1650,Z1650⟩,(R u62 (R u56 Z2774 56) 62),Z3882⟩,⟨⟨(R u1 Z828 1),(R (R Z5565 u93 93) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,Z7489,Z1897,Z1897⟩,(R u121 (R u107 Z3047 107) 121),Z4364⟩,⟨⟨Z1083,(R Z5822 u127 127),Z1083,Z1083⟩,(R Z2188 u122 122),Z3375,(R (R (R Z4789 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5141 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6304,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u121 Z2547 121),Z3733⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5420 u93 93),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6795 u68 68),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2836,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R u114 Z897 114),Z5630,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1971 u104 104),Z7566,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3121 u122 122),Z4527⟩,⟨⟨Z1128,Z5930,Z1128,Z1128⟩,(R (R Z2264 u12 12) u43 43),Z3441,(R (R (R Z4824 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4854 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1203,Z6044,Z1203,Z1203⟩,Z2336,Z3522⟩,⟨⟨(R u71 Z326 71),Z5248,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1564,Z6416,Z1564,Z1564⟩,(R u99 Z2651 99),Z3809⟩,⟨⟨(R u78 Z702 78),(R Z5487 u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z6847 u28 28) u68 68),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,(R u57 Z2939 57),(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z974,(R Z5701 u127 127),Z974,Z974⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z7646 u28 28),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3228,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4897 u12 12) u76 76) u127 127),Z35,Z35⟩,⟨(R Z1312 u28 28),Z6172,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u126 (R u78 Z2394 78) 126),Z3593⟩,⟨⟨(R u71 Z368 71),(R Z5297 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6500,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2717 u84 84) u120 120),Z3864⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u15 15),(R Z5525 u93 93),(R (R (R Z780 u12 12) u14 14) u15 15),(R (R (R Z780 u12 12) u14 14) u15 15)⟩,⟨(R u99 Z1847 99),(R Z7217 u28 28),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u121 Z2963 121),(R Z4288 u90 90)⟩,⟨⟨Z1046,(R (R Z5749 u117 117) u127 127),Z1046,Z1046⟩,⟨Z2136,(R Z7764 u28 28),Z2136,Z2136⟩,Z3331,(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5098 u84 84) u117 117),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1376,Z6248,Z1376,Z1376⟩,(R Z2501 u104 104),Z3670⟩,⟨⟨(R u78 Z473 78),(R Z5375 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1655,Z6600,Z1655,Z1655⟩,(R u62 (R u56 Z2787 56) 62),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5577 u93 93) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),Z7497,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4380 u93 93)⟩,⟨⟨(R Z1101 u30 30),(R Z5843 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u107 (R u99 Z2223 99) 107),Z3384,(R (R (R Z4797 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z270,(R Z5170 u84 84),Z270,Z270⟩,⟨Z1461,Z6328,Z1461,Z1461⟩,(R u114 Z2596 114),Z3741⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5427 u93 93) u117 117),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1723,(R Z6804 u68 68),Z1723,Z1723⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z919,(R (R Z5649 u117 117) u127 127),Z919,Z919⟩,⟨Z1977,Z7584,Z1977,Z1977⟩,(R u62 (R u57 Z3129 57) 62),Z4548⟩,⟨⟨(R u7 Z1139 7),(R Z5964 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2271 107),Z3447,(R (R Z4828 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4861 u12 12) u76 76),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6060,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2345,Z3545⟩,⟨⟨(R u7 Z335 7),Z5258,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1577 u15 15),Z6448,(R Z1577 u15 15),(R Z1577 u15 15)⟩,Z2666,Z3829⟩,⟨⟨(R u71 Z736 71),(R (R Z5505 u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z6883 u68 68),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,(R u57 Z2944 57),(R Z4200 u93 93)⟩,⟨⟨Z982,(R Z5716 u127 127),Z982,Z982⟩,⟨(R u40 Z2052 40),(R Z7695 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R Z3232 u64 64),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5062 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1353,Z6188,Z1353,Z1353⟩,(R (R Z2423 u15 15) u43 43),Z3610⟩,⟨⟨(R u1 Z398 1),(R Z5320 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1638,Z6525,Z1638,Z1638⟩,Z2735,Z3874⟩,⟨⟨(R u78 Z798 78),(R (R Z5538 u93 93) u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1871,Z7308,Z1871,Z1871⟩,(R u62 (R u57 Z2972 57) 62),(R Z4307 u90 90)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5773 u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2167,Z7851,Z2167,Z2167⟩,Z3351,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5107 u84 84) u93 93),Z194,Z194⟩,⟨Z1388,Z6260,Z1388,Z1388⟩,(R Z2505 u104 104),Z3691⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5395 u90 90),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u1 Z1666 1),Z6672,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2818 126),(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5588,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1927 40),Z7510,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R (R Z3094 u28 28) u64 64),(R Z4416 u93 93)⟩,⟨⟨Z1114,(R Z5868 u127 127),Z1114,Z1114⟩,(R u107 (R u99 Z2232 99) 107),Z3412,(R (R Z4802 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5200 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1471 u30 30),Z6356,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R u114 Z2608 114) u122 122),Z3754⟩,⟨⟨(R Z651 u93 93),Z5433,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u114 Z1741 114),(R Z6809 u68 68),(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z940 u3 3),(R Z5659 u117 117),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1992 7),(R Z7591 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4636 u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z5980 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2279,Z3471,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1239 57),Z6100,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2380 126),Z3566⟩,⟨⟨(R u7 Z339 7),(R Z5273 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6460,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u56 Z2683 56),Z3840⟩,⟨⟨(R u71 Z745 71),(R Z5513 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 Z1830 40),Z6976,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u121 Z2955 121),(R Z4251 u127 127)⟩,⟨⟨(R Z992 u28 28),Z5730,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2115 121),Z7728,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3303 126),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5069 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),Z6200,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u107 Z2434 107),Z3615⟩,⟨⟨(R u65 Z421 65),(R Z5341 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1642,(R Z6548 u28 28),Z1642,Z1642⟩,Z2743,Z3878⟩,⟨⟨Z811,(R (R Z5550 u93 93) u127 127),Z811,Z811⟩,⟨Z1888,Z7349,Z1888,Z1888⟩,(R u57 Z3029 57),(R Z4316 u93 93)⟩,⟨⟨Z1077,(R Z5788 u127 127),Z1077,Z1077⟩,(R Z2183 u122 122),Z3357,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1392,Z6288,Z1392,Z1392⟩,(R Z2530 u50 50),Z3710⟩,⟨⟨Z531,(R (R Z5402 u90 90) u127 127),Z531,Z531⟩,⟨(R u65 Z1692 65),Z6704,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2828 56),(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z864,Z5610,Z864,Z864⟩,⟨(R Z1949 u46 46),Z7520,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3117,(R Z4467 u127 127)⟩,⟨⟨Z1124,Z5890,Z1124,Z1124⟩,Z2253,Z3425,(R (R (R Z4814 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨Z296,(R Z5221 u127 127),Z296,Z296⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6380,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2613,Z3769⟩,⟨⟨(R u78 Z689 78),Z5441,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u114 Z1750 114),(R (R Z6829 u28 28) u68 68),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u56 Z2885 56),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z958,(R Z5671 u127 127),Z958,Z958⟩,⟨(R u71 Z2018 71),(R Z7596 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3199 126),(R Z4660 u117 117)⟩,⟨⟨Z1183,(R Z5996 u68 68),Z1183,Z1183⟩,Z2295,Z3501,(R (R Z4839 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u56 Z1197 56),(R Z6028 u68 68),(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R Z2316 u46 46),Z3517⟩,⟨⟨(R u71 Z320 71),Z5240,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1558,(R Z6409 u28 28),Z1558,Z1558⟩,Z2646,Z3803⟩,⟨⟨(R u78 Z699 78),Z5468,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u114 Z1757 114),(R (R Z6840 u28 28) u68 68),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u57 Z2936 57),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5691,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z7637,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,(R u126 Z3208 126),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6136,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u126 (R u78 Z2390 78) 126),Z3575⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5290,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1614,Z6488,Z1614,Z1614⟩,(R u114 Z2695 114),Z3860⟩,⟨⟨Z754,(R Z5521 u93 93),Z754,Z754⟩,⟨(R u40 Z1837 40),(R Z7135 u28 28),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u121 Z2960 121),(R Z4272 u90 90)⟩,⟨⟨Z1032,(R Z5737 u127 127),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7744 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3321,(R (R (R Z4768 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1373,Z6236,Z1373,Z1373⟩,(R u40 Z2463 40),Z3635⟩,⟨⟨(R u65 Z431 65),(R (R Z5362 u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1651,Z6588,Z1651,Z1651⟩,(R u62 Z2780 62),Z3883⟩,⟨⟨(R u1 Z830 1),(R Z5567 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,Z7490,Z1902,Z1902⟩,(R u121 Z3048 121),(R Z4371 u93 93)⟩,⟨⟨Z1088,(R Z5828 u117 117),Z1088,Z1088⟩,(R u107 (R u99 Z2217 99) 107),Z3376,(R (R (R Z4792 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5144 u84 84) u117 117),Z247,Z247⟩,⟨(R (R Z1445 u76 76) u84 84),Z6308,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2548 121),Z3735⟩,⟨⟨Z599,(R Z5421 u93 93),Z599,Z599⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z6796 u28 28) u68 68),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2837,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u114 Z909 114),(R Z5631 u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1974 u104 104),(R Z7568 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z3123 u122 122),Z4528⟩,⟨⟨(R u7 Z1132 7),Z5942,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2267 u12 12) u43 43),Z3443,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1222,Z6048,Z1222,Z1222⟩,Z2339,Z3524⟩,⟨⟨(R u71 Z331 71),Z5251,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1566,Z6428,Z1566,Z1566⟩,(R u99 Z2655 99),Z3823⟩,⟨⟨(R u78 Z703 78),Z5489,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z6854 u68 68),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,(R u57 Z2940 57),(R (R Z4188 u84 84) u127 127)⟩,⟨⟨Z976,(R (R Z5704 u117 117) u127 127),Z976,Z976⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z7650 u28 28),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3229,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6176,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2401,Z3594⟩,⟨⟨Z387,(R Z5303 u117 117),Z387,Z387⟩,⟨Z1634,Z6504,Z1634,Z1634⟩,Z2723,Z3866⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5534 u93 93),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u99 Z1852 99),(R Z7238 u28 28),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R (R u121 Z2964 121) u122 122),(R Z4296 u90 90)⟩,⟨⟨Z1047,(R Z5752 u127 127),Z1047,Z1047⟩,⟨Z2151,(R Z7768 u28 28),Z2151,Z2151⟩,Z3333,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z5101 u84 84) u127 127),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1378,Z6252,Z1378,Z1378⟩,(R Z2502 u104 104),Z3672⟩,⟨⟨(R u78 Z484 78),(R (R Z5378 u90 90) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1656,Z6628,Z1656,Z1656⟩,(R u62 Z2792 62),(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5580 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u117 117),Z7499,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3071,(R Z4392 u93 93)⟩,⟨⟨Z1103,(R Z5846 u127 127),Z1103,Z1103⟩,(R u107 (R u99 Z2224 99) 107),Z3385,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z5183 u84 84) u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1464,Z6340,Z1464,Z1464⟩,(R u114 Z2598 114),Z3750⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5429 u93 93),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1734,(R Z6805 u68 68),Z1734,Z1734⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨Z922,(R Z5652 u127 127),Z922,Z922⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7586,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4551 u127 127)⟩,⟨⟨(R u7 Z1141 7),(R Z5968 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2273 107),Z3449,(R (R Z4830 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4863 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1232 u87 87) u120 120),Z6068,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,Z2346,Z3548⟩,⟨⟨(R u7 Z336 7),(R Z5264 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1578 u15 15),Z6452,(R Z1578 u15 15),(R Z1578 u15 15)⟩,(R u56 Z2671 56),Z3830⟩,⟨⟨(R u71 Z739 71),(R Z5508 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6918,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z2945 57),Z4203⟩,⟨⟨Z983,Z5725,Z983,Z983⟩,⟨Z2083,Z7699,Z2083,Z2083⟩,(R Z3233 u64 64),(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5065 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,Z6192,Z1358,Z1358⟩,(R Z2425 u15 15),Z3611⟩,⟨⟨(R u1 Z402 1),(R (R Z5323 u90 90) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1639,Z6528,Z1639,Z1639⟩,Z2738,Z3875⟩,⟨⟨(R u78 Z799 78),(R Z5544 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1874,Z7309,Z1874,Z1874⟩,(R u57 Z3019 57),(R Z4308 u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5779 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2171,Z3352,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5108 u84 84) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1389,Z6264,Z1389,Z1389⟩,(R Z2506 u104 104),Z3696⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R Z5398 u90 90),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨(R u1 Z1677 1),Z6692,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2825,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨(R u65 Z854 65),Z5591,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1928 40),(R Z7512 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z1119,(R (R Z5871 u117 117) u127 127),Z1119,Z1119⟩,(R u107 (R u99 Z2233 99) 107),Z3413,(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5201 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1472 u30 30),Z6360,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R u114 Z2610 114) u122 122),Z3756⟩,⟨⟨(R u78 Z679 78),Z5435,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u114 Z1744 114),(R Z6814 u68 68),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z4123 u84 84)⟩,⟨⟨(R Z941 u3 3),Z5661,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u7 Z1993 7),(R Z7593 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3195 126),Z4643⟩,⟨⟨(R u7 Z1148 7),(R Z5984 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2282,Z3472,(R (R Z4836 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),Z6104,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2382 126),Z3568⟩,⟨⟨(R u7 Z340 7),Z5275,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6464,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,(R u56 Z2684 56),Z3841⟩,⟨⟨(R u71 Z746 71),(R Z5514 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1831 40),Z6980,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u121 Z2956 121),(R Z4256 u90 90)⟩,⟨⟨(R Z995 u28 28),(R Z5731 u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u121 Z2117 121),(R Z7733 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3306 126),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5072 u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1364 u28 28),Z6212,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2451 u127 127),Z3616⟩,⟨⟨(R u65 Z422 65),(R Z5344 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1643,(R Z6560 u28 28),Z1643,Z1643⟩,Z2744,Z3879⟩,⟨⟨(R u1 Z814 1),(R Z5559 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R Z7360 u28 28),Z1893,Z1893⟩,(R u57 Z3031 57),Z4319⟩,⟨⟨Z1079,Z5818,Z1079,Z1079⟩,(R Z2185 u122 122),Z3359,(R (R (R Z4786 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5119 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1393,Z6292,Z1393,Z1393⟩,(R u121 (R u114 Z2535 114) 121),Z3713⟩,⟨⟨(R u107 Z532 107),(R (R Z5413 u90 90) u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u65 Z1694 65),Z6708,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2829 56),(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z866,Z5615,Z866,Z866⟩,⟨Z1957,(R Z7529 u28 28),Z1957,Z1957⟩,(R Z3118 u122 122),Z4472⟩,⟨⟨Z1125,Z5902,Z1125,Z1125⟩,Z2254,Z3427,(R (R (R Z4815 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5222 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1553,Z6392,Z1553,Z1553⟩,Z2620,Z3784⟩,⟨⟨(R u78 Z690 78),(R Z5442 u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u114 Z1752 114),(R Z6830 u68 68),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u56 (R u40 Z2888 40) 56),(R Z4132 u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5680,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u71 Z2019 71),Z7601,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3201 126),(R Z4671 u127 127)⟩,⟨⟨(R u56 Z1189 56),(R Z6000 u68 68),(R u56 Z1189 56),(R u56 Z1189 56)⟩,Z2306,Z3503,(R (R Z4842 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4849 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u56 Z1200 56),Z6036,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R Z2319 u46 46),Z3519⟩,⟨⟨(R u71 Z322 71),(R Z5243 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1560,(R Z6411 u28 28),Z1560,Z1560⟩,(R u99 Z2647 99),Z3805⟩,⟨⟨(R u78 Z700 78),(R Z5469 u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u114 Z1758 114),(R (R Z6844 u28 28) u68 68),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u57 Z2937 57),(R Z4183 u84 84)⟩,⟨⟨Z971,(R Z5692 u127 127),Z971,Z971⟩,⟨(R u56 (R u40 Z2038 40) 56),Z7639,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,(R u126 Z3209 126),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4887 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6160,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u126 Z2391 126),Z3589⟩,⟨⟨(R u71 Z362 71),(R Z5294 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6492,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2700,Z3861⟩,⟨⟨Z758,(R Z5522 u93 93),Z758,Z758⟩,⟨Z1838,Z7168,Z1838,Z1838⟩,(R u121 Z2961 121),(R Z4275 u90 90)⟩,⟨⟨Z1038,(R Z5743 u117 117),Z1038,Z1038⟩,⟨(R u121 Z2126 121),(R Z7746 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322,(R (R (R Z4770 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5088 u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1374,Z6240,Z1374,Z1374⟩,(R u40 Z2472 40),Z3663⟩,⟨⟨Z440,(R Z5363 u90 90),Z440,Z440⟩,⟨Z1652,Z6592,Z1652,Z1652⟩,(R u62 Z2781 62),Z3885⟩,⟨⟨(R u65 Z840 65),(R (R Z5568 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z7491 u28 28),Z1919,Z1919⟩,(R u121 (R u107 Z3058 107) 121),(R Z4372 u93 93)⟩,⟨⟨(R Z1098 u30 30),(R Z5833 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u107 (R u99 Z2220 99) 107),Z3378,(R (R (R Z4794 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5153 u84 84) u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6312 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u114 Z2589 114),Z3738⟩,⟨⟨Z618,(R Z5423 u93 93),Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z6797 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2839,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5636,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1975,(R Z7578 u28 28),Z1975,Z1975⟩,Z3124,(R Z4539 u117 117)⟩,⟨⟨(R u7 Z1135 7),(R Z5956 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2269 107),Z3445,(R (R Z4826 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4857 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6052,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2342,Z3527⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z5256,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1568,Z6440,Z1568,Z1568⟩,(R u99 Z2658 99),Z3826⟩,⟨⟨(R u78 Z704 78),(R Z5493 u127 127),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z6879 u68 68),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,(R u57 Z2941 57),(R Z4191 u90 90)⟩,⟨⟨Z977,(R Z5707 u127 127),Z977,Z977⟩,⟨(R u56 (R u40 Z2047 40) 56),Z7683,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3230,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z6180,Z1341,Z1341⟩,Z2404,Z3596⟩,⟨⟨(R u1 Z389 1),(R Z5308 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1635,Z6512,Z1635,Z1635⟩,Z2729,Z3868⟩,⟨⟨(R u78 Z787 78),(R Z5535 u93 93),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1858,(R Z7255 u28 28),Z1858,Z1858⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z1049,(R Z5764 u117 117),Z1049,Z1049⟩,⟨(R Z2157 u46 46),Z7792,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3335,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5102 u84 84) u93 93),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1379,(R Z6255 u28 28),Z1379,Z1379⟩,Z2503,Z3689⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5381 u90 90) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1658,Z6664,Z1658,Z1658⟩,(R u126 (R u114 Z2815 114) 126),(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z7500,Z1924,Z1924⟩,(R Z3092 u64 64),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z1105,(R Z5852 u127 127),Z1105,Z1105⟩,(R u107 (R u99 Z2226 99) 107),Z3386,(R (R (R Z4799 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1469 u30 30),Z6348,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u114 Z2602 114),Z3752⟩,⟨⟨(R Z625 u15 15),(R (R Z5430 u93 93) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1735 u50 50),(R Z6807 u68 68),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z926,Z5655,Z926,Z926⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7588 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u62 (R u57 Z3131 57) 62),Z4584⟩,⟨⟨(R u7 Z1143 7),(R Z5972 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2274 107),Z3469,(R (R Z4831 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z6080,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,Z2347,Z3563⟩,⟨⟨(R u7 Z337 7),(R Z5267 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1579 u15 15),(R Z6455 u28 28),(R Z1579 u15 15),(R Z1579 u15 15)⟩,(R u56 Z2673 56),Z3833⟩,⟨⟨(R u71 Z740 71),(R Z5510 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,Z6957,Z1818,Z1818⟩,(R u57 Z2948 57),Z4247⟩,⟨⟨Z986,Z5727,Z986,Z986⟩,⟨(R u57 Z2089 57),Z7702,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3234 u64 64),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5066 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1359,(R Z6195 u28 28),Z1359,Z1359⟩,(R (R Z2427 u15 15) u43 43),Z3613⟩,⟨⟨(R u65 Z415 65),(R (R Z5326 u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1640,Z6532,Z1640,Z1640⟩,Z2740,Z3876⟩,⟨⟨(R u78 Z800 78),(R Z5546 u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1879,(R Z7322 u28 28),Z1879,Z1879⟩,(R u57 Z3020 57),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5782 u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,Z2173,Z3353,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5110 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1390,Z6272,Z1390,Z1390⟩,Z2507,Z3707⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R Z5399 u90 90) u117 117),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43)⟩,⟨(R u1 Z1678 1),Z6696,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u56 Z2826 56),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R u65 Z856 65),Z5596,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1936 40),Z7513,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3102,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z1121,(R Z5874 u68 68),Z1121,Z1121⟩,(R u107 Z2238 107),Z3422,(R (R (R Z4809 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z292,(R (R Z5207 u90 90) u127 127),Z292,Z292⟩,⟨(R u126 Z1541 126),(R Z6364 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R u114 Z2611 114) u122 122),Z3757⟩,⟨⟨(R u78 Z680 78),Z5436,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u114 Z1746 114),(R Z6816 u68 68),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u56 Z2882 56),(R Z4124 u84 84)⟩,⟨⟨(R Z942 u3 3),(R Z5662 u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1997 7),(R Z7594 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3197 126),Z4644⟩,⟨⟨(R u7 Z1149 7),(R Z5988 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2285,Z3475,(R (R (R Z4837 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4881 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),Z6108,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 (R u78 Z2384 78) 126),Z3570⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5276 u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6472,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u56 Z2685 56),Z3854⟩,⟨⟨(R u71 Z748 71),(R (R Z5517 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,Z6990,Z1833,Z1833⟩,(R u121 Z2957 121),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R Z996 u28 28),Z5733,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2119 121),(R Z7737 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3315 u120 120) u127 127),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5078 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,Z6224,Z1368,Z1368⟩,Z2454,Z3619⟩,⟨⟨(R u65 Z424 65),(R Z5345 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1646,(R Z6568 u28 28),Z1646,Z1646⟩,Z2745,Z3880⟩,⟨⟨(R u1 Z817 1),(R (R Z5562 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z7393,Z1894,Z1894⟩,(R u57 Z3033 57),Z4344⟩,⟨⟨Z1080,(R Z5819 u117 117),Z1080,Z1080⟩,(R Z2186 u122 122),Z3372,(R (R (R Z4787 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5123 u84 84) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1427,Z6296,Z1427,Z1427⟩,(R u121 (R u114 Z2541 114) 121),Z3725⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1695 65),Z6712,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 Z2830 56),(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z875,(R Z5616 u127 127),Z875,Z875⟩,⟨Z1968,Z7562,Z1968,Z1968⟩,(R Z3119 u122 122),Z4496⟩,⟨⟨Z1126,Z5910,Z1126,Z1126⟩,Z2256,Z3428,(R (R (R Z4819 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5231 u93 93) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1554,Z6400,Z1554,Z1554⟩,Z2635,Z3787⟩,⟨⟨(R u78 Z692 78),Z5457,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u114 Z1754 114),(R Z6835 u68 68),(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u56 (R u40 Z2897 40) 56),(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5683 u117 117),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7603,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3202 126),(R Z4672 u127 127)⟩,⟨⟨(R u56 Z1191 56),(R Z6008 u68 68),(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2308,Z3505,(R (R Z4844 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4852 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u56 Z1201 56),Z6040,(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R Z2320 u46 46),Z3521⟩,⟨⟨(R u71 Z324 71),(R Z5246 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1562,(R Z6412 u28 28),Z1562,Z1562⟩,(R u99 Z2649 99),Z3806⟩,⟨⟨(R u78 Z701 78),(R Z5472 u127 127),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1760,(R (R Z6846 u28 28) u68 68),Z1760,Z1760⟩,(R u57 Z2938 57),(R Z4184 u84 84)⟩,⟨⟨Z973,(R Z5698 u117 117),Z973,Z973⟩,⟨(R u40 Z2041 40),Z7641,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u126 (R Z3210 u122 122) 126),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4888 u12 12) u76 76) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6168,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u126 (R u78 Z2393 78) 126),Z3591⟩,⟨⟨(R u71 Z363 71),Z5296,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6496 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u114 Z2706 114),Z3862⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u15 15),(R Z5524 u93 93),(R (R (R Z779 u12 12) u14 14) u15 15),(R (R (R Z779 u12 12) u14 14) u15 15)⟩,⟨(R u99 Z1846 99),Z7203,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u121 Z2962 121),(R Z4284 u90 90)⟩,⟨⟨Z1044,(R Z5748 u117 117),Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z7747 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R Z5089 u84 84),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1375,Z6244,Z1375,Z1375⟩,Z2490,Z3666⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5374 u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1654,Z6596,Z1654,Z1654⟩,(R u62 (R u56 Z2786 56) 62),Z3886⟩,⟨⟨(R u65 Z843 65),(R (R Z5571 u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),Z7492,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z3059 121),(R Z4379 u93 93)⟩,⟨⟨(R Z1100 u30 30),(R (R Z5834 u117 117) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u107 Z2222 107),Z3382,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z5168 u84 84) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1458,Z6316,Z1458,Z1458⟩,(R u114 Z2592 114),Z3739⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5424 u93 93),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1712,(R Z6802 u68 68),Z1712,Z1712⟩,Z2842,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z917,(R Z5637 u127 127),Z917,Z917⟩,⟨(R Z1976 u104 104),Z7579,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4540 u117 117)⟩,⟨⟨(R u7 Z1137 7),(R Z5960 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2270 107),Z3446,(R (R Z4827 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6056,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2344,Z3531⟩,⟨⟨Z334,(R Z5257 u127 127),Z334,Z334⟩,⟨(R Z1574 u15 15),Z6444,(R Z1574 u15 15),(R Z1574 u15 15)⟩,Z2661,Z3827⟩,⟨⟨(R u71 Z733 71),(R Z5502 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6880 u68 68),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R u57 Z2943 57),(R Z4192 u90 90)⟩,⟨⟨Z980,(R Z5713 u117 117),Z980,Z980⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z7688 u28 28),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3231,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1352,Z6184,Z1352,Z1352⟩,Z2415,Z3609⟩,⟨⟨(R u1 Z392 1),(R (R Z5309 u117 117) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1637,Z6524,Z1637,Z1637⟩,Z2732,Z3873⟩,⟨⟨(R u78 Z788 78),(R Z5537 u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R Z1870 u68 68) u104 104),Z7288,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5770 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2161 u46 46),Z7838,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3341,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R (R Z5104 u84 84) u93 93),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1384,(R Z6256 u28 28),Z1384,Z1384⟩,(R Z2504 u104 104),Z3690⟩,⟨⟨Z493,(R (R Z5393 u90 90) u117 117),Z493,Z493⟩,⟨Z1659,Z6668,Z1659,Z1659⟩,(R u126 (R u114 Z2816 114) 126),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R Z5586 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1925 40),Z7503,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z1108,(R Z5864 u117 117),Z1108,Z1108⟩,(R u107 (R u99 Z2230 99) 107),Z3388,(R (R Z4801 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,(R Z5195 u90 90),Z289,Z289⟩,⟨(R Z1470 u30 30),Z6352,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R u114 Z2607 114) u122 122),Z3753⟩,⟨⟨(R u78 Z632 78),Z5432,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1738 u50 50),(R (R Z6808 u28 28) u68 68),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R Z938 u3 3),Z5656,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z7589 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u126 (R u121 Z3156 121) 126),Z4624⟩,⟨⟨(R u7 Z1145 7),(R Z5976 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 Z2276 107),Z3470,(R (R Z4833 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4866 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,Z6092,Z1235,Z1235⟩,(R u126 Z2377 126),Z3564⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5270,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1585,(R Z6456 u28 28),Z1585,Z1585⟩,Z2675,Z3835⟩,⟨⟨(R u71 Z742 71),(R Z5511 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1829 40),(R Z6961 u28 28),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u121 Z2954 121),Z4248⟩,⟨⟨Z989,(R Z5728 u117 117),Z989,Z989⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7703,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3302 126),(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5068 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,(R Z6196 u28 28),Z1360,Z1360⟩,(R u107 Z2428 107),Z3614⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1641,(R Z6536 u28 28),Z1641,Z1641⟩,Z2741,Z3877⟩,⟨⟨(R Z809 u76 76),(R (R Z5547 u93 93) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1885,Z7344,Z1885,Z1885⟩,(R u57 Z3022 57),(R (R Z4312 u90 90) u127 127)⟩,⟨⟨Z1076,(R (R Z5785 u117 117) u127 127),Z1076,Z1076⟩,Z2177,Z3355,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1391,Z6284,Z1391,Z1391⟩,(R u57 Z2518 57),Z3708⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R Z5401 u90 90),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6700,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u56 Z2827 56),(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z859,(R Z5604 u117 117),Z859,Z859⟩,⟨(R u40 Z1937 40),Z7518,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3116,Z4427⟩,⟨⟨Z1123,Z5886,Z1123,Z1123⟩,Z2242,Z3424,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5218 u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6368,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R (R u114 Z2612 114) u122 122),Z3763⟩,⟨⟨(R u78 Z683 78),(R Z5439 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1749,(R Z6817 u68 68),Z1749,Z1749⟩,(R u56 (R u40 Z2884 40) 56),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z943 u3 3),(R Z5668 u117 117),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7595 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3198 126),(R Z4648 u127 127)⟩,⟨⟨Z1182,(R (R Z5992 u28 28) u68 68),Z1182,Z1182⟩,(R Z2294 u76 76),Z3488,(R (R Z4838 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1276 121),Z6112,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2386 126),Z3572⟩,⟨⟨(R u7 Z342 7),Z5285,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6480,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,Z2686,Z3858⟩,⟨⟨(R u71 Z749 71),(R Z5519 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1835 40),Z7032,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u121 Z2958 121),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z1023,(R Z5734 u117 117),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7739 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3318,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5080 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1370,Z6228,Z1370,Z1370⟩,(R u40 Z2459 40),Z3620⟩,⟨⟨(R u65 Z427 65),(R (R Z5348 u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1649,Z6572,Z1649,Z1649⟩,Z2772,Z3881⟩,⟨⟨(R u1 Z823 1),(R Z5564 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z7413 u28 28),Z1895,Z1895⟩,(R u121 Z3046 121),Z4352⟩,⟨⟨Z1082,Z5821,Z1082,Z1082⟩,(R Z2187 u122 122),Z3373,(R (R (R Z4788 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5126 u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6300,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u121 (R u114 Z2542 114) 121),Z3729⟩,⟨⟨(R u107 Z538 107),(R Z5418 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6793 u68 68),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u56 Z2833 56),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z887 u50 50),(R Z5628 u117 117),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1969,Z7563,Z1969,Z1969⟩,(R Z3120 u122 122),Z4508⟩,⟨⟨Z1127,Z5918,Z1127,Z1127⟩,Z2259,Z3430,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R Z5234 u93 93) u127 127),(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨Z1555,Z6404,Z1555,Z1555⟩,(R u99 Z2642 99),Z3789⟩,⟨⟨(R u78 Z693 78),(R Z5460 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u114 Z1755 114),(R Z6837 u68 68),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R u56 Z2900 56) u64 64),(R Z4139 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5686 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7628,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3203 126),Z4704⟩,⟨⟨Z1193,(R Z6020 u68 68),Z1193,Z1193⟩,Z2310,Z3512,(R (R (R Z4845 u12 12) u76 76) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23679 ok23679)
