import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s35755 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837764098019508268) (lf 7305676356389798494246) (lf 155653)) (node (lf 15503581351) (lf 116560312827956) (lf 15503581351) (lf 15503581351)) (node (lf 14564270217) (lf 1130485978969063432) (lf 14564270217) (lf 14564270217)) (node (lf 131957436235950) (lf 6493929528659879837704) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1400971) (lf 1117002667811340360) (lf 7969876249829001691198) (lf 1400971)) (node (lf 4228243495) (lf 1117018059967332406) (lf 4228243495) (lf 4228243495)) (node (lf 15101173905) (lf 1130500273559961622) (lf 15101173905) (lf 15101173905)) (node (lf 1121531563521802424) (lf 855758702970912776) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403111059) (lf 10469425180) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 8486421118188385828936) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 1103490771363348516) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162411) (lf 999881586956828694) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 109962706092076) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8855464092651374805076) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 134704671424600) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 7010510430214329516058) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204359) (lf 1008905281637974068) (lf 8781559997477323096102) (lf 1204359)) (node (lf 101166882275464) (lf 9150620987438333214772) (lf 101166882275464) (lf 101166882275464)) (node (lf 8043708269824413548682) (lf 1103489669972656136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 765686706262507528) (lf 974931) (lf 974931))) (node (node (lf 6346382602072256233604) (lf 1117015861950873696) (lf 7969885260326791331908) (lf 6346382602072256233604)) (node (lf 62125695672337) (lf 105565599039546) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 137998776467478) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 954848890023739420) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 8855464086054305038408) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1103489671985922086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 7969741119849947774998) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293661) (lf 9150593961442522431532) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 9150621008329054142554) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1103512763341062206) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506533) (lf 999890383049900064) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630814725) (lf 125353386082358) (lf 8191210146121038413866) (lf 4630814725)) (node (lf 837765199679471754) (lf 954868679756480566) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871693) (lf 1130488178260787212) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056403) (lf 6272640657369000624136) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 15436177510) (lf 1071975465952804952) (lf 1433745)) (node (lf 12953460881) (lf 8855473085556978401338) (lf 12953460881) (lf 12953460881)) (node (lf 6376071239) (lf 137999715434528) (lf 6376071239) (lf 6376071239)) (node (lf 3260685) (lf 891789696731185164) (lf 3260685) (lf 3260685))) (node (node (lf 50029725442067) (lf 1116978477548781596) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144299262110) (lf 9150539935839179931724) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708908190) (lf 1103489672254357546) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 891813891356016662) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 918833285130797108) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 134703462809670) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359091) (lf 972881979022753824) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 1080966174479351866) (lf 1071961177267748926) (lf 1122439)) (node (lf 130304007577765) (lf 1008922871206674486) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 1103500665357533196) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7305703361494888349704) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 8264916049926136627228) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 8486511185782886891584) (lf 12550824083) (lf 12550824083)) (node (lf 794713) (lf 138003205521440) (lf 794713) (lf 794713)) (node (lf 3391773) (lf 7305766414088694906892) (lf 3391773) (lf 3391773))) (node (node (lf 8043618172539944263818) (lf 1080958476085542956) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4765294659) (lf 13691076684) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1103490772168654896) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 7453376400973216923670) (lf 3293515) (lf 3293515))) (node (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 136354877866086) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177933) (lf 1130534363252768862) (lf 16175177933) (lf 16175177933)) (node (lf 3391869) (lf 122052770775072) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548871) (lf 1008900883859898412) (lf 909828290939273254) (lf 548871)) (node (lf 11208532105) (lf 119858847760436) (lf 11208532105) (lf 11208532105)) (node (lf 50032947060803) (lf 1103472077786349576) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 7305586267904576503816) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42333143932933) (lf 13690830859) (lf 7969885257028256448574) (lf 42333143932933)) (node (lf 11879702695) (lf 1117019159478976566) (lf 11879702695) (lf 11879702695)) (node (lf 16174882961) (lf 1103486372377247766) (lf 16174882961) (lf 16174882961)) (node (lf 2056379) (lf 7969876220142187741192) (lf 2056379) (lf 2056379))) (node (node (lf 14295474323) (lf 7379562406379015110684) (lf 14295474323) (lf 14295474323)) (node (lf 136902151184565) (lf 8043735289215570313288) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354006204616) (lf 1103500666968145956) (lf 136354006204616) (lf 136354006204616)) (node (lf 3457325) (lf 6493992586751244533782) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 8043735273822407524396) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 8855473099850629562452) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273482279) (lf 134706147819630) (lf 57731273482279) (lf 57731273482279)) (node (lf 3539291) (lf 7305766421785276301338) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 1116991672963498036) (lf 1071947978162110502) (lf 1335435)) (node (lf 58827831894059) (lf 9150666023434607001652) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982089117834) (lf 1103492968507588616) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 882780298318970888) (lf 679987) (lf 679987))) (node (node (lf 7527046286980775231620) (lf 15033524320) (lf 1071964470836527172) (lf 7527046286980775231620)) (node (lf 11216124835161333678096) (lf 8855392020763685584954) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569875) (lf 1130494776270176282) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 1071931485487693832) (lf 3514795) (lf 3514795))) (node (node (lf 10134634630) (lf 8486511165991677591580) (lf 10134634630) (lf 10134634630)) (node (lf 1126002723126591642) (lf 9150620998433449492552) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126020317460381850) (lf 1130514568285077542) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424567) (lf 828755799991205910) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919820304) (lf 9150611975841031946284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853765) (lf 14630600794) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846534) (lf 1130514570298343492) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342697) (lf 855780690384781344) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 131950455947318) (lf 882806693846089776) (lf 13221568645)) (node (lf 24741897609229) (lf 12885426230) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 1130493675819008012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 7453232278088559411208) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 1138794) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 131953878499386) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7986733127) (lf 134701985955872) (lf 7986733127) (lf 7986733127)) (node (lf 3244303) (lf 7969732107153134878732) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 7527082324569524437036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 119860458373196) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 1130514568553513002) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 101165136936982) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 1026919677798301748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 126459138850916) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282160193960349040712) (lf 1103500669518282826) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3539315) (lf 891820483057057824) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1122313) (lf 981890277923356679) (lf 972886383511928902) (lf 1122313)) (node (lf 1062946280693907620) (lf 1117009263874179126) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 1103512759985618956) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 882806691161735176) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 9150359765465805717532) (lf 11879456909) (lf 11879456909)) (node (lf 169332575739954) (lf 1026926275271098432) (lf 169332575739954) (lf 169332575739954)) (node (lf 53332287332425) (lf 16845176864) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 972854492306014220) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 7379535393577343860780) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644392003) (lf 8486484175180238897236) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 1103500667773452336) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 8781541974282720559126) (lf 3490125) (lf 3490125))) (node (node (lf 15369281669) (lf 8855337974269622157364) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 136355548954736) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 5534653800828964536328) (lf 15906480301) (lf 15906480301)) (node (lf 3506557) (lf 7305676355290286866468) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 1116987274648551468) (lf 7453340380972290916390) (lf 548899)) (node (lf 12416589989) (lf 9150593965840568942644) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 1103475376321282056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662138928) (lf 675614717875765256) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81000834017446539126980612) (lf 14228185172) (lf 7969903271426765963326) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1117024657037197366) (lf 12819226795) (lf 12819226795)) (node (lf 1080977173958426768) (lf 1103490770423824406) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16779215084) (lf 7453376393276635529224) (lf 16779215084) (lf 16779215084))) (node (node (lf 14295670941) (lf 8855301932278463594524) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 137999715991588) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244337) (lf 7969732112650693017622) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 9150539918246993887276) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 14227947604) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 1130512370872401982) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 972862188887408666) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 12080734260) (lf 792726999885283370) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 981886979388424246) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 182524098199564) (lf 1103503963624030216) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007267) (lf 1071931485487104008) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 15301927012) (lf 8191327255104513048646) (lf 647185)) (node (lf 16174686383) (lf 981886980462428218) (lf 16174686383) (lf 16174686383)) (node (lf 1531287650886656082) (lf 1130507970409906202) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3211529) (lf 6493929530858903093260) (lf 3211529) (lf 3211529))) (node (node (lf 5972877321) (lf 123155772080156) (lf 5972877321) (lf 5972877321)) (node (lf 96111964126363120197550110) (lf 13422641224) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338127) (lf 137999850209318) (lf 6510338127) (lf 6510338127)) (node (lf 3440955) (lf 8781415873493153955862) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 9150612004428334268512) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 134703328591940) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457387) (lf 104465953177632) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1351813) (lf 442379) (lf 8191246178216592326704) (lf 1351813)) (node (lf 1351104630041640972) (lf 1035937872303685686) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 1103478675124649996) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 8781397851398063046664) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 16643981323) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 112163071557696) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419557378146326) (lf 134702925594656) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3408153) (lf 7305676342096147333132) (lf 3408153) (lf 3408153))) (node (node (lf 120407194837147) (lf 810742498040643628) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926222913568) (lf 1026932872340865100) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556769312) (lf 134701583761450) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211591) (lf 7969849206241004863510) (lf 3211591) (lf 3211591))) (node (node (lf 10773132750418740527108) (lf 1116991671687888948) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035937878814244998) (lf 9150666049822886068324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076801099) (lf 138002266128458) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424633) (lf 972886377069330464) (lf 3424633) (lf 3424633)))) (node (node (node (lf 900799099506311300) (lf 1116998269764829248) (lf 111063023288394) (lf 900799099506311300)) (node (lf 1433647) (lf 14630469686) (lf 1433647) (lf 1433647)) (node (lf 16174932173) (lf 134700240994326) (lf 16174932173) (lf 16174932173)) (node (lf 2039929) (lf 999900281473581064) (lf 2039929) (lf 2039929))) (node (node (lf 1450129) (lf 98966515908636) (lf 1450129) (lf 1450129)) (node (lf 12416622757) (lf 126456722931776) (lf 12416622757) (lf 12416622757)) (node (lf 5973385289) (lf 1130496975964553252) (lf 5973385289) (lf 5973385289)) (node (lf 3178789) (lf 7969687076654419230742) (lf 3178789) (lf 3178789))) (node (node (lf 156132798865420) (lf 8265006130714777223212) (lf 156132798865420) (lf 156132798865420)) (node (lf 14161584323) (lf 119860995244116) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 138000521297968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 8781559988681230073878) (lf 3473749) (lf 3473749))) (node (node (lf 8412526040113556504708) (lf 918833287144243252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 138000118751274) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856929871) (lf 6493884492663606050824) (lf 62129856929871) (lf 62129856929871)) (node (lf 85771235541020) (lf 7969786163542802956324) (lf 85771235541020) (lf 85771235541020))))) (node (node (node (node (lf 1204357) (lf 900818890580885556) (lf 8781505954281794551846) (lf 1204357)) (node (lf 828759099600830600) (lf 8855464075059188760628) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113813212455107) (lf 134702523547656) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175194289) (lf 7305604282303086018568) (lf 16175194289) (lf 16175194289))) (node (node (lf 112711552868493) (lf 14630838362) (lf 8781623061066245931070) (lf 112711552868493)) (node (lf 16040583343) (lf 7527136375461634375738) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1103500666028621846) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 8781541966586139164680) (lf 3227907) (lf 3227907))) (node (node (lf 116560313417874) (lf 900805694495195164) (lf 116560313417874) (lf 116560313417874)) (node (lf 1414164371814629402) (lf 9150593976835685220424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 1103478676869480486) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413))) (node (node (lf 999903581552459926) (lf 9150566939844758159404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853827) (lf 9150593986731289870426) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 1103503967247908926) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 90166933094432) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 116553870131211) (lf 7231979454286396899370) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 1080966172666970166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906480331) (lf 1103512759717183496) (lf 15906480331) (lf 15906480331)) (node (lf 2023651) (lf 7305649318299359805448) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 1117019160485757030) (lf 1071965570348154950) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 123157785346106) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 1130525562596212762) (lf 14564368595) (lf 14564368595)) (node (lf 3326217) (lf 7969669056758351577100) (lf 3326217) (lf 3326217))) (node (node (lf 1261056276323024904) (lf 1035913683316555804) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115691405471) (lf 8043735291414593568844) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195679) (lf 1130500274902138922) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277119) (lf 7969786155846221561878) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 9150666019036560490540) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1117015860944126048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 1130514570432561222) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408241) (lf 122058139484192) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 981886982408585274) (lf 909831590682116158) (lf 73735)) (node (lf 95119232770189) (lf 112157300195382) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 1103490769752735756) (lf 1695947) (lf 1695947)) (node (lf 2007269) (lf 8191120055436793167880) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 7379472334386467536924) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 9150539929242110165056) (lf 12550840499) (lf 12550840499)) (node (lf 8120901717) (lf 138001997414432) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 7969786150348663422988) (lf 3162395) (lf 3162395))) (node (node (lf 120409073901723) (lf 1008900880973873196) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953567408) (lf 9150621000632472748108) (lf 12953567408) (lf 12953567408)) (node (lf 6913040483) (lf 134702523875376) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 7453367393773962166294) (lf 3457353) (lf 3457353))) (node (node (lf 15369281699) (lf 102266661453876) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 1117019159479009382) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 1103512765085892696) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 111057654333472) (lf 3539321) (lf 3539321)))) (node (node (node (lf 352267) (lf 12886007872) (lf 122058139566174) (lf 352267)) (node (lf 7449485359) (lf 1117015860944044086) (lf 7449485359) (lf 7449485359)) (node (lf 15101173961) (lf 1103473178237517846) (lf 15101173961) (lf 15101173961)) (node (lf 1693419988130267224) (lf 7305766411889671651336) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1237139) (lf 981870486713974812) (lf 1237139) (lf 1237139)) (node (lf 30239992635415) (lf 9150666030031676768320) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 138001058660388) (lf 8120901705) (lf 8120901705)) (node (lf 3211559) (lf 101165136347158) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 105564659515436) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219358924836) (lf 134703329247300) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3408215) (lf 999881587628425238) (lf 3408215) (lf 3408215))) (node (node (lf 10847144912193109417990) (lf 8265096207105371308084) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125705) (lf 138003608412254) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503521126143398363182) (lf 5682272789415183171592) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 85771235967004) (lf 7969885242734605287460) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 286725) (lf 981879282806915079) (lf 8781415882289246978086) (lf 286725)) (node (lf 1035923583015338118) (lf 8265123228703135580212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 1130488177992351752) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080995317645164718) (lf 828744803935240200) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1663115) (lf 13422878792) (lf 8191237178713918963774) (lf 1663115)) (node (lf 7449468967) (lf 15301640246) (lf 7449468967) (lf 7449468967)) (node (lf 16174915729) (lf 101165137043478) (lf 16174915729) (lf 16174915729)) (node (lf 1121531563521802424) (lf 8781505937789120135176) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 7379535384781250838556) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 918844282260521032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 1130512369127571492) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195179) (lf 82470351667222) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 918828889097732140) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715075) (lf 9150611997831264501844) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074083391570215076) (lf 138003608961118) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440987) (lf 828755800259641370) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 1008905281906409524) (lf 972868785957175334) (lf 1335431)) (node (lf 101166882259080) (lf 126455917625396) (lf 101166882259080) (lf 101166882259080)) (node (lf 927853687049044106) (lf 1130511267736879112) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 792708304429383688) (lf 974899) (lf 974899))) (node (node (lf 7526974222789667537028) (lf 15033171975) (lf 891820485338775620) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 109963645616186) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 1130534358420930582) (lf 14295916739) (lf 14295916739)) (node (lf 3416479) (lf 972852293282758664) (lf 3416479) (lf 3416479))) (node (node (lf 450583) (lf 116558702215196) (lf 450583) (lf 450583)) (node (lf 1126004372998078634) (lf 9150611991234194735176) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021967331868874) (lf 1130511269750145062) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522869) (lf 8191102048734865047574) (lf 3522869) (lf 3522869))) (node (node (lf 4362346513) (lf 123156845821996) (lf 4362346513) (lf 4362346513)) (node (lf 117111747322053) (lf 126458467762266) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 1130534361105285182) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 91266444738592) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 126452897726518) (lf 855777394668585002) (lf 9463472261)) (node (lf 1417261) (lf 1008911876090232886) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 76973665943564) (lf 15906480325) (lf 15906480325)) (node (lf 2056371) (lf 828753600028393480) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 136348502524010) (lf 1071978764487688286) (lf 1695889)) (node (lf 16174817457) (lf 126456320278586) (lf 16174817457) (lf 16174817457)) (node (lf 6376071191) (lf 134701314785312) (lf 6376071191) (lf 6376071191)) (node (lf 3293453) (lf 972854491231813644) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 10469851164) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 116561923440716) (lf 105565935485086) (lf 105565935485086)) (node (lf 123160269275294) (lf 1130511270018580522) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473729) (lf 909828289865531414) (lf 3473729) (lf 3473729))) (node (node (lf 15235080355) (lf 954862082686631988) (lf 15235080355) (lf 15235080355)) (node (lf 4899528771) (lf 1035953265735155812) (lf 4899528771) (lf 4899528771)) (node (lf 62129454227529) (lf 138001997692998) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391859) (lf 999903577189629984) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 1116994971498381370) (lf 891820490707484740) (lf 1237127)) (node (lf 130304007577741) (lf 1026937269984591926) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1130525561656688652) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 7453277314084833198088) (lf 991351) (lf 991351))) (node (node (lf 3288473609) (lf 8412490002516081475612) (lf 3288473609) (lf 3288473609)) (node (lf 837768498751226002) (lf 8855446067257749012544) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8120901705) (lf 134705073340448) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 7969849200743446724620) (lf 3440925) (lf 3440925))) (node (node (lf 8043618171440365453450) (lf 1116987273641377836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033730115) (lf 9150666036628746534988) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1130512369932877872) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 7969885235038023893014) (lf 3342667) (lf 3342667))) (node (node (lf 15369347237) (lf 8043681235024925491252) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 1117024657037197418) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177901) (lf 130849736343656) (lf 16175177901) (lf 16175177901)) (node (lf 3416479) (lf 130849266532384) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 1035922481624170540) (lf 972878685722574886) (lf 286731)) (node (lf 12416589991) (lf 8412724202890844700724) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 1130493675550572552) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 7453160220494521352200) (lf 1974385) (lf 1974385))) (node (node (lf 42334217805837) (lf 981901273039798283) (lf 8191246185913173721150) (lf 42334217805837)) (node (lf 12819243183) (lf 15435874358) (lf 12819243183) (lf 12819243183)) (node (lf 16175079569) (lf 1130507970141470742) (lf 16175079569) (lf 16175079569)) (node (lf 3113076) (lf 8191237149027105013768) (lf 3113076) (lf 3113076))) (node (node (lf 14295670931) (lf 8043645193033766928412) (lf 14295670931) (lf 14295670931)) (node (lf 16711622837) (lf 8265096218100487585864) (lf 16711622837) (lf 16711622837)) (node (lf 136354476007624) (lf 1103503965503078436) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522861) (lf 7231862349700968775702) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 8265096202707324796972) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 9150621005030519259220) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 138004682702958) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 8191210137324945391642) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 12080021511) (lf 7010555475006696325162) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 131953475846196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 891787497707929608) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 139275) (lf 1035953267681312868) (lf 7969903275824812474438) (lf 139275)) (node (lf 11216124835161333661712) (lf 9150539925943575281722) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 981901281160872082) (lf 1130496975293464602) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3547567) (lf 675616912067182604) (lf 3547567) (lf 3547567))) (node (node (lf 10604437638) (lf 1008892085552283676) (lf 10604437638) (lf 10604437638)) (node (lf 9224227823600260169882) (lf 126457259802696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1103500667102363686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522871) (lf 7305676347593705472022) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 131956025983066) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 1103500669115629636) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359083) (lf 882802288551657504) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1155205) (lf 136348502523958) (lf 891813893100847152) (lf 1155205)) (node (lf 26941055082509) (lf 954873077803057206) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1130494775330652172) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 7969741112153366380552) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 1117024658043895920) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 6375923735) (lf 138000520839200) (lf 6375923735) (lf 6375923735)) (node (lf 3260687) (lf 738667311682322444) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 7822230229749414133804) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187619047604256) (lf 1008918473831350348) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556818520) (lf 1103500667370799146) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359043) (lf 1071957876451164182) (lf 3359043) (lf 3359043))) (node (node (lf 1351717) (lf 1035926877187260468) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1080989262411546724) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757368004680) (lf 1130522267282505802) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3252619) (lf 999906875724562464) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 1035933476740448320) (lf 108864000032838) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 14227767350) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 1130534357749841932) (lf 16040845519) (lf 16040845519)) (node (lf 974903) (lf 891813890416492552) (lf 974903) (lf 974903))) (node (node (lf 1187981) (lf 8264952078723155656732) (lf 1187981) (lf 1187981)) (node (lf 169332575739940) (lf 9150611986836148224064) (lf 169332575739940) (lf 169332575739940)) (node (lf 66526963769429) (lf 138004682096672) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 1071933684510949388) (lf 3211553) (lf 3211553))) (node (node (lf 156132798865434) (lf 8043618180232095678508) (lf 156132798865434) (lf 156132798865434)) (node (lf 97322144410151951708749891) (lf 981901274113589332) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1035953273856082082) (lf 1103503966308384816) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375445) (lf 7969903249436533407766) (lf 3375445) (lf 3375445))) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 137998105485324) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994217999302828) (lf 630578716770140168) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3539325) (lf 7969759141945038684196) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 7969849215037097885734) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 123157382692916) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 1130496974085505032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713584) (lf 8781325793804024987656) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 81000834017453136398098442) (lf 14228217940) (lf 909831585313407038) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 16107044918) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069697327248) (lf 1130512368188047382) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075))) (node (node (lf 14295670917) (lf 9150449837458353291292) (lf 14295670917) (lf 14295670917)) (node (lf 34638576115739) (lf 8265123239698251857992) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 1103512761596231716) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260721) (lf 8191093041535610290198) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 116559775957036) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 9150666041026793046100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808365607) (lf 1130514569895690302) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440993) (lf 792723697592205344) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 105557411676171) (lf 891813892698193962) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 1008908577555300406) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495237412451287052) (lf 1130525561388253192) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 6272631650169745866760) (lf 2007251) (lf 2007251))) (node (node (lf 647175) (lf 15301640203) (lf 972886378143219782) (lf 647175)) (node (lf 132504104607919) (lf 119859250413626) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287650685304900) (lf 1130511268944838682) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227913) (lf 828744804203675660) (lf 3227913) (lf 3227913))) (node (node (lf 5972959241) (lf 1026906484061798428) (lf 5972959241) (lf 5972959241)) (node (lf 11732417495893935505438) (lf 9150666034429723279432) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510338079) (lf 1103512761730449446) (lf 6510338079) (lf 6510338079)) (node (lf 3522875) (lf 7231916392896497319958) (lf 3522875) (lf 3522875))) (node (node (lf 3422871587) (lf 1080958476085968940) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 125359358771296) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 138001863475268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 107764488110112) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 1138742) (lf 972874283515314224) (lf 1613957)) (node (lf 97318390292645) (lf 109958276907062) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1130500272888872972) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 6494019600652427411464) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 16644137080) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 8043735284817523802176) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 138001460477984) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 7969759128750899150860) (lf 3424537) (lf 3424537))) (node (node (lf 102814874558611) (lf 9150395803058917769260) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 9150611993433217990732) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321433) (lf 138000118644778) (lf 15101321433) (lf 15101321433)) (node (lf 3227975) (lf 8191210135125922136086) (lf 3227975) (lf 3227975))) (node (node (lf 10773348923200854310916) (lf 12080037940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177416278150) (lf 131956697071716) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076801067) (lf 1130534361910591562) (lf 61030076801067) (lf 61030076801067)) (node (lf 3449251) (lf 999907975236206624) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 1116998268757737483) (lf 999917876880851032) (lf 1138699)) (node (lf 3288719403) (lf 1035951066443415606) (lf 3288719403) (lf 3288719403)) (node (lf 15101190345) (lf 137998775877654) (lf 15101190345) (lf 15101190345)) (node (lf 13872496543863466164312) (lf 101164197412872) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 837755296490635292) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 1080969471202246720) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901717) (lf 1103478676735262756) (lf 8120901717) (lf 8120901717)) (node (lf 3195173) (lf 8191048005539336503318) (lf 3195173) (lf 3195173))) (node (node (lf 10537361549) (lf 8486367059599694495788) (lf 10537361549) (lf 10537361549)) (node (lf 15235326147) (lf 8412724220483030745172) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219359170628) (lf 1103512762401538096) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3490133) (lf 8191327228716233981974) (lf 3490133) (lf 3490133))) (node (node (lf 1368103) (lf 9150503893848021368884) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 138000521404464) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929839) (lf 7305541231908302716936) (lf 62129856929839) (lf 62129856929839)) (node (lf 900805696441352220) (lf 792723701350400036) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1335429) (lf 954862086109429812) (lf 7453376409769309945894) (lf 1335429)) (node (lf 101166882275492) (lf 9150611980239078457396) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410416455883) (lf 138001058430984) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177905) (lf 7969687068957837836296) (lf 16175177905) (lf 16175177905))) (node (node (lf 112710479093893) (lf 14630469643) (lf 999903577860980798) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 8043645209526441345082) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 696403) (lf 1130522263792844822) (lf 696403) (lf 696403)) (node (lf 3252619) (lf 7969903241739952013320) (lf 3252619) (lf 3252619))) (node (node (lf 116560313335940) (lf 918820093004709916) (lf 116560313335940) (lf 116560313335940)) (node (lf 1414162721943142426) (lf 123158724870216) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1130500274633703462) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391797) (lf 7010510428015306260502) (lf 3391797) (lf 3391797))) (node (node (lf 2214846493) (lf 119858310889516) (lf 2214846493) (lf 2214846493)) (node (lf 125907571876035) (lf 123159932829786) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 1130525565012131902) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 1071946878649925664) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 119855827861558) (lf 7305766430581369323562) (lf 4630585349)) (node (lf 783720904639398026) (lf 1116994970222805046) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980237) (lf 1130534357481406472) (lf 13758980237) (lf 13758980237)) (node (lf 2023635) (lf 7969732104954111623176) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 1117019160754192486) (lf 972888577166475338) (lf 1187979)) (node (lf 106114751766673) (lf 9150611983537613340730) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 134700510019610) (lf 14295916741) (lf 14295916741)) (node (lf 3178765) (lf 8191029985643268849676) (lf 3178765) (lf 3178765))) (node (node (lf 153937533730824) (lf 8855473069064303984668) (lf 153937533730824) (lf 153937533730824)) (node (lf 864796144299262110) (lf 8265096220299510841420) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123160269373646) (lf 138001058709546) (lf 123160269373646) (lf 123160269373646)) (node (lf 3350935) (lf 8191147084731138834454) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 131952938975276) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 15033253984) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 1103500669249847366) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441009) (lf 12348882976) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 981886979388424203) (lf 972881985465417790) (lf 188423)) (node (lf 130303739125925) (lf 1117004865827602486) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695943) (lf 1130512367516958732) (lf 1695943) (lf 1695943)) (node (lf 2007253) (lf 8781415865796572561416) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 7527046286976412385308) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 116561118134336) (lf 12148170915) (lf 12148170915)) (node (lf 729173) (lf 134703730999328) (lf 729173) (lf 729173)) (node (lf 3195163) (lf 792710507210866700) (lf 3195163) (lf 3195163))) (node (node (lf 120409073868947) (lf 1026915279751790636) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115624272048) (lf 126457528238156) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181475939) (lf 138001058758704) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 8191237156723686408214) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565667) (lf 7379562419573154644020) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 15435907174) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545429098538) (lf 1130534362850115672) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 999917870841004064) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 12885426187) (lf 1071978769453793374) (lf 614411)) (node (lf 3154468903) (lf 15033172022) (lf 3154468903) (lf 3154468903)) (node (lf 16174915785) (lf 1130494776001740822) (lf 16174915785) (lf 16174915785)) (node (lf 136905775325369) (lf 7453340364479616499720) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269907) (lf 1026906483658768412) (lf 1269907) (lf 1269907)) (node (lf 34638307581975) (lf 131954281152576) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 1103486373316771876) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227943) (lf 855766396733489174) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 7822320301741961707564) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 123159530176596) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 134703463465030) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 8781650060673777647638) (lf 3424599) (lf 3424599))) (node (node (lf 88859811120685952352403462) (lf 8412670159695316156468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 1103458883646619656) (lf 14564270277) (lf 14564270277)) (node (lf 132507192058063) (lf 6051207670890045292552) (lf 132507192058063) (lf 132507192058063)) (node (lf 1116978478555529244) (lf 972867686445547556) (lf 1116978478555529244) (lf 1116978478555529244)))))) (node (node (node (node (node (lf 548869) (lf 981879286095626284) (lf 855785095410728998) (lf 548869)) (node (lf 11879637157) (lf 981883681927544884) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 134699301470216) (lf 1663051) (lf 1663051)) (node (lf 131957436039342) (lf 7010438362724686807048) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1155085) (lf 112157300195339) (lf 882809987549134910) (lf 1155085)) (node (lf 7449600047) (lf 126450951569462) (lf 7449600047) (lf 7449600047)) (node (lf 16175079625) (lf 134702523662358) (lf 16175079625) (lf 16175079625)) (node (lf 136905573990584) (lf 7305793433487435923464) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14161240211) (lf 8043618171436002656284) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 9150503904843137646664) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123159866671304) (lf 1103492970386636836) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244331) (lf 1071939182068498454) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 9150503889449974857772) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 125358553464916) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820014244) (lf 16443179112) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473755) (lf 7231916395095520575514) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 1116991672695062580) (lf 999890383721447462) (lf 1597575)) (node (lf 1400875) (lf 1116991671688314932) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 1103490769484300296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811091) (lf 101164196823048) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 15033491552) (lf 972885278631592004) (lf 7527046280383705464964)) (node (lf 11216124826914795126800) (lf 918836585679126586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 137999044313114) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 8781623031379431981064) (lf 3449251) (lf 3449251))) (node (node (lf 86871553228934) (lf 119857237147676) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998078618) (lf 125357748158536) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126021967331868826) (lf 1103490771497566246) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3359031) (lf 747680008495218710) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 8486529189186280128556) (lf 6509830161) (lf 6509830161)) (node (lf 125907840344261) (lf 1080983764853407834) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 1103490773510832196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3228009) (lf 855777391849848864) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122437) (lf 126453166161974) (lf 8781505956480817807402) (lf 1122437)) (node (lf 26941055131685) (lf 1026926274868150326) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931085) (lf 137998104789004) (lf 13758931085) (lf 13758931085)) (node (lf 1859795) (lf 7231871349203642138632) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 136348770959466) (lf 1302667) (lf 1302667)) (node (lf 16174686353) (lf 12483117114) (lf 16174686353) (lf 16174686353)) (node (lf 5973270551) (lf 137999849668640) (lf 5973270551) (lf 5973270551)) (node (lf 3162383) (lf 999876089398689804) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 9150666010240467468316) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844126878) (lf 981896876067078220) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610177917086) (lf 1103490771766001706) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506497) (lf 972878684648833046) (lf 3506497) (lf 3506497))) (node (node (lf 12013887651) (lf 981883680853508148) (lf 12013887651) (lf 12013887651)) (node (lf 6912811079) (lf 8855473108646722584676) (lf 6912811079) (lf 6912811079)) (node (lf 66527500738633) (lf 1103512763877933126) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424627) (lf 104460584468512) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 12483354682) (lf 999906881764573252) (lf 1368199)) (node (lf 130303739076749) (lf 116555346772022) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 134699570495500) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7969786148149640167432) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 774704904928591900) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 9150593972437638709312) (lf 1482805) (lf 1482805)) (node (lf 729161) (lf 138003608223776) (lf 729161) (lf 729161)) (node (lf 3490077) (lf 8191210129628363997196) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539877081226) (lf 11543167020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 136353133035596) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1103492971191943216) (lf 15369789603) (lf 15369789603)) (node (lf 3440973) (lf 8191246163922941165590) (lf 3440973) (lf 3440973))) (node (node (lf 12148056197) (lf 8265042163909842763828) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745221) (lf 16107044970) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676941) (lf 134706147213416) (lf 15906676941) (lf 15906676941)) (node (lf 3441021) (lf 7010510435711887654948) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 94565113888779) (lf 1071957877524906022) (lf 286739)) (node (lf 11879637129) (lf 8486511179185817124916) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 1103473177297993736) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913457) (lf 7969669054559328321544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 80999653353768227677749252) (lf 1008922873824018516) (lf 891817186803892286) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 136347495776310) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069697327304) (lf 1103489670912180246) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 2056429) (lf 882780300735184904) (lf 2056429) (lf 2056429))) (node (node (lf 12147990661) (lf 8412580074508629049372) (lf 12147990661) (lf 12147990661)) (node (lf 16711688377) (lf 954873079279550536) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454554312) (lf 1130525563267301412) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178801) (lf 7305649325995941199894) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 8412670155297269645356) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 126458065109076) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 1130511271360757822) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 7969885237237047148570) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 12080701492) (lf 7305703380186586021930) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 136351522422836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1103500665089097736) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 972852292208558088) (lf 2023669) (lf 2023669))) (node (node (lf 139271) (lf 1117018060974129252) (lf 909835983359918150) (lf 139271)) (node (lf 11879702701) (lf 116560715481146) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1130500273828397082) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 6051207673089068548108) (lf 3383707) (lf 3383707))) (node (node (lf 2214780937) (lf 8855446047466539712540) (lf 2214780937) (lf 2214780937)) (node (lf 1564735) (lf 1080973869248757832) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1130525563401519142) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 7453250300183650320406) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 8855473077860397006892) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 136354072559706) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 1103503967650562116) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391851) (lf 972874282441244704) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074117765) (lf 136348770959414) (lf 972878686393663536) (lf 11074117765)) (node (lf 1351106279510458404) (lf 981894675969933366) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 1103475376589717516) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 8191102041038283653128) (lf 2007157) (lf 2007157))) (node (node (lf 1433735) (lf 16107233392) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 109964048269376) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315781190) (lf 16443179040) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3293455) (lf 7010510422517748121612) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 8043591158634331406380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 123158993305676) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315872) (lf 1130522265135022122) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195205) (lf 7305766419586253045782) (lf 3195205) (lf 3195205))) (node (node (lf 55528894341157) (lf 98963160481844) (lf 55528894341157) (lf 55528894341157)) (node (lf 927851487757353094) (lf 1117018059967381604) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13282196226605860044872) (lf 1130525565817438282) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375481) (lf 107759119400992) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490004101) (lf 105560230330375) (lf 1071965575314260038) (lf 13490004101)) (node (lf 1062944631225090188) (lf 1035947767908483126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893214409) (lf 1103466581167652886) (lf 13893214409) (lf 13893214409)) (node (lf 16712130791) (lf 909828288926007304) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 810733701947621404) (lf 11879456905) (lf 11879456905)) (node (lf 12416622771) (lf 125357211287616) (lf 12416622771) (lf 12416622771)) (node (lf 6510288981) (lf 1130494776941264932) (lf 6510288981) (lf 6510288981)) (node (lf 3277089) (lf 828747003898052630) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635340) (lf 9150422824656682041388) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 8855419056655101018196) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1130525564072607792) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 8191264178321450680342) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565637) (lf 7822338320538517733428) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123534404) (lf 137999045009434) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 765702103586127908) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 11543085063) (lf 8191210143922015158310) (lf 1106053)) (node (lf 12416491657) (lf 8486529193584326639668) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385855918090) (lf 1103478674856214536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723664432) (lf 828747002958528520) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 95118293082253) (lf 119856096428122) (lf 8191327250706466537534) (lf 95118293082253)) (node (lf 12819226791) (lf 16643981366) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069697294480) (lf 1103492969447112726) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3195139) (lf 8191246156226359771144) (lf 3195139) (lf 3195139))) (node (node (lf 98966516678788) (lf 105563585773596) (lf 98966516678788) (lf 98966516678788)) (node (lf 34638576050203) (lf 8855419050058031251528) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130534359360454692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 738672809240461334) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 8265123224305089069100) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 131955623329876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 56631493189671) (lf 1103500668712976446) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490145) (lf 101166075904032) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 109960223064118) (lf 972878685991010346) (lf 1089541)) (node (lf 102815948431523) (lf 1035930175722176566) (lf 102815948431523) (lf 102815948431523)) (node (lf 182524098150412) (lf 134699302060040) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007219) (lf 6493992579054663139336) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 126453166194790) (lf 999907975907491910) (lf 385055)) (node (lf 12953460909) (lf 8412724206189379584058) (lf 12953460909) (lf 12953460909)) (node (lf 1531287650886656068) (lf 1130512368456482842) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 3260681) (lf 7305586270103599759372) (lf 3260681) (lf 3260681))) (node (node (lf 153937533730838) (lf 9150611967044938924060) (lf 153937533730838) (lf 153937533730838)) (node (lf 11732412989545260630046) (lf 131954818023496) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 1130534359494672422) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211583) (lf 7305703369191469744150) (lf 3211583) (lf 3211583))) (node (node (lf 6644097059) (lf 1116987273641803820) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167502018) (lf 126458870415456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243941) (lf 1103512763743715396) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309935) (lf 108863999754272) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 864793387331960839) (lf 1071953475720249392) (lf 13221798021)) (node (lf 97318390292621) (lf 13422362678) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1130507969470382092) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 7305676339897124077576) (lf 958517) (lf 958517))) (node (node (lf 1695919) (lf 6641602571436743295004) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 8412670166292385923136) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 138001863180320) (lf 6510288981) (lf 6510288981)) (node (lf 3490073) (lf 765688909446594572) (lf 3490073) (lf 3490073))) (node (node (lf 120407060603027) (lf 98967589650476) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 125358016593996) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101313240) (lf 1103512761998884906) (lf 15101313240) (lf 15101313240)) (node (lf 3293511) (lf 855766399552307222) (lf 3293511) (lf 3293511))) (node (node (lf 11611185315) (lf 8412553066105004310580) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 136354743648356) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 1103503968992739416) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 108858631045152) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 1116998270033264704) (lf 118759604682840) (lf 106507)) (node (lf 3288719399) (lf 123152416636982) (lf 3288719399) (lf 3288719399)) (node (lf 16174932169) (lf 1103472078725873686) (lf 16174932169) (lf 16174932169)) (node (lf 1693419988264583272) (lf 1071957875511640072) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 864776894657511452) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 1116998268758081600) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 1130500274499485732) (lf 6510288969) (lf 6510288969)) (node (lf 3227941) (lf 738672804677025814) (lf 3227941) (lf 3227941))) (node (node (lf 10537353356) (lf 864785693569187884) (lf 10537353356) (lf 10537353356)) (node (lf 13624729795) (lf 8486511196778003169364) (lf 13624729795) (lf 13624729795)) (node (lf 13134604255219359170596) (lf 1130534360165761072) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3539285) (lf 972859989864153110) (lf 3539285) (lf 3539285))) (node (node (lf 10846928735012479320070) (lf 112162266251316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564270279) (lf 138001460928574) (lf 14564270279) (lf 14564270279)) (node (lf 61030076833871) (lf 7969624018563054534664) (lf 61030076833871) (lf 61030076833871)) (node (lf 954848888546885643) (lf 972878685588357156) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 1597573) (lf 954862082686615563) (lf 8191246172719034187814) (lf 1597573)) (node (lf 96768164659336) (lf 125356405981236) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410282221763) (lf 1103486371437723656) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124990128) (lf 8191047997842755108872) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112711552835717) (lf 14630871130) (lf 8781650082664010203198) (lf 112711552835717)) (node (lf 1450033) (lf 8486367067296275890234) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1130525562327777302) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 8191264170624869285896) (lf 3285391) (lf 3285391))) (node (node (lf 954862087519223940) (lf 112160655638556) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 105015911276715) (lf 8486529204579442917448) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 138001058676774) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565))) (node (node (lf 4362346525) (lf 8486511174787770613804) (lf 4362346525) (lf 4362346525)) (node (lf 117111747289283) (lf 125358956118106) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 138001460822078) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 101166210138144) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 119852807667723) (lf 7453340383171314171946) (lf 2483134469)) (node (lf 837765199746654346) (lf 12482723894) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871749) (lf 1103464381473275916) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 8191093033839028895752) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 15436144742) (lf 1071967769371410506) (lf 1187975)) (node (lf 132504104607917) (lf 125356808634426) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368581) (lf 137999044902938) (lf 14564368581) (lf 14564368581)) (node (lf 3195149) (lf 8781325796003048243212) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 105565935583406) (lf 8486457149184428113996) (lf 105565935583406) (lf 105565935583406)) (node (lf 1008928926708908190) (lf 855777395541000234) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375425) (lf 855785094336987158) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 136350985551916) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 9150666047623862812768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243913) (lf 1130522267014070342) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457393) (lf 130854232637472) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 981886982677020730) (lf 999903583229689918) (lf 319495)) (node (lf 130303739125901) (lf 13690830902) (lf 130303739125901) (lf 130303739125901)) (node (lf 1827023) (lf 1103492968776024076) (lf 1827023) (lf 1827023)) (node (lf 2007221) (lf 828759097586614280) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 7822194192156302082076) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 119859653066816) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 138002265882656) (lf 6510288969) (lf 6510288969)) (node (lf 3277083) (lf 891813890684928012) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 1035922479140749356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953518256) (lf 1080976068272013388) (lf 12953518256) (lf 12953518256)) (node (lf 6778806339) (lf 1130507971886301232) (lf 6778806339) (lf 6778806339)) (node (lf 3244363) (lf 882787997316579350) (lf 3244363) (lf 3244363))) (node (node (lf 125906229436579) (lf 8486367063997741006900) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 9150666050922397696102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 134705073422430) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3219847) (lf 118754235842592) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155211) (lf 12886040640) (lf 130854232637544) (lf 1155211)) (node (lf 4228243499) (lf 1035953265466703926) (lf 4228243499) (lf 4228243499)) (node (lf 13758963857) (lf 1130496975025029142) (lf 13758963857) (lf 13758963857)) (node (lf 136905708437720) (lf 7969849198544423469064) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1466515) (lf 1035913683047727132) (lf 1466515) (lf 1466515)) (node (lf 65425170161703) (lf 136352327729216) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930389) (lf 1130507971080994852) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 891795194289324054) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 8265042159511796252716) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8486529211176512684116) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 138001998348358) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490135) (lf 1071939182069088278) (lf 3490135) (lf 3490135))) (node (node (lf 11745419427) (lf 954862084163272756) (lf 11745419427) (lf 11745419427)) (node (lf 13490495625) (lf 1130480481410842632) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 6124994647185017716744) (lf 132507192058031) (lf 132507192058031)) (node (lf 1116978477548142603) (lf 1071946878650482724) (lf 1116978477548142603) (lf 1116978477548142603)))))) (node (node (node (node (node (lf 286727) (lf 1008900883591462956) (lf 891813892429758502) (lf 286727)) (node (lf 12416508069) (lf 9150566944242804670516) (lf 12416508069) (lf 12416508069)) (node (lf 50033081294923) (lf 137997836353544) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080995317645164718) (lf 7231799291609604079624) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 24740957921293) (lf 1117004866834595916) (lf 7453376422963449479230) (lf 24740957921293)) (node (lf 11879702699) (lf 1080990361923141686) (lf 11879702699) (lf 11879702699)) (node (lf 15101141137) (lf 138001058545686) (lf 15101141137) (lf 15101141137)) (node (lf 2056411) (lf 7453367386077380771848) (lf 2056411) (lf 2056411))) (node (node (lf 12147990675) (lf 102265050841116) (lf 12147990675) (lf 12147990675)) (node (lf 12953526453) (lf 112163608428616) (lf 12953526453) (lf 12953526453)) (node (lf 136354476007636) (lf 1130514568150859812) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309867) (lf 6272631657866327261206) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 112161729380396) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 1035944469642133588) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 16845832296) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 792718203792261146) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 1116991671687872523) (lf 8781650069469870669862) (lf 1204363)) (node (lf 58827831877675) (lf 12080463924) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 1130512367248523272) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 855758700152094728) (lf 811059) (lf 811059))) (node (node (lf 7527046286980976582794) (lf 15033171979) (lf 999906876395864132) (lf 7527046286980976582794)) (node (lf 91882494649641645491191824) (lf 8412670162993851039802) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569923) (lf 1130493676758532122) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 999873891047030792) (lf 3482023) (lf 3482023))) (node (node (lf 86871553228934) (lf 8412724189696705167388) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998013082) (lf 8855473093253559795784) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126021967331803290) (lf 1130512369261789222) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408183) (lf 6494019608349008805910) (lf 3408183) (lf 3408183))) (node (node (lf 6510092321) (lf 1026915280154820652) (lf 6510092321) (lf 6510092321)) (node (lf 125908377215173) (lf 1117012562409242714) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 1130512371275055172) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309929) (lf 1071950177184858144) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 9329000502) (lf 8781541985277836836906) (lf 11074084997)) (node (lf 26941055131661) (lf 1080969471201902646) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480269) (lf 1103472078054785036) (lf 15906480269) (lf 15906480269)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1106026) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 9150666026733141884986) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376022087) (lf 138000118136864) (lf 6376022087) (lf 6376022087)) (node (lf 3211535) (lf 7305649320498383061004) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 136349911810076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 9150566957436944203852) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1130512369530224682) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 999900282413105174) (lf 3522881) (lf 3522881))) (node (node (lf 15235113123) (lf 1008905279020384308) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 1130534361642156102) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506547) (lf 1071961172301299744) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1630343) (lf 12483387450) (lf 1071964475802632260) (lf 1630343)) (node (lf 792728653582860428) (lf 1080980466318344246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 137998105378828) (lf 14966972615) (lf 14966972615)) (node (lf 974951) (lf 855785093397463048) (lf 974951) (lf 974951))) (node (node (lf 9731940489) (lf 8855211860285916020764) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 123158187999296) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 991321) (lf 16442523680) (lf 991321) (lf 991321)) (node (lf 3522845) (lf 7969885229540465754124) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 7084387488397454164012) (lf 1286173) (lf 1286173)) (node (lf 5570650179) (lf 8265123246295321624660) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 1130514568956166192) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 891795196571336726) (lf 3457357) (lf 3457357))) (node (node (lf 15369412773) (lf 900818888634728500) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 16643981418) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 138004682096744) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 7010528450110397169700) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 94567328989228) (lf 7305766428382346068006) (lf 548883)) (node (lf 12416508041) (lf 1008905279691817012) (lf 12416508041) (lf 12416508041)) (node (lf 58829979607107) (lf 1130494775062216712) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317723713640) (lf 8191029983444245594120) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 81000833945388945089052676) (lf 1117009264881107028) (lf 8781541996272953114686) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 868406) (lf 11745452199) (lf 11745452199)) (node (lf 1008919579920498832) (lf 1130511268676403222) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007277) (lf 8781532959386884407304) (lf 2007277) (lf 2007277))) (node (node (lf 14295474309) (lf 8486367050803601473564) (lf 14295474309) (lf 14295474309)) (node (lf 136352328261812) (lf 9150539933640156676168) (lf 136352328261812) (lf 136352328261812)) (node (lf 1794139) (lf 134701181108260) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 7453223278585886048278) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 954857686116761644) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 1117009263874359380) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427989127207) (lf 1103490773108179006) (lf 65427989127207) (lf 65427989127207)) (node (lf 3375457) (lf 891797395594592282) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 12080021515) (lf 7969786166841337839658) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 864793387331960886) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 182524098199620) (lf 1130522262853320712) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056437) (lf 74773770272776) (lf 2056437) (lf 2056437))) (node (node (lf 385041) (lf 1117018061242564708) (lf 8781560015069509140550) (lf 385041)) (node (lf 12953460911) (lf 8412697184591615311930) (lf 12953460911) (lf 12953460911)) (node (lf 12544308436063486623812) (lf 138001058578458) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178761) (lf 6272568601973985820684) (lf 3178761) (lf 3178761))) (node (node (lf 5972959255) (lf 9150593952646429409308) (lf 5972959255) (lf 5972959255)) (node (lf 35738356244535) (lf 1117002666804592712) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338139) (lf 134701315325990) (lf 6510338139) (lf 6510338139)) (node (lf 3391803) (lf 7969759134248457289750) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 9150620983040286703660) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1026943867457142880) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 1130525565414785092) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3441003) (lf 96764002959392) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221601413) (lf 1105974) (lf 7969849220534656024624) (lf 13221601413)) (node (lf 1351106279510458380) (lf 1026930672914726966) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 1130496974353940492) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 747672311913824264) (lf 991349) (lf 991349))) (node (node (lf 1695879) (lf 16644104312) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 9150503900445091135552) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856315781142) (lf 16845832224) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3326223) (lf 7010528436916257636364) (lf 3326223) (lf 3326223))) (node (node (lf 102815008792731) (lf 8412526040109193527340) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028256) (lf 8486529206778466173004) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818464) (lf 1130525563669954602) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162439) (lf 7453340372176197894166) (lf 3162439) (lf 3162439))) (node (node (lf 55528357404677) (lf 1080962874132054068) (lf 55528357404677) (lf 55528357404677)) (node (lf 8486430125394151096454) (lf 15301689444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860028488) (lf 134703731245130) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408249) (lf 1071964470836232224) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490069641) (lf 1080969471201902599) (lf 972888582535184458) (lf 13490069641)) (node (lf 1062946280693858444) (lf 1117012562409111606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101190349) (lf 1130488178931875862) (lf 15101190349) (lf 15101190349)) (node (lf 16645021926) (lf 972878683709308936) (lf 16645021926) (lf 16645021926))) (node (node (lf 1187977) (lf 9150395794262824747036) (lf 1187977) (lf 1187977)) (node (lf 12148170917) (lf 1035933474525855808) (lf 12148170917) (lf 12148170917)) (node (lf 66526426865737) (lf 1103475378200330276) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293473) (lf 7010456384819777716246) (lf 3293473) (lf 3293473))) (node (node (lf 156132597514252) (lf 102266124582956) (lf 156132597514252) (lf 156132597514252)) (node (lf 13624713411) (lf 9150566961834990714964) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264549) (lf 134701986414640) (lf 57731139264549) (lf 57731139264549)) (node (lf 3424597) (lf 909809595080851478) (lf 3424597) (lf 3424597))) (node (node (lf 125906229436549) (lf 8412634130898297126964) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 137999850315814) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929895) (lf 6272523563778688778248) (lf 62129856929895) (lf 62129856929895)) (node (lf 85770967105564) (lf 7305703376888051138596) (lf 85770967105564) (lf 85770967105564))))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 855775195645329446) (lf 1138821)) (node (lf 12416589961) (lf 1026919678201331764) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 1130500272620437512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 7231817306008113594376) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479126669) (lf 1117012563684425818) (lf 972881980096708670) (lf 112710479126669)) (node (lf 16040452263) (lf 7379562422871689527354) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069563076752) (lf 1130514567211335702) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3219847) (lf 891787499989942280) (lf 3219847) (lf 3219847))) (node (node (lf 116558702723204) (lf 8043681221830785957916) (lf 116558702723204) (lf 116558702723204)) (node (lf 1414164371814629418) (lf 119860189937736) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 50033349713947) (lf 1130496976098770982) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326257) (lf 8781388851895389683734) (lf 3326257) (lf 3326257))) (node (node (lf 14966841503) (lf 981879283881033772) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 136353669906516) (lf 112713432342723) (lf 112713432342723)) (node (lf 65428391780391) (lf 1130522266477199422) (lf 65428391780391) (lf 65428391780391)) (node (lf 3514795) (lf 882795691481792544) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 109955995058187) (lf 101166479114282) (lf 872488965)) (node (lf 102816082649251) (lf 102261695397942) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758980293) (lf 137997836943368) (lf 13758980293) (lf 13758980293)) (node (lf 2056439) (lf 7231862342004387381256) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 1080990363466727526) (lf 8781650087062056714310) (lf 647215)) (node (lf 11879686289) (lf 1008908578226700346) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 1130514567479771162) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 7453160222693544607756) (lf 3293449) (lf 3293449))) (node (node (lf 153937533648904) (lf 125354795368476) (lf 153937533648904) (lf 153937533648904)) (node (lf 106115691405487) (lf 136352864600136) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 1103478677137915946) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244351) (lf 7453277321781414592534) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 11543593004) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 1080987063388291168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 1130534361507938372) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342703) (lf 118759604551712) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 864793392365174842) (lf 891817192172601406) (lf 1105927)) (node (lf 130304007577771) (lf 954875276826345526) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1130511268005314572) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7969759126551875895304) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574581133446) (lf 7084324429206577840156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405331) (lf 8855392024062220468288) (lf 3691405331) (lf 3691405331)) (node (lf 5973385289) (lf 134703462531104) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 7305703363693911605260) (lf 3522841) (lf 3522841))) (node (node (lf 120409073885339) (lf 900814488306368556) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953567416) (lf 8855473095452583051340) (lf 12953567416) (lf 12953567416)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 7305793441184017317910) (lf 3342663) (lf 3342663))) (node (node (lf 12148056227) (lf 9150422829054728552500) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 1080990361923174502) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 134704670769240) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506553) (lf 972888576092618784) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 12885426183) (lf 1071975470918910040) (lf 221195)) (node (lf 4228259887) (lf 1080987063388209206) (lf 4228259887) (lf 4228259887)) (node (lf 16175079631) (lf 1130493676490096662) (lf 16175079631) (lf 16175079631)) (node (lf 1693419988264583256) (lf 7231979435594699227144) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5570256915) (lf 954848888547098652) (lf 5570256915) (lf 5570256915)) (node (lf 34638307680279) (lf 12885770304) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120967257) (lf 134702523777060) (lf 8120967257) (lf 8120967257)) (node (lf 3162407) (lf 792716001010778134) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 9150449846254446313516) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 8855446078252865290324) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 138001461477438) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359063) (lf 8781623039076013375510) (lf 3359063) (lf 3359063))) (node (node (lf 10847144907794593103878) (lf 8043735278220454035508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 138002266234954) (lf 13490512009) (lf 13490512009)) (node (lf 110620845065368920025317422) (lf 8190984947447971807240) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 981870486713761803) (lf 7969849213937586257956) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1138823) (lf 981883680853491723) (lf 909818391173873702) (lf 1138823)) (node (lf 101166211170440) (lf 8855473082258443518004) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410416439491) (lf 1130507969201946632) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 693629116385280008) (lf 974947) (lf 974947))) (node (node (lf 112711552966797) (lf 1026943869403299936) (lf 1071961172301643838) (lf 112711552966797)) (node (lf 62126769446957) (lf 864793390150582330) (lf 62126769446957) (lf 62126769446957)) (node (lf 745555) (lf 134700241584150) (lf 745555) (lf 745555)) (node (lf 3293443) (lf 909801898499457032) (lf 3293443) (lf 3293443))) (node (node (lf 116560313417860) (lf 8412670146501176623132) (lf 116560313417860) (lf 116560313417860)) (node (lf 105015911211163) (lf 1026930673317609544) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1130507971215212582) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473717) (lf 7453232285785140805654) (lf 3473717) (lf 3473717))) (node (node (lf 6509830173) (lf 1008900881645305900) (lf 6509830173) (lf 6509830173)) (node (lf 125907840311491) (lf 8855473103149164445786) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 1071961172771455038) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 972868784883023904) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 119856096297014) (lf 7969849217236121141290) (lf 4630618117)) (node (lf 837764100167843978) (lf 900825483422728246) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 1130485979237498892) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 738665112659066888) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 15435874315) (lf 999917871512141912) (lf 1302673)) (node (lf 132503030833297) (lf 1035930175990972474) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 1130534358689366042) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244301) (lf 855760899175350284) (lf 3244301) (lf 3244301))) (node (node (lf 32437539397651) (lf 1080949679992946716) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935583390) (lf 954875278302806092) (lf 105565935583390) (lf 105565935583390)) (node (lf 123160269373598) (lf 1130507971483648042) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408193) (lf 882806692101259286) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 900818886352879668) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 131956428636256) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 1130525565549002822) (lf 66527500755017) (lf 66527500755017)) (node (lf 3482023) (lf 891817184522125344) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 1035930177937129530) (lf 104465953521726) (lf 581639)) (node (lf 97318390243469) (lf 981901273039798326) (lf 97318390243469) (lf 97318390243469)) (node (lf 1958095) (lf 1130514566540247052) (lf 1958095) (lf 1958095)) (node (lf 2023543) (lf 7231916385199915925512) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 8043555121041219354652) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 8412724209487914467392) (lf 12550824099) (lf 12550824099)) (node (lf 8120967257) (lf 134704670638112) (lf 8120967257) (lf 8120967257)) (node (lf 3293467) (lf 101164465848332) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 94565113970732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 1117004865827848268) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1130511270421233712) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 8781532967083465801750) (lf 3260747) (lf 3260747))) (node (node (lf 12148121765) (lf 9150449850652492824628) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 131956831289446) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177957) (lf 138003608305758) (lf 16175177957) (lf 16175177957)) (node (lf 3375485) (lf 1071975465952673824) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1269899) (lf 954873081225707592) (lf 7305793463174249873470) (lf 1269899)) (node (lf 7449468971) (lf 1080989262411497526) (lf 7449468971) (lf 7449468971)) (node (lf 16175079629) (lf 1103478675795738646) (lf 16175079629) (lf 16175079629)) (node (lf 136905708437688) (lf 8191210127429340741640) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1728659) (lf 85769020948508) (lf 1728659) (lf 1728659)) (node (lf 65425170161687) (lf 8043699260418551283784) (lf 65425170161687) (lf 65425170161687)) (node (lf 136903762026697) (lf 1103489671851704356) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 972859988789952534) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 900814490588217388) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 1026937270387376212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 138002266783818) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359067) (lf 84669374922778) (lf 3359067) (lf 3359067))) (node (node (lf 15503515811) (lf 9150539922645040398388) (lf 15503515811) (lf 15503515811)) (node (lf 119310502109321) (lf 1103464381204840456) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957436235982) (lf 6272568599774962565128) (lf 131957436235982) (lf 131957436235982)) (node (lf 94567328563244) (lf 7010528451209908797478) (lf 94567328563244) (lf 94567328563244)))))))
set_option maxRecDepth 524288 in
private def p35755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2411486d900fa20548c38295233209a48d6c1bf048146a60d78079088a10ec6db8dd300820d8c00948df8d12237a8c3d187235146ae1488344a35346a46ba91998d12466419e51a9902a34d436c807d0452090c3468689053a09a41488241005a45e465f80772352469c0728ceaa3531a2414886d900fa0904011916d089645cc06b81971bc1469e13a805d0d12469c8bf4815902a05dc36c822904b2355c03c825f1aea09cc0cb8de122e6064c651805b19d6039405c86c50d261c3412182a30d12469e1a3833ca34b0a541a2481599d620548d28c3a902b46440668814a34b08546c551a38fb61bda36cc6d9018a468a36cc229234233ac34686d904da468c0c98ca3025a46928d1c22923420a2c34491a2a34b084c61d51a3a3320d028c2c7dd0db51b666358229234233ac06e9185051601d412186890d0e094c1208d15005a00c401e9179197e05a404686bb0d261b648d1834101a6065c0c984291bc2328c6e980f50a2a05228d1c22923324686346868904d609bc04082912339467e137919d837209023a7c4630a891a763ed874e8013052436d86dd0d2e1a74363875f0172002420842298452362a0b0c07f02c145de8bb816900fa31aa8cdc34505160d72114c22900c2033461d919b19d508a634482291aea237e1a9833c845346546ab8229048a345446f8ceb042a30ec8cdd1910326465e0968ca2a2f3063c8b348df845246546ab80d1051635d41228d1519d6205410a8c3a902b04b465180f9024908a6344881511be08a419e48df8d0e20148c380bf032e064c0c78de1194632fc07a88df2335200e215841084531a241a28347232a355c3438689102a25ac4cb8229100a200c8c3807922f120568c391951aae01e43448815102e25bc4db8229233a462c1a3919722f3030406a828b1aea45e4675519d8d0e065c0c9818f1bc2328c65f85152337374c89384cb1b8d465e8cb919986a6362a8cbc347232a355c344896f136e08a440a918700f235d48c881971bc233ac8b980e522fd46563449189810246228c9c43b084946463448344a223020c888518f8ab61764356c6ad0f551eb63f187aca31b1bf405c86a10d99462e344833ca3031a243439180a3130a4411e518799d646160bb86890d0e05e40bd8cbf194601fc8c05183836207d28c0c10102c945fe151917d817245ee38687db0d8945e6344868701ca0a8c38687130d261a7436286ed017245cc6f085410a8e06a40b3917702c232fa46fccbf19d645dc8b980770d0e145446f814902ea1b7402580a50d3a10ac3af841106c611146db517782ce05a46359175809602828b9c68708a6113c8b8cdc7224e374a8b7c689019603341a2516d8d1245ae05f80c106891ef630886a78d4e1ef28b4c1e72249459e344868722cb01fc0b2516388ce151219fc63f0c6e16aa19ec33f01a20cf28a6c6890532182406983408e57196c1d184be8d571aac39541c3a29a1cb20e0c1c10386192a8b0d15b0a953c767b48f1d0b1a3d9a33fc657061a19fa33ec65709fe19f2354c6a90fad457e0cf854ca1df1f3c351c6a30fc243ba8aec7cf0e371f8c38d44cd8cce0f14266514f81aa150a2a7c68b0a9e453c3f046ad8d5a1f7e3ef868aa2b7451c3c851598cae19fa8abc1bd00651cf6356873ca2ab1e543548745069d454e0d3834ea2a31ab439e834e8edf1cf4392c7ed0e491a963b786a50fcb1f94345514f8fc61e428a6c7ed0e314456174871d8d16445438e514b869e452639f91478d461f8434546778c9e19da8a2c12306051f163e2862aa2871f4c3b746d58d521b523b5c76b0eff1fb43bf51418cae19f289fc76b0eef1fb43bb513d8d120c9419382df04751b8e37182c78fa61c72159c2c70566035a89dc02d005e15aa89cc1c7052608ea89bc09702e944d633584e10246133a899c63f0c621a4211cc291047144c6147823a892f18e431884fd0cf9123624680c3092d44be32984d7093612ba896c019005e0eda0ddc1bb03720ca2895c325065244a604081b9052208ea893c08308c20dd421451258cba0c1c1794b59a24a16d42e08b58a24b2d8c2db8b56a2470a94890c6f7223f1f6c38643298d120ca21e6c0670799447616c82f2a23703240678032a23319442bc91178d161e7488ac7d30fc906f60dd81bd0c95444e0338461079944462318428a21f0bc408a510d80ce19f433683d4a2171004038510988d6035a883c0ff09551a0e33686828d0b140434251058cae1a12881c45d092944063448ac4a1ff0a3430350fd9856145461950fb8cba079c2c250f581060dbc87a453f88b6019c1f7836d079d14ee29f80d30a7543e6030845b07ee0f3a87bc06101de0ff403850f5886e116421050f388b60fdc1e650f18d160d343f087e30e7d07be0f781dd006543463f286a50e3a1f8435187cf21a113de33284f70ced43be327868aa1db18cc34850eb88161464874c68b0efe439e3f687dea1cb193c33a857521c71f3c3cdc7e30f35438634587090f7e1f9a86fc6410c6643762f48690a1b7102c28e50d988e6121c06b50d78c9e198c2738676820b04140af4b7789be13645bb50d58c9e199433b50d38946129401950d18cee188c17350cf8be217cc05c50cd853e1852865c2d5065e0c5a80ad09d2116166480a50c9837e0a3c10150c78a5e127c28c50c5853e0932339c64f0ce5) (ReplayFast.packedGroup 6 0x469c22b8dcc8d3724ec34d8d7f00121a6c11480ab1a3a18dc31f8687224e16cc13c8d7d0b322f6c8fa469b80f224ec8c980ab001208a434686870c7e18dc30e85ab2422483c9068b5702f63744072869b224e11546e152138d0e020c89384250876316a908c6871a5234c4893860d1a4e162c5eb520981ca038c603493b8156002411492091276175490880e516ad4846114893b0baa48448db920908a201ec05580090d3605ec5abc68d0c7e18dc30e85ab241a33a234dc05d04f21a248d380b9048a1b2434d86fb2392460c2cb858d05f20cf41868307144e2f9c32a82e722ba19d249dd211236e482402e822908a201ec0558279127646545ab8cc702f602e4364869b0df604b460982151aa633c42c681ad03ed2d5e8ca80e5198d24ee90891b724120174114845100f602ac13c868d048624ec13482151aa6304c30680e322fa05ec663493ba34201f41219211241208a4228807b0156002434686890d0e18fc31b8291048200b48bc9213234e0394652861d0b5633a4306858d173e24ec5eb840b013e2d5a909c17b03023292908d2090452114403d919301560024344921118fa0204148823d0482090c0168c7322f203946378179234d48462ea920f8d1a18fc31b861d0b563284906c60d0b1a2f5a905c245189148260048d1d0012331411480090156464c9048d1718f6016c228807b04f203940bd8d310c1a45f41228ced042a04b4607520998f6016c228807b04f21a240408291047a0904121802d22f232a40c08cc501ca45f43068d30a40f34a42cc8db88d7b1f7435e517da2fa0a92902cd272407162c698520181be1a5c62551ff8b3216346e151fd8d0e32a465b8599224e32d2873c62b0d16439c3e051fba22e15d28fcc0eb23ef013405051f580f201740d891c9045a1be48f9c7dd0e0547c602191ef87ee01c28d9d1b30df547b602e91c8a3d7119c40a4bdba3c2089c5ed51e98d122f0c5eb51e782f205a405c808f23cb1b143ed86baa3c701f402180a0a3c31a24561493b8d121a1c5cf8ac1028624ea8efc063008a01c234bc4590d2d1d5622884551b711a8637b86fd0d261a8435787552359477634d91db8d9202e28ecc0b90d8a1b24349869b0d5e1d4c8d6d1ad00d5475e3e58752a3ab064c8c851d380ba017c69351d183ee473e0d58240a39306c40fb40ab8156464e0c9918180c604aa34bc07d0d0e464a055d1810156305c0708cca8157002411491c9015646ac8c080d91ab6010c68d8d3900fa1a3431f86370c5e08542d58d7119ea15fc134858d0d2e02925e1c22715811a5e222843b1abe359c2b885d5178502ae640918101b202ac8e482290012346c141863f0c6e03440cb818f1ada32b466580f501c2305c8db82150b5635c42c6804300fa0174346868919ea06b40fb86f90d2e1a548e7803106be09040098269008202942228d5ea39f43e48e5c4cb1ac546068e4807d0452471c0048d1b05060174344918101a205dc0c78cad00ee02e4364869b0df635c42c681f7035606c41208d38a303472403e80091a3608a48e79181239546ae34491aaa39f1a2403b8079195a34e48b38291005a09028e5d1c70506017434480b90d921a6c37d8345052234e40d891cea30301f48c051c98452471c0048d1b0506017434491a118a6465403a8d39239247448e580b9068a031c8c0cccb02f205ec6569181190147460d8828300ba1b2434d86fb239f07dc8e6c58d1ae147268e48c52a39701d40bb80b92393037466551c78d0e114422a91c59ace449c6b151b58baa0d9428a8416a30f01fc8c048158d0e1512004c689052a0024059c17706890026114918700121a248da91a1232a0a543448207041e0cf41a28347032e064c05991c5102a311461f812d17f947166658c17025a320240ac079048e037c00340b38d0e02cc228845708aa20548e1d1271b7d461e00491a1232a0a541148689230e0d128e0ccb5224e32da8d8d1b1017146fe04682a30d7a46f63ee870ea377020c8dcc45901ad00260048207236f1a248dac35d067946ce3e586c8a3631b3415391af8d421c528d6c005078d001e13c8687054645fc386800700b6017c3498c7d19261c04893822d2333175464b4cf980ee01e46554009852a1a240048344932f33e41228d3a8013064c0048c77198204b467c820f181502b603e816722e900260c98009199632040968c17041e356a004c229052a01f436c8009230e06bc13f8079031e064c0cb817701a61a3413480650d121a1c31f8637048a02b419e8203068e0a8c2d4870d224e1a4c380822d0baa325c02d8814815b01f434380ad01ca265c8c98cdca30f063c0c9819702ee34e46558c7d1a9e331c13c807700b6115c07280b90d8a1a4c38682790d120cf41a382a9174b18346a946dd8f661b724cbc27f00f21a1c22885d5132e08b438186970d8e02e40728ca50a2a3392004c02d22f200c400d868d052a01f436c826904521a24343833d22da0d141a380a50142034c0bb8197032610ac0b3842906ba083c30e8009174a320463b8c6f192e327412285d50a2a265a5d2c05b102a17544db85d50d0e461c1228ca71a1a344428a860d1749461e665812d182d00260048c7c902b09fc03c8d671a0e33746e6824501ca115c8bf4009998e34e46558d4f1a92039413c807701ea115c28a80088db31a248d642298d1a)) (q (ReplayFast.packedGroup 6 0x499607c9264a4c7498c65f4ce183723382933c0d5092949960318195024d498e18a8d56a4c310a46b3525f850e345a3abc73b0ead497603e868904aa08f28f2d1e50171496e69c83151ab949660409230a4af0e6c0f74ce18d120204129823e9937338464d5255862a051a929c69b0d7d494618a822a8a37127c297851aa49f01e4115524d81f6459a925c287048148c63449230a4931b3436180b9089e114c4d88cdc8e5f1f8c39751f780fa03a412f91f6a4871f443a05231837e0a3c12051518e0e004c3c6869ea23f19d43f0c68b0f9e1f8c3f04d118f661b2a670cce118e604cc6004ce1826204bc6034c9b993633840968c2e95e7186430246a98d521dca3c0c7e30f011cb68a8872c8fa31f4c3e849759962461c645476d8fc61db2407c2cf05d11b6634386891a2225d4579880f223e461c9188d5d1916016c66980e502f6492406880d30322366c9218d3f04821b640188d1f085209d46c9807b089e45f43058605248349046d1524381ca01e413992431b461814304860b0b0e45f48fa84531a3e16946c8524388ae490a924c80f0d0e1a2491252478852364a921c27300f20394921524589963642921d17d248318346ce523f840e35da91ac2411a7d48c65749230a23f2bcc658923515d30d1c57491008e031c0488f82a2a46b25d45798cb124630d648dbc689236d203e346808100fa09ac40751b795d22a7a579c689067a25d46889175195a2bcc0038347236d475637d81f4a36f32a413a805d243a1a1c8c880d302ee065c6529215197203948938cb700f6113c8bf4af38166468403e921d0d1a1b648db820704d125d6688897522ea34448ea8975a20225d491f8ae9951e0cbc57b4975a46a0a745fa8d9d21e218fc31782110d1a15fc920820b0c6e25d457482b9055a2bcc2da923115dd1cf61a6873d0e59490615a830d058626cc4d385c1136948d691a923f856a26da91acaf7220235dc1978a8ea46316ac2d784690c0947566578ca5243a085c8ea92309a2334448805231a46231ba913c2cf05cf19541734d119a2248d4913523d9aee081c1058cfd048a357291ad175048648bc69f92350492487c62a523ba426364a91cc12d19a548de6c984511b4548be03f8689245d48d66bb807f04861a2467e82111aba487c62a82471a7e06e411f5233831e0d12913cd1104861a246589195243a0d14655819318de32946579227246304b4601522f847e08f401680d122cd48b61f4803b00d53446196862f0c8618fc3468a8f065e2bdc9159125144e0d5c1868be706b20b0c5f2857f179e07342e08d10a4570d5c1088358a1a3434434552298b6e4392913c217042a32b41228ca6a447488c669522581f60592911d187244304b46455187831a461a90fc07f0d0e1a2407d817302c5487614c921b8516001a90cccab0baa32da90bc49d21cd43f687e8c02816702cc8db52158c7e18dc908c5af0c11482e22f80d6a40309cc13a8d16a36f0a748db40b3a32a0a740598007053247548c880d302ee063c0cb86090c0a33e43059201041e1694904921118fa30046398c9d04e60164905917ca423482402d9211198e339466c827308a645f2908c05b241e09cc8be920b025a30ca907c12d1825482e229844f184e2d5c6dc52018d0e18fc31b8c7b1a2e331469685af00b609cc072912722fa113c69440ab88a6113c05551e381ce478a8bac0fb22f1448e05f80c522e907ce0728c448167480403080b323d20a640f991950c7e18dc8c89123017e034c06f80e50c1231148f8d1f10b5d480605991e9232a4824891c29904ea07cc02e863f0c6e464406981970c121814305818f0b5e33e41e0912322fa2a142278d4ea34f018c0c98124a2470a6413a805d234e112c30486050b0e182c89191c8816747a414c8689016547a614e8006a3c31f6c380493b9276482c6274b578d0e449c560c12d19252a163438d49224e351a4d8c687084a484c2158037011d24ee125824719e11a6e3e586b28d271a1c6159127184d0fce343845108aa02ae69491271a4d001e344833d07e6002449d8d29045202ac8c98a851a2e01e434391271a4e115431b863f0b66480463d869b0d1a1a241a38cc502f6001c30e8d31044e18342c58ac087e746dc34d893b232608a405580090d1a18fc31b83f3042a18742d58693192e30ac0968cdc8d271a1c89391ff0d2626c434b91a093771fb439646938d0e449c8ff8a8517be18348f082271aa50fce34d893b01560024114868d0c7e18dc30e85ab07e6341c6888a850c1a16341348cf123d226c21f9c63f0c5e1a342bf821d07e61a4c5428269137618342f78d53048a26c24ddc083137609141258d47189e354c2cc80e700862f140528571087e350a542c0830d121a1c9074693835a017413c92071ba22a140fb860d0dee1a4c38682a501ca33721f9c0610d0e449c6e88a850c1a16344dd8bc5234215c407380431b520fcc0384a85848609148ca8d488d3724ec8c986890d0e1a6c5428c9718fa020c9074a858d3624ec055800904521a24343863f0c6e2d5c04191270b662a1468b920f852209040188429241b034c1a24a858d0e449c90682911a8e16640918a84a41b1a1c89380830d120d140698197085200c41208d4717b7132c6a74b578d1235246948081052208f41208243005a33748bc80e502f632dc1a28077032e) (q (ReplayFast.packedGroup 6 0x1b0e34386890d86334a8e7c5f503260cc441980d10d0e1a2407080e301b632946698ce519d6332c622925d0d2e331c361ccdd062a175428a8ab08beb0cc417c883302ee034406280590d1231bc63d8c9d00ee1b0c93885f518fa090401891cf19460a0c922918d01c6036c9398c80a48b034c06585870b320f5464951cf85f220cc6378331193a0314069868901a217d463e8c7b047a49c4361807702ee016430486050b0e473c8c68275057232028c6d18d03ed17d617c8331193a49c463d86c3106631bc03b817701a6034402c827b0bea328c30486050b0e07dc37e878d0d9a02e48e7c0e30c3232022fac2f918f609ec1988c9d24e220cc63786870bea325c867c51516af17545d445f5906631bc03b817701a6031402c8687224e10a4649835f06de166464783dd078e1d4c3e586c901720384639433185f2065463d8197191631cc06980d106620d24574927f190249dc361883318de01dc14080e102ee01642fa86fd0f1a1b3405c840d08aa2d5c64b45f5850207dc2c68ca086630be40ca8c7b0d8620cc6378077032e322c1408c7301c205dc06980d100b21a1c19881f70b0e17d43048c81194616646499127192e114405c86c50d8e1f6c3ee86bb0e06473c63e83150baa08c22fac6c3106631bc03b8c7301c2322c0bb8059053a0d648db869f194617d436f46c381a2031434481ab0362090463e433180b20be40ca8197191620cc6378c7b18e603841988077050205dc06980d10dfa1bdc3c687db0d9a1c34361926d06b20aa48db860b219e181465146c3832a0be44198c6f18f6065c645828102ee1bf43c686fb0f961cdc36191cf18fa0c5419951cf90660654637807718e6038406880c50d1208f492e8243252a30fa198c077050205dc06980d1018a1a1c34491cf0dfa1bdc37d878d0fb61f2c366870d0e6e02e4198831518fa090411e8031048610a41518c971902114493b42f9a5320be2890c68708a2115493e436781a6034430486050b0e182c1b381f885f30be491c4bf58baa34fa36fc28300b2038c05c86c50d921f6c3e5870d0df60aa40fb85ef15ed1a7e13a80d301a2182430285870c1607dc1b3d12105510be6068812d05f24a04069918b06ce09d413d82831996331c6759195057a18121b3c0d301a2031402c8689199e0d4c66580e306ce33ac30486050b0e182c15487110f961bec0fb91c9250d0da61208cc686cf17b400342f9825a20cc94c834b05f232921a5c19719a50be60688121025a4a6467283472502034c062868923164a9c17c827504f60a0c952926c86030f3c1eb806a85f34a9c18082f9246a03d402c836703ee1bf43c683691b26113c28a834a86d31a1c922436781a603442c386091b4616346ce434b97ea01dc0bb80590d9a1a7c36f80b90292038c0b3929b0696004c39f836706d21f0e3f187c30c554a9e34384cb1b22449c6c9851514e14a9669f8da3047a0ae43025299824220cc1968199024201a494c8c9aa547090c11552998d0e4a628eac7cb23a949fe343868924fe0cbc55952a18d0e2b72887c051221d4a7e18a8330a53b1a6c388529b817e031401a80370076315494b8d8ca46b03440628689035606c491a52998aa614ea94bc44501454a5601b816901194a4e6ab8ce11a294a463048d74a4df01e403d926e90a309f41398d5c906721440c8883325114a3e06980d1089a11446df8de1251b169430452498baa3732419c85110664924940c12d198902ae34380aaa4f70a146ab527586920aa2937c4cb150949168939244a49349244288687025a337489384cb19b1492692c8851027a1b6492485d5025a331a924c85101a603449248609099616940968cd8a49304b46754851906604f436c8191031e461c0bb805918f631cc6458c9d24b203849388c7d00f209f405c86c50d921f6c3e586af0ea6492464b85d510a2328a924c0d301a2032c06280590d0e449c2148c9300620d7c1b78203191e161c8d6c3dd078d214606980d100b218242d28587192632841f191ac906706440c7918702ee034402c926f10a231cc6458c9d01c20a04938883324ea02e436487cb0df6473e06880c50d12460c0fa91cf18f920ce8c3818f10a2322c1408c7301c249bc09e86d900b20d646408349106649ea428c06910a24924070920919954926937819102ee034c06280590d0e1a249408281025a339490f80fb188a058c03a816725161bf43c69248a51703440628689230607d4943d1cf198d21469438850a51304b4672528781c2036c942d21f18894a0e22b917290a34a04140926f027a1b640bb80d301a20164096885125060ae43028a9319d617bc86791b3a36607e2941c689147a48bc4b28227198d4a060c79238a4ff1a1c538527d99ba449c66c52798f661ce2937d26f027a1b640c7918700b231cc64580e1050249e41ac926d069221ec93dd18718e6063c64583490322327493881770d1245fc121922f18fa089c5505279a30e064464e9271031e322c1408c7301c204f436c817701a6034406280590d0e1a2493a80b90d8a1f6c35d921f187e00dc07d816302ce023c046842b048610949178c9718fa175493bcaf3194549d603c807518fa49ce92e8c3ea4e31a1c2278453192e449c649526f831e0bec91c526d9aba0bec640526b8d1249a614592328e0f1e34383519d8d1233d469c80812339) (ReplayFast.packedGroup 6 0x81c6c1517b8d2e364a8b9c12d18ee081c643470f81560cc492c86b380d2353c0ca920f18f90a9e34680ab01a6034430485a50662182c419925919f205dc02c917304d61a5c1538d4f1a8e35240cb844d098e45f2153c68d015649648b9826b0d2e034c06886090b4a0cc4305883319f205dc02c82730d66065c4b382a7069232d465b844d23611ace05580d301a218242d2883324b233e40bb80591b7e3734226917c854f09cc34680ab24b245cc135869701a6034430485a50662182c4198cf902ee0164343868906b2259c1a4831523620a9c54d8a9f0e221c3c20687cb0fba37446dc86b30e060f8c115800300d545ce19880b306b2259c1a4897892cf366c0ca92208beb0d2418a8966866302ac92c883301a6034406286870d1a0cc422b844f08a647048b98a850c1216946dc8dc3084a1a5c87a921308f605d41358da702d2091c1f488d88663182c41980ab24b233e40bb80590662131c05c83690d8a1f6c3869275247d131e42882771a7d0da605c917d0d8a1f6c38692751a7e091467e4331815620cc92c8cf902ee01648c58347066209cc8bd80b8866302ac0c9925905f304b463e40ab906605dc06980d100b20cc42fa8193098e181430591ad05f232a46628d1f1a5a02ac03b80e101721b143ed870d06d249d468d436981a6034457984c685f303442638331018a016434482f906d23394070929b1ada0d2434f81ab036249f294dc0d301a22bca93ec2411a9d0da68d680d301a2131c3048587106605dc06280590d0e1a241b48ca501c247049398241006206ac214918d00f632da939ccf9195606c48c651c18d0e113c22991c086d346b406980d1098e18242c3860502ee0164343807724e60da494c918d089e114c93e529981c61864665436981a2031434481ab03620da2939c07705f246b406980d1098e18242c3860502ee031402c86870c7e18dc34480e10b5e0f048939273035600340d88241150a113c28a80b90d8e1b2c3ee87b30db61e2c0a49295833e14d2939c60b231a07dc22786f70fb6186438692751acd48d605c834922f745ec15442f9a35a034c06884c70c12161c2fa819306620be40bb805912ea334c91a8d9b00ee03848c691cf8d0e113c2298d932387449c6c851ad81a6034426386050bea064c0628689235a0a0413a827b1a7e21ec6ae51ad81a6034426386050bea064c06286891a3e09f413b8d171a3621ee15c823c898f17d40c984c70de31bc414182851a3d1bc669a82811b45131e8e785f503260cc4419817701a2031402c8689098e34d465f8ceb1b4637848b9807701721b143ed86af0de221ec6ab8241047a06ac0dc82431a2a00e48c6806b03a616e46f3487b906632fc03b817700b245cc05c86c70fba1c0c36d80d3017e03143438315036208ac1219177028e052c00085151ba6109421591e70dbf1a5c63544c7a39e17d40c9833110661a1c2638d2d1b3632e436f8d4f062a21ec2288455219f470c6e6487b8dbe353c0d88833197201dc0bb80d3018a016434380b90d8e1b243ee87cb0e061d4c11885d51b9a449c2148dbf06be0dbc2cc91ad1b5d1b7e4198cb900ee05dc06980d10196031402c86870d12090401881ab037210a46868dcd007211448c680b90b0e16643628dbf0fb60c02263d1cf0bea064c0bb80590d0e115c2638359219e21ec03b80b90d921f2c3a992730dbe331468f8d29252a346a8cec34915b91b7e36f819306b2034406286870d1206ac0d69235048246746638d49252b0d2428a8adc8dbf115c0bb805900ee064c1ac918d0b324a6494a86df19ba145493f52998b0e034c06880cb018a1a246c88d3f048200c41ea52958dbe0d248e8927e8dbf01dc22b868715ba1b7c8e8c5151acd21ee2fa819306b2115c419817701a203143448ca9196232946568cab0692090443d81ab0dbd433e2fa8193098e0d6422b883302ee01e48678ca91962329465681b106921b7a263c457239e20cc0bb80d3018a016434384c70db232a48e88cf91956486405c85d5224e10a436491fd196a0d7c1b787cb19661d4c8d651d1906605dc06980d10196031402c86890482497401881ab188201d401b80b9231a1b142c385990fb632d4180c6af0601131e2fa80d10196031434490cf098e331c120802d0251131e22b91cf02ee016403b80b90d921f2c3a990cf24e61b2c3d9878b0d8a1f6c35d80d1018a1a2426391d10a2a352411e925d04864a5462f51d182ee034c065863f0c6e14d42a491d11a8e35341fa92878b560f4a8e8c83301a21a1c92e8175033e2492263c457239e05dc02c807701721b243e58753219e49cc36387dd0eb617d40c986870c7e18dc34483c10b6647445f78d1f1a5214541b2841715662e8c2af83130992131c87351d188ae05dc02c807701721b243e586fb01a20314344859923a24a063438d490a2a2e8a939c0d301a2031402c86870d121014214803106be0dbc1208d431a2e49c454250cf88ae473c0bb805900ee02e436587b30e721b243e586fb0ea61b143ed86bb0bea064c06980c50d0e433c8938425085210ac1af836f0d2e49cc943928118b605a44d8528780ee348c625803b02d2023a940c05924ef16648e4527380b2331466c8cd524e316648d650cf82ee1a1c93890cf1b2549c63438689062a2acc19a8ac50a2a144c2e98d2917ee0bf4922c2f521cd)))) (q (q (ReplayFast.packedGroup 6 0x5a462d91f7224603dc68142f98156496417c8cc6958302b405580d301a24a3456046b38d66323c9448c9c991f1acc34385151892449c66e8c57825a325a624c0ad15832b0466c46b381560a9c056890324b204fc4198cf902ee0164343819306620c5413e80b90d661b1c3ee86db0e0647640a38001001a08ac1188243189236fc6f091272491312641980ab24b233e40bb805901721b343c687b50d961ecc39c86c50fb61abc05682a7017e0344317863f0d1a1a2428a85f106660d1c16482051892182c035857f0bf216e455e490381a603443438af3250636fc94787548d67059c0559259015a04fc0c9833104fa0c544198cf902ee016434380b90d8e1b2c3ee87b30e061ce48ec86b31b7e3784672912702d2373463185d52246090c11746b3866209f418a86870a2a17c4199819d19b2449c36145f18d0e45c2198c6871b22366c89385151b2504fe54285151a9d02b641980ab24b233e40bb805923b2465c0568cbf19561acc13f80b8815b1a1c05686890be22aca056c13f066202b48cb91d9106602ac92c8cf902ee01642f88903017246d462b4903866202b415388330156496467c81770d8e1f7436d814901ea240c64545f1866202b48cb91d9106602ac92c8cf902ee01642f880b9191e46d60cb8cf19a7e09fc6d14c8f815649644198c57833233c411445f1815a17c4296819712ce0d2a2f8c331054e20cc0cc88df199e04b419880d3018a1a1c64e8515192e10a491d836f191d0cc6056919723b220cc055925919f205dc02c812103260cc469f8da304fe02e436387dd0eb617c48da8d928be320cc055925919f2465c0bb8059015a47646d18d3f04fe02e406980c50d0e10a491d836f1b1904fe09f85f1032e315a678c27f247d315e2f88193054e237c64384cb1b0517c60b380ad232e476415388330156496467c817700b234fc6d18cd304fe05a405c8c550d8e47dc89187dd19fa090c34a87030be12fc605c86c50fb61abc03546b3a3b220cc06980c50d0e49ec214923b06de32ca264c42b0849105e63e8c3f18ee448c07bc1af254502b641980ab24b233e48cb817700b2476491e80b90d8e1f743ad86db0d0e1a2462b927b015a355c5f88d4906ca331c3598cf122e6353c28a8417156605242e8831301ee13248734cf18d8a1f6c35782a70156496402c816723ee33c402580392482483c6a140ada3b2315c93d88330156496467c919702ee016491e80b90d8e1f743818315252e08ac12180aca52f476441980ab24b233e48cb817700b248f405c86c50fb61abc153800318920f8c03540ada3b2315c93d831501560a9c05683e31893082c6c340ad906602ac92c8cf9232e05dc02c91d9247a02e436387dd0db61b143ed86af054e02fc102806b000200dc01c8147015a3122948c4cb194549f62658c96a4f702ac92c883324c31b6490c8cbea48f175420b5241817e031494b5173815649648b946b38156496466388331956313c0ba81690d6624963438515124948fe5ed8c7ca47b09f493d4c57a32e476441980ab24b233e40bb80d3018a01643438425086e1a5c2158c571aae350c142923b0171315e8cb88330156496467c817700b209f405c923b1966315c01b91e719a948ee36287db0d5e0164910c03b241f0f740355197a3b211542298de1032a465c67551d9a5360a9a8e5c4291a9125a646f8d829207237c64342a78156034c06882a7120635740c98197001232046b6928d2395240e0559259054e34e44198cad01a6034406286870d120c544b491c71aea18149468d711ac60f8c2268d67084a1a5c665847b02ea314c0b4890292d302ac92c82a71a7220cc656831501a60344343868912d2358c8938d67251a35d45d2c5d51589103e13e8315001e00440a6840f046125a641980ab24b233e41538d3904fa05dc02c80b90d921f2c3a980d3018a1a1c6b883e312d20f1c1af836524c125a606980d10b0e162c94842ff87c646b2153cba504ee034c06882ff0c0a1a3405586090b4a161c153883324b233e40bb80c50d0e1a246528cc719d2336418a83e3235a113466e84250d2e11ec1358c45048e25a28d6c05923b12e9617f80ab01a6034430485a5054e0d2c6698cd919ca064c2658c7291cf0c5455042ff906602ac153800924b2334c6638ca5062a0a9c05592590d1a1a246678207198209a4122896e85ef0bfc17b90e68eab449c6e645f18156496469f883319f2034c06280590d0e00e40d78013045a0d7c2ea9246854f02ac06980d1054e181400487550be20d2492045f1854e02ac06980d10c0a00241ac875511ce4964263883319f205dc02c86870d1a1a245d285f1197e355c93185f515362a7c135917f081a1a5c6e945f1906602ac92c8cf902ee01642f84ba5906602ac92c8cf902ee01646d185f1a2fe17c457b48e781a603443029241053e46dc14f86891542034c0688605106602ac92c9263044e2e923aac0ab01a60344153860500120d643aa88e715f545ce0ca82f891cf49641a4923d1a7d1d56055925901a6034415386050012131c1ac88330d1a2bec1a48755196202140b4817504d6239a3aac0d30692368c3aa845108aa48ea3aac8330156496467c817700b245f2153c68d054e1872387c7551b8e11346e943319b36065464542a786620a9c387824522e5462e36280b8a2e702ac8b981951a1a) (ReplayFast.packedGroup 6 0x38c304858700b2370c6df928d1a5a06c48e4918d0df610343e587050461370e071844d05fd36ce0c191509a470d4c6c1458981564642057c077030a02bc138828d052e0a642c483311aba347c8cc8d9c8b1302bc1498297051a09c406a80c70a2614540c2814500ee1a1c2c49127084a1a5c21b842906be163c6d48d2308f645dc6d98da707d2370a6d9c3e307ba36ca691c0590bfe161c6918d27232e358a691c05908a647746914da981c6036c6294d2380b21d4c37d83c707ba4724691458f8a2a061403b805906962a146a180db006e114c8bd458985260a5c146827101aa01645fb8d491ace34a407181b1232e17f46e891991b7214fc6d4803b07d201ac35787db0dee47240fa858f0b1249128ccc0e308a6164417f519783621a242ff858703ee1bec3e58ac90e0a1cdc115829f066545ee1ee8bf08e2b0f748d640af8a2a061403b80ab00b21a24057845f0c0a182430586190b0e20cc8b98d931a92359c1a080e304e60d1c15487110e2a1f2c3c686fb0d9a472405c8d2908a64a346dc51738d0e45ca8bbc689154502be28a814501561a1c22f86050c1218642c38833015e20048b9c0830852009462448018156117c30286191066340c40080d700ca019c90a48019ace1a343448800815f14540c28077150a0d2c0578d5308a6036c13b82fe90671a240408241004620ca400c07d18be09ac12388009a07359c6a4832d0d1a1a240758cdd06b2317c1358cf1848e17d2624c6870106340c21248338d1a1a24040823d0482035c0dc8c48828b051441980cd053233c46cd483381561a244199151868a366a419c689062a33c46a78023003e09020a2c143028a01dc02c883322a209c4146829905261b0c69f91cf1aba036c01b824723ca02328a8c45f01561a1c302915101061094214848322e3009406b515190661454055868922430d146c948338a2a1a1c34483151066008c00f8025019a033c12091ca99e302ac3468689062a353c0408293047a09040dc845f19e1340e24180d690671454055868d0d120c54419813f01020a4c11e824103722b046dc845b19e3181406b8619189303ac1374ac18d120204149824100621a1c2328428954b161c8c64833862a114c1e0851500ee0164343845f015a3524663834b0106109407080370856479c1388277015e1812056c45f0c7e18dc040923105264842055c0d101a620cc05680e301b602ac6568c410d2e2bcc93d4967a5223782481c69718c51b0e6cd8c550a2a45ea1a5cd4f189e145417cc6971a9102de30c8c531ada1a5c8e840af8c3234e2055c0ad01c6038466580ab11be333a055c0ad01c2036c622869719ba02ac92c8cc7016e33ac2ea86870d12334c057831506c62ac466a8409088a2a92057c0ad01c2036c622869719ba02ac92c8cc7016e33ac2ea80e3199602bc4198cf919a61b0c18a8ce5032a31cc07a82f9040a330217cc059007206bc8a88230816f02b407080d301a24a6430240ad815620cc06980d10d0e02b405b8cb5224e4a3493d40f796ae364a05bc0b7015a20cc055925919f205dc06980d100b21a1c3448903032e065417c8ac101ee259c893834b19e21b6c3ee86c7189202e2678c149029603d418a8c8a81ef2b044818197016e02b406986870d1233c407b82a7224e312662b9236854f33643878169242503de6788ac101a2034c05580ad1206065c17c8195016e0a9c419925919f205dc05f80590d0e02e436387dd0db61c0c3ad8c4901ee449c68180f5029a0c5491c4d039916325c207c40f248d03de6c8831501ed33c61a589029583034406980ab12064a344b349038156496448191d901a2034c05682f9045209fc15388df1a75240e8ec80ab054e02b448180b71066496467c817700b202e456088df0326333c0968c8695831b2c3d9878b0d8e1f743ad87030db633e40bb80d3017e1a1c560814b0292003c67883151b22368c89392471b2533c636587b30f161b1c3ee875b1a8e2a146638d4f082210ac29a85470a9235341fa848e958305dc05f80c50d0e059c5608c49191e3644669912702d2364c62a85d50096105421580a2991f1a1c3448c57862a2aca624cceb1b4645dc18a8243029a00341154ac1998e4a546a746cf8d9e02e2359c3150d122e92117cc9d0a2a325a05bc0ad0156034c06886870d66065c0ca82f9016e259c893928d158204b41174ac19946114464b4967832a312217cc2f904fa09fc6c8928d1b450be692c8d3f1a8e4a3491e40b7816e1acc0ca8197015a20cc055925919f205dc06980d100b21a1c05c86c70fba1b6c38182f9224e4a341a58967028e003407a82312332328a4b3c6b30696065c296831512ce334a1a5c0ab24b245cc66342f99926351c6c880f524a902de359819505f22b0405b822fa24233aa05bc0ab24b202b41a582a7106633e406980bf00b205a405b84512426315a05bc169016e05040a186890be245dc635840d080e090c12f8aa5045e34548d48705082f1f2c34c434b950a11446ab42f98d6606540cb80ab24b22b0417c923d19e10be635981951582050c0b380ad054e20cc055925919f205dc05f80c500b21a1c05c86c70fba1b6c381875b05f203dc893841719d60d2c66e840f0baa104c117842b0116090c0538c44882f050c0b38195054e20cc055925919f205a40968c3f23ee105a07bc16719b2)) (q (ReplayFast.packedGroup 6 0x2214dc0af0126001c05586890516348c1a04145815646aa0a0c0af012637840a092590d66353a0a0c0af0126378422880770306016414280b90d8e1f743818d2d0282353c2ea8315036208c20a0c0931a5a02bc6f0845100ee060c02c82850172145c0a08d6d028a18346ef41f98cd6439a0a2c081050a02e436487cb0df62fe4344917d048608fc0d5918d03ea165c2c992448283020436387dd0d2a1b143ed86bb012601dc02c8689050e497411e824118c6090c0d5803717ee023420481410025024e05780ab028a024c14d81f90662036c36182950a260022198c093015e051414d81f9062609fc0419283030a01dc02c868701721b143ed86bb099200246ae83310d850bf612382fc8993051414d833381560a2428941f9830a01dc18a858f051207e404186870b1e0354214836f06be0a2413e8225224e4a0c02c868d0d1202e426486c90d961b343e587b30f1a1d4c39c87b506661a5c135896f0dbe17e42e9829f1ac51b7e344868d158a17bc30e8ac88ba701642fc83c7053e0f746af458f8b1e02ac041806501b246e22c7c27d00ca0894343912701064a0c05580590d1a1a2405c86cb0f661ce438a83330d2e43d422c85d304d6109406b8ac912de11f414f8d5f15460f746b144c9a50609f402c80b90d8a1f6c35d8d7501061a1c36f8331848e116417ec4c917ed0a6e0498145015e163c14d82fd01b61b0c14581f885fb02bc0a280930b1e0a6c041868701aa10a41b7835f04e24a0c0c2807700b202e436487cb0ea6486c057831300b20cc468f92711b190a6e3439127044a0cb418a829b0c6e18fc2d9868905fa2b0c56285ef05622b2217ec6370c7e16cc17e8d348b1f0514055858f0a2607e22c7c093015e163c3438145224e26c45f5928300ee0614189827f00b202e436487cb0df649dc0038d1e97d7001c6c849b1828a1c56055851381061a1c289458f815e051404983150b1e1a2456286370d0e449c31f85b3158617bc56480ab0ba711648b9458f9a6a18dc34391270c7e16cc343912705fb0bf46e3451388b203c48b8842885fb1a2456185911bcd024e055868901260bf492c91a51a7d0bf60578093062605140419283030a01dc34382fd0a2603541388291050e10a41988d1f1aba0dbc2cc80e30e2a3632289c2fd028a1a1c04186891b650c4e1148da285fb024c69f8589015e355c68b8283028a020c34380d508520dbc2c74093828a020c0579283030a01dc02c868705fa0354138842906de024c92c8289027e350c69c803b07ba038c5f84093828a020c34382fd01aa10a401882710d12174c143823f012607e634b8da88127090c05786370d0e0514893863f0b66020c214836f084a144c941818500ee016434480b90d8a1f6c3578db70d2e024c5628ac30bde2b2423f852f1571024e03b805901721b143ed86bb01061a1c212842b02860c4c04989b118962fac2cc81f89b6f01646e392211b6d174e0578d570ba6036c1a542fd828a02bc941818500ee01643438dd105fa496409f923d017243d491d8d429ba3020c055868901b2036c1a58241004646e217ec0af065a1bc4343814501064a0c0c2807700b21a2405c86c50fb61aec17e85d31b6709040188d0388b210a25fbc0370121174e057928300ee061419686f100b202e436287db0d7618dc3438145224e18fc2d980830d1204fc68b85991586050c1a58459006e132404742fd810601dc34386891aae08f41208243006206e42138d15085610ec01c809118d5051628a814522a2145417e8d49028a09c406680af1ba62fdc2899283030a01dc05580590d120c5456285d31a060a246b380e301721b2c3d98739066a0bdc6d94d038a2a0bf46a48315028a09c40668185015634a40d88d0305f636ce095822e9a07016419a91d50e6d0bf60a28271015e1454941818500ee016414882871b26359c07180b90d961ecc39c82fd06660d2466e42fd815e4a0c03b8185028a09c402c8515050e359c07180c7246234a46e982911b262fdc289831303f216346e841f981721b243e586fb231a07e40da82fd21cd051628a80ab0d1205146d991211a921a2418a886710ca035c0788d029b6702bc28a8dd3028a352413f9283030a01dc02c8db30172038466e4db3815e14540a28d4901561a2489086cd0f1a1ed46e9827f25060c5422d8db91ba636cc30585f90b1637426d9c689158a18fc31b8ac90bde16a456143019ba618fc31b86891b65051605785151ba64a0c0c2807722ee0514180517781c6036c6b3925d18bd454690e8d929b6716cc9038ac2860301643448081246209046948023006206ac0dc82831a0e02e401c86c5231a1f6c2c38301240d051606780c9015e14546e99283030a01dc05580590d1248c41208d29005a06ac14180b90d921f2c37d81f5024a0d1411782fb1b2502be03b80ab00b21a1c0a280af1b66020c8938465158210a46df8d4f06de36bc01d83dd0d2e318c06d8c4904e20a3414b8d6d1a5a091c0d8822b00d6440634d87049893020c23286870852009462486049b6702bc0a2807700b237346d98271051a0a5c14c82931ada34b46cd8d4f01c606c40c191511b7e45dc2069100a2ef016405c918d0d8a161c3ed853f0d5e36bc9168ddea2a311348c685911bbd36ce22f80af1b9a051403b80ab0d12181430c8d6d1066377c6a78db304e6) (q (ReplayFast.packedGroup 6 0x18dc142863f078216cc004868703f6358a2fcc23f048645f20fdc009050a18dc31f83c10b661a1c8908285081e1bc40fd86370c7e0f042d980090d0e336403b80350bf237848cc8de683f70a1431b863f078216cc207807700b21bc405c86c70fba1d6c01a86890192035422e845922e6355c0fd859925010a1620782bf00ee0164142880310a202e436287db0d5e245c6c88d1f03621ed429f8d8d245a3672401c45f057e02ac40180af1a7d200e207828508be00d415f807700b209dc05c86c50fb61c348b78a851a2e377c1eb88030c1649d4663480380ee016405c86c70fba1d6c22f80090c0a17fc06087b509220044401440f830605e46694285850a0afc4288035001201dc02c86870d1202e436387dd0db61c0c2078d1f062a21740a6814b001a059c1158243048e091462591f919d9103e36487cb0df61b143ed870d08be01648e485870b2217fc30582a924fe3672142c3c1006a117c0568bf71a7e060c6ef83e31aa500d615f8035000e162401ac2bf001201dc02c8d5d030636f46ba828501721b1c3ee86db0e061d6c6a6803522e249642078d38a2e335d4004868d22a318743438ba90c7e18dc5d585ef0b562e8a6a6c2bf1aba060c6de800922a249646a64dbd857e117c00480ab0d0e1a240578dbc9a9b353469c40358d0e4712000c07700b202e436387dd0eb61b6c0048035000a000401b8411029245c4635842b02ce090c0545177847a34fa8b9c23d048645c603b8059001249fc8bf516f815602ba8a8c3c10c6e18fc2d986871a3633646ba4d4d80ee016415f885101721b1c3ee86db044a002405586870d12496c42c814d01e603d46a64ddf80ee016405c86c90f961bec36387dd0db61b143ed870d0d5e002468b8d3f1b4601ac2c38001000617fc0a681f50c160cbc1544dbda4b62aca6d3c687175535360938c80854f47ac1534d3b88b63642691c45f08b6371a43dc45b1a8d07ee00480771bc2353c0fd8bf51b990afe15f828901561a241a2887a97eb0d949234b578d0e1a24559487b90f60afc92c8d3b1aee245e0048c8e90f7082c15f44c981560a2c344834106a6333a212d1b301710afe15f80ab0516464215fc0090d0e0afc212844b15e648dc26491c2884b0afc0558687084a163c6cd4425857e03c400480ab0d0e06142128af3062613246c88067224e364c3aa80d7050e2d5a3aac68701022fd444a44c98626347c343863f0c6e0f046914425857e347c03b805908b2116c22f8d931b221bc418983650b3202e436487cb0ea60f1c1f18d9c857f002405586870992112c2a282be854f1a1c22580ab0a82002409e870f0106109434b90f50aa611e40ba8da7054e36f41f38916857f112c343887b2506378422a84510eaa0afa43dc44b15e513262cb800901561a1c344887b099203c45598899113a035c18a925e8993060c03b805910f62bcc37880b90d961ecc3c580090d0e1a242648c5700ce02ac6a68d4f01e236ca6a6c06703062bcc00480ab0d0e18fc31b889d0a6a03c406b82871a9a0f5c9434d4d80121a1c31b8b1707ea35348a084df175924960b489248993002405586870c7e18dc2d982bf19b21322579c28d15e521ee22f86f11bbe116c43d4ddf80121a1c31f8637078216cc6ef91219a6a480c5d14ddf80121a1c66c818300ee016405c84c980121a1c3448c57099137463a88db78fba1d6a6d9c081050e035a6d7c08308490afe343863f0c6e1a246e385b317462acc5d488990bde0c545d58d47050e0afa6d1c05901721b143ed86af00d6000c8c642bf8d12020411e82bf01ad2d5e5ab8d3e90f7035406480090d0e18fc31b86891b8e16cc5598ba917460c542f78d4710f62eaa6b1cd1f19b20c4a6a1cd170536312a691c5b319b316645d14bf998aa0a6c69f4589853216225fbc63f0c6e09c49084beb8d0e2b260418428957f45bc06b4aa585f626c62ea8a3692d3019414480d69213331c14d8c448dbf18fc31b86de92070a5c946485f865a1a246b18cd906b220ce1a48a9e8e2b1c542a247b580b22a9238ac46708d6371a36fc28d24211b0e041868708c610a41b780ab0a821094202832d027a2a146a1845507ba355c34b8c4908f2313c0ba828d198e0d640b48d39069224222fcc0ab102900262cb80088ba706ac8c6433380b20cca2cbc0ab0b271a1c2c7c45d0a89132636487cb0df6355c04092311a6a0cb437880ab00b21a249498287035a09040fa8023005a0bec0928ca2850705140568d46828b0f0422680ad1a91050613b82811a3502be149883281271a1c055846b0a89002634380af012605048938dbf028a0a0c0fd8d9b001205e467240099bc2002413f845500ee01640d883338b3246320fdc28300ee060c18a81fa8507036c48141fb9bc209fc34391271b7e1154041805901721b143ed86bb03f635b434b845905fa318a0fdc687224e37846df845504fe016405c86c90f961bec1998de104fe36fc05580590c7e18dc3448d2d0b6606c42cc81fb10be0bec0958c9c828b02bc0498de10d0e05048938dbf08aa020c03b8d4f246234b414185990b1e05146cd81830991163e0498d4f0282038c6e882871ad913262648687224e46b46df44c98d0e449c6df83dd21ea36ba0a0c0930282038467244098b162afa198c599157d0a6e143925c8283024c6e681410536366a004cd2d12d2) (ReplayFast.packedGroup 6 0x14546c140af8a2a0522055c22b001a06c40a68d290a2a34b2005c0d506890006000921d0d1202ac1a2800080130a2c1a24001800200249118cb0801302bc00480650d0e449c041800101561a24005812b1969002e343808301561a24005812b000202ac3438c6f08b2132c2a28cb8801702ac22c8beb005e049a004c687015e0004055800b0e9e0022005c687015e449c041800101561a2407b8333015e1a1c04180ab0d12002c095c165005e340a005c141025610140008059197e32b465491fd08aa038c22c8beb06de32cc1ee8da30d42002c0fb412b8d0e449c00080ab00b211945608beb005e0dbc8b38cb3195a32d46548cab00760f74071806b0d5e1f6c37b81fb239102be057812b24b217c4264412b866602bc09586f10be200040558cbf099232b465b8cb5195201ec228840f23d60022207c0e30102000436c80590d1202e436487cb0df6103c63782fb084a07d42f781ab0bf1103e07c80ab00ce049a095c0af025649642cb84c9230e000436c858905fe2f6c2ea896685ff103c65142f59ace34e42ea8d7482570ccc05786f10be20f043878001197e32dc65484290b3201ec0008cad01c60bfc65e40af800202ac343868908be10540578903025632d2057c33308be17c40a0800101561a1c65b8ca90a8a000405580af195606c436c85d700f632b40718bed00b21a1c3448009197247048c680b90f6a1b242ff87cb0c161bec8be9183044e19a417a8ab30a22439a20ac0ab0d0e1a24095845f066600046568cb704ee01ec20a82970c12161c65e8dc3085305f465244158666000465680ab0d0e15140008ca900f609dc0048cb9233232f21afc851098e34e2199c00101561a1c3448333025632c2199c00f01560ccc92c8289249a1052199c333000202ac343868906be144c0419127085232d401781648a270d7c00783330156493428945f18d0e1a2403f80ab2449144e00080ab0d1232d4264806701020a1c11e82b701ad0d7e19980ab0d0e151431b800f0c7e0f042d986f10666000405580590d0e00242898405010610a4017835f06de459c6598cbf23fa0f7422a83c7117e1d4c3e586c90172036c34b8c408a27003c19980ab249a144a2c4d27d1b99144e31b863f078216cc00080ab197e32a426480f10b32020414388bd01ad132600092608667000436c80ab01aa0ccc92c84c91a4621ec2ea851308b636e2264c0d5019e003c92c84150d0e1a2406480ab02ca00b4101863f0c6e0f042d4441580021b640558cbf0a264862199c00108ba032405586870d120ccc912845b19690cce06a80ab0a260004004800f0de2032405586870d12489419942bf8c6e18fc1e085b3067e0afa199c44b01aa032400086d90d1232fc6548cb7243201ec14d8241188206ac06d8332881f175463e433f9aae166468b42bf9a2e31f4153c2fb151507ee2c88cbc825701fc91240f7a44a32d206cc69d0d5d003e22f8af28013061c0c58c9d230e32e2000c0ab00020364004800f1b5201f4003829908be2afa007c0090002038426440098256002400080db001e1a1c0fd8c5506261a5c07b41fb8d121a1c0048c570257002400080e3001e1a1c0958da91aea34e403e92311a3607ec8e68ba283f70004071812b001e36a403e8d3924620cfa095c00101b60384484400f88be2bcc00080e3015603646d4807d0d121a1c004800f1aba0c5442c80d7052e346c518812b24d9000615f8001000e1624000409386922a6a000c001089602ac3438093239e15146cd4093922e024a0a4d27f2541024e000844b0156024c941814908aa114415381fa85fb0d2495041fb8d0e433a0a4c0ab0d0e37842a0855319d604cc6ed4145a38e35d2049c001057e02ac01a8d3f028a2a1422780931a9d051622981450d86353a01ac44b015d003e0578d3880030afc00080070b12000601a82bf001201dc02c8687081e000492c84c701721b1c3ee86db0e061d6c0fd85f105fa323c1898d91224e364c3aa85d5248e105400780110856052411681670486091c62a80eb014d0bf62f881fb081e01dc02c8035057e000492c84c701721b1c3ee875b0d8a1f6c35d80090d0e20041898bf51b26020c34b845905fa3152400c9170be307ec01a82bf0002496400486870d1a355c30e8d53050b18345d541fb881e01dc02c8035057e000492c84c701721b1c3ee87030db60a5c0fd828508be182448185871b220bfc6ce4285852e0194004807701561a1c344831510ba0534006822b048e117c624860901ae20042c380eb18ce240c6e18c5a83f70a5c92c845f0c12240c2c38d4705fe354a000c40f001201dc02c8687050a1bc405c86c70d921f743e5875b0df607ec00089171b22347c18991271b264724923858706c614fc6c6400183f6103c03b8059050a1bc405c86c50fb61abc0008d911a76019c19f853f1b1a00ec6b14001850a0afc004868d0002454469a400183f6103c03b8059050a1bc401a82bf00121a1c3468d4d0102200c5fb80cd01aa161c0008ba90bde18745d54001806a01dc02c80b90d8a1f6c35785f11b8e00046b1c06b07ae0f4a6a6c035057e00243438359233a331a5fbc08101721b143ed870d0d1246340d5927f047e2d5e12182a29007020401a868922e507ee207807700b20a1437880b90d921f2c37d81fb10060c5468f92770625200e0048b5683f7))))) (q (q (q (ReplayFast.packedGroup 6 0xd9e6f0851505f908c60008687180e43f48ce40af86b205d4057834910ee08c2057c359015e3392118c34906ce11440d1823118c50d9e3438de118d614540b4890a867f0d643438d1b1996051402e81a30b1e35b2198c05d03ed0bd6040868d0d12467c11e41a38282060c03b86870a2a2b740d381a30a6a02e4688878a846305a448a422b80021a2461d8c13180e175418a883283e71a2417a925b158902ae09280ab01020a4c3448241035600c4011863f0c6e07cc0698609046208ac0008c0f180e482402e83490d3d08c60188023000218fc31b8c17045743cc2d741f38d1a02041498689047a09040dc826f0046090c01a8141030601dc11581f30002303c603920900ba0d248bf422b8002305c0f9c0e7241502ae0928415015634a46a481b100ba359c66e834901ca1a7a055c41501a6034430480bf0196049431f863706b202ac0ca81f304560c548f880010d12303c60b8c0718020d2417d8a2e8457065419841f3824a0d6420a80d301a2182405581950292161c0a0818300ee1a34344826b02ea0cc418a833f03e633146788c4a83e701748e481b100ba1bf437d878d0f961b3438282310456103412381f301710cfe3448d1b199649b42048c528663050469c8d17198e31f402e834901ca0bec1b3412b8d1a09ac0008c130662305a055c12506b2024c1178429062a02ac19f8d2d0a2a04aa214c0ab1a2d10560928415082f352418a8d6706b233741a486891541105622f81250282060c03b80010d0e1a241ac8415181e345c68d8cc500c203bc18a834901ca215454f8a9b0816103428a8a99017234b436285410fb6151c23c86e9035205a4625804b00e1105622f86870a8a02aa198c0010d12301c6788bfc86031b2c05c40ab80ba04941ac8141030601dc3448093045e0c0418a833f02561454672834901ca2a7c20680b90d8e1f7436d87030156091468682151b0504ae02183590c5e1a1c31f868d0d1204ac54d834921ee08542c18cd519820cc4674433f808618bc343863f0d1a1a246b68515025643dc10a8d5f0b0633d46b883318ae22aba180c08506b234e4663834b05f908be346868904d605d4117831506020cc428a8ce519e2318a198c6870d122a6c4b58349048e3112180c6870d12332c6298d6d02d21454482422f8d0e34e46278cc71a9e05a41a485151215024e00086870d12304c60b8c0721fa0c54049412b86aa0522092c689024a031406880bf01a605dc0958cb1196e32a403d805d0502003c9308cbf19c20a6c11e8451194e3104121803d045e059406e8ca4845f0004601842b085a32cc1fe82b9092104ae180812b000230ac10b8d7e8257003c378822f024a0344062863f0c6e1a24198812b19c20a6c120817500620cfc03b80010d0e303c6008c3b180e302c5fe805d05f6114401e816901ba23fc8f3840b11f104ae09286370662003c11780d3019618fc09583f7250d10260b488f2867f16ac87c4331801e08bc092819506620fdc06980cb0c7e18dc9434331800243f46198c07191e304c14d8175124a2ff2117c22f06030004207422f824a08bc06986df1ba6481c31b863f0b661a1c1808ba3062a050c6a4893d053605d2117c12501a61b7c37886370c7e16cc38791d300ee05dc06880c50d120cfc20a822f044a338414d823d048205d412181ab066210246938c7b198a350c676836501ea05a401e80dd0026105c046440985f6324c6398c3f0b3203748c64331866248148ff83318d0e1a2451a8a6d028623f2117c6370c7e16cc344822f0662349c68b8d31062a175420444158c6e18fc2d986870d1234d46518dc705f6379c2c88a3514da498c0a1829b02ea23f219fc12501a61b7c0ca8429042e0d5c07b814886630bec198831518f908be344833f027f0c544d8412b8002304c18a8414824b0494000812a824b1a2409f8081050e09040118425027e08941178bf919c233f401e8d1f00ba003c91b8d9300ee1bc43448081050e09040d58d9106ca049464580f50302004c34a87dd0d8e02e406e8cd2845f1a2409f8081050e09040118425045d13262c68bde884b03c422d80d6845f1a2409f8081050e090401184c7045d0a9e24f90ea845f18dc092800f0c7e16cc1178d29192e374c90382a6845f1a2409f8081050e08f40078125099208bc21244c98c6e18fc2d98687099234d46938d2d1a6214542c58a6c89931a1c2648a6d23fe259c6e344c98a2a37848ff8a8a898f03c422e80d6824b1a2409f8081050e049412044298c6e18fc2d980010d0e303c61d8c2721fa3362212c2b50291105e20b86be824b00b4011812482cb4794048413f800246040079261027e05942078689062a10946948c9705f628f2212c31507821a1c34484250852131c55882ff0baa0bec69a44c7878210943438545045d10a62338c8f045f145411782fb1a59109618a86870d1228c451b85150baa1c546f0416580020594207c40f183d059631b800f0c7e16cc09f926123021a2418a81651a52325c6e9920705f628d20b2c13f001e49842c9816486631a2417d8c9319460bfc198441580021a246078c01154a30ea09fc00f24c246043438d3f1a2e31f417d833f0782458c343813f14e10cfe31f86371a8e16cc19f8a8a881f085c6bb4333855e035a0fdc2b101ad059618a8689174a378428a8c8e8257300c10b8cae81ef) (ReplayFast.packedGroup 6 0x2ea405580b90db102ae04988df195e024c1458689068a034c19e86870c7e18dc05c82c30c0a02aa05cc09305161a241a2819711be03da057c73b0ec502ae2d58229015e369a049c0b91afe02e46bb8093015602e40a2807b027a1b641aa8149081a04ac92c820906be08c41af8d5b199e061c02d80e50692265c8bf423180f6461c6398c81050a0d2414d412b812604f48c380b90db202ac1aa81450256024c346921f015a11220a0c07501be092c01e808c8173024c05580b9000230ac1078d29042a341c0d68d930282461c64b805b05f607d437b87db0e1a359c09e86d90d120d6466e80e5069228bc1518227048648bc6a440b98462083c10a9187016e01ec09e80b912ea347c6698d5d1b3a33f40bd827501ca06b407d916701a2034c0c88d9b239e46342c3858d0c120c4a05cc359230e02dc03d813d0db205040a4840d08160a140c3924d01a20a0c6658cc505f64a2c37e878d0d9a02e406f92848507061c0a09187016e487c14182f5057e0d2449d917e857f314c67a8d39049200f40b24285a30e31cc6408c7702fa03941a4917f048609149178c7c846301ec09e86d9230e000460f8c17180209dc02d818706b248246038285069248bc121823122fd0a6e92c805f10da324c09282fe850b000460b8c07069200046098c170d1a487c5fe826b048e25e2055c0010156082c1068c1a847b00bc1de422f80fe0644263422b8d12492a0a2c001183502ae000840f0126190c03f862f0d1202ac0768045042e084c1798145050e090401681f6825704ac0a441458126003c0a241f780c218bc3208071015a046c20084be828b02ac10b80ed008a018409e86d9230e01c41fb8d7f028a17546c541f381f600ca0a2c2bf1a8d04ae2058c8714ba0bec68e40b780b6017463d40ab827a1b648c380010d0e303c6158c0718020174140807b02fa0bec0078c3b08a21754609922f19c20a6c1218c0b17fa037401e8165081629c2049c0010156024c601820f195d024e04980ab0002307c1078d76812705141ac80ab24b21a240498d6719ba35241a488e6812705141ac80ab24b21a343448093016e04ac104826903e61acc6758d15048a17d2095c18306b249641af8cf90d1a34e46ab8cc708a203941a482090c3a354c306886f06d102de055814506b2024c0c1925906be33e43468297024a117c302860b016e04ac18a8045041e08240a48269045e08f411581f70506332c06f8c448507039406e8c52847b1134206885e845f017c6be422b81de1a1c03e80a508fe14ea0fbc0b90d8a1f6c35d81f7199633d46298169007a092404641f7927645f2095cd39198e0a0c6a380e500be48d205bc29708be1814077835924b20194344822f010a01f406b8199029214541a580b719ca0c541a48a9f08162a6423d91de8127496400086870d12304c60b8c07012604ac18a822b06920a5c2358125153e2a6c3028c2708162a6461b847b088a2a5c1ed8c22828b02ac00081f7015600040a2800f015608340008c3b000249643598c1283ef083460f4145841a30aa092c469120502ae0558ca900ba32dc03d81251962050465686d90d120d64652817d069203940a281f724c232fc040845101721b143ed870d22fe49d412185ef0ba608fa0fbccb119521b640fb8231881a0bf20fbc07b047a03940be805d2469051609280ab196232a40a08cad194a039465b807b02fa017465c91c101721b143ed870d24ea182c0a28cbf0c1a32f20a2c05d08be18142ff82930b0e49ca056c04921ed02ae05581251b2602b41898d5d1a3e18fc31b868d0c3a16ac0a28d9c815b35dc6ae8cd301ca347c13a805d0002307c34480ad08d6085467e81ad0462182c40a80c501a218242c381f70dee1f6c38682a5048609148bb423188d61a1c118423d88d61a1c30582318c0a03442a240ad99a605e40008c1f00c201dc3448d9b089e03bc1188081052602b412083f7003601c2118c001183e117c6ae80e500ba09d405c86c90f961bec69f8231042a0da2118c27500ba182c2ff85872391068e28b90e6828b1834264413f8496037c8bf40af8bde2e8a055c0ab024a05041ac8231015e34a46b38cdd00ba0d24072833f1b9a06540d18c96815f08c406880c5024a0d640558689015e14b40ca8149027e08f417a8285198a31cc17d8a4915d2102c0a242858486052428b8141030601dc142834901ca46dc20683f30ba20d9c5f78c7b05ee29221f9cd3506cf01748bf42858292145c3448d1b17e649b45248ae921d6051651e81490286240404f8a5c827f0d640a0868903e605146628cc719d631cc17d813e828b05240c18077069203948db840d05fe016c05c86cb0f661ce40a285d51a2e068e17d8a48828b060c69a8d5705f64a7a057c12506b202ac0578d1b199605146b6805d034508c60928359015605040c180770d0e0a146948d6719ba01741a480e5082e0cfc6e68545089608c219fc0011856018466e818300ee1a1c344928301722b7455086c502861f6c48a86e9008a05d40d480e70a92442c6e54285824a02ac343833f0b1e02ba118c05d01021a2406a823d048645fa057c12506b202ac34380af04620a141a483671a6a0fcc696851510d2068a142c6870d1a33ac67285150c3a0a14674436781ce010c1ac836700ba11441ac81a3069201848f7863f0c6e16cc6df859915e1)) (q (ReplayFast.packedGroup 6 0x314e028811a8827169410141818baa104a0a3c18101ea051a625c0810522035a624c5f90d61311612382a4988306bc124924e829309cc1518149249d08b613981af048a08b261fc4550b160f1a080c18d0202049a11cc31f047130ee19682250645098e1318c3781d20292619c2c70e8130be23590fe985715642ba4c27893613542584c23856a0d7260fc30d2209306e0ef82f2823f03ec0ae4119823e006408c4c178dc21e42609c4bf181f19142be4c0b8f021e440d3854c980f12843954c0385220d0a600c53708452ff625084be8dcf1b9c0b74bf98ca62fde35284b0877f194c352912e876b0ed400e83be97eb18fc3484bf381d602925f7c36f076d2fb68a086390afd2f6e37b82e6974b191c2c1474f8e9e10ca579c2d906512ba6161861c957f1a0c559c6d90bb92ac61d68582955f450c3984aa58f22152a550c1570a492a7e2b28032953701dc03d88f3093a1e0c8a184b095330b0c1ae4a858f9e19da536c7d10962188433b4a378aca158c0194a358e9e10c2518c4a10a4528be921834e9363185c34849978fa2435a4bac1e705e525ae1d384be92cf1964348493b8dce1a2a492c7df059e26ec18d49178fc219ca485c2cf063524261498905837208ea481c07b00f223e232fc4df0c9e197c47fc7e10ced23f615a835491f3156c2ee48f3893a1472473c291063e48ca46fc07b08a21c020c4c04f0145061e0c3818111bd061e0c38eef03123e2a0c3c1870306062c77948df830a060c7a9487b86ca0f8c06cc3c701b201aa43bc03b01c60fa4035486f8086028a436c28d0c3221a622f860290bf17a4224451f8a3e041242cc0c3018218120dec64b037a00cc2b181f090ab03542484851807201aa419c45d0a85203e2cd85a10c95200e32d869090030a2c16447ed86f20ddc32540b9817241623f5c45d080212523bec2630ef91fa631c91588fcf0fe403847e380c6064c06b47dd8ab215da3edc0d5091d1f4e30d86908f97178434847c98672035a263c28b032e131a3e3c1970f7d1f1608b811f01fa0bca17ec19300c60bf23cec46b0f391f0623380f68f7f0a6488447b788ce0f4a3dac36d08ce0f323d9c2cf062d1ec622d87a88f57116c1e647a986da0f323d3c57b0d211e9601883b88f3f195c348479d8532181a3cbc02d03e11e5638e82e68f1b06f40f8478b8cba195c18747878c821c623bec44701491dee88b85768ee70e942f28769a26615f23b3c36d077118ae355862a8ec703ac22280a48eb70db41dd42f7848e09cc03c874d00060bda3acd10100d50dc61b983710c95099613286908e0b074437a87048eab037c01e824b0e991d4e217874f8dbe1a4a17bc27305ed1d3603a91be827f01d409f416580ea05923a5c05d23191a7e02e869e83ef01140fb46a180be1a823a4c07924a11d1e13b92748e7701ec5fa47398cae4432399c6892255109603384248e5309ec8fa4723800243f2342c6570d0901ae02c806a8aef19442bb414780ee051a0fac05d03e9024603a8090845b01e4116414d80ee05321e3c05f078d023603a808c882701ec209414b80ee052a208c07b0821023e03a808e85d3195417442eb8caa0baa25ac653096912ce32984b28963194c25846758c9e19d233cc64f0cf112be32984ae8af319442bc45738ca215ca2bac6510ae91c563e987c48e1f1f4c3bd470b8fa61ca2369c7d30da51c263e9879c8dc31f8c37040138f96004a381c7cb0f491bd63e586f48e031f6c8c546fd8e921d1a37dc7490e651bde3a487228de71d2438546e78e921b9a36bc7490dad1bc63cb87948ddb1e5c3c346e98f2e1df2372c7970ee51b7e3cb87688db71e5c37246d98f7e1ec2366c7bf0ecd1b2e3df87588d931efc3cf46418fda19021b5c7ed06d51b1e3f687aa8d8b1cec3db46c38e761ea2359c78d0f4d1a663d986ec8bf31f742fc46978fba1d3234ac7dd0de51a2e3f5868a8d271fa434546838fce1a2a315c7c90c551a063e3862a8c831f04315436b8e960daa009c699002517e634a80128beb195440745f1a43a46422ebc66d0cf9174e04091388ba302048984239810208e22cbc6570d0510860418420815301f405440a580fa02922bfc6590afd108e0418422884f020c213420380ca080a120c081048108ee040823a847f020411f43258d120c92292c6870a49149e34385268a531a1c29445238d0e148a1e7c067079d01c60308070814701f405140a180fa0282053c07d014d049e03181268afb19642be45858cb216122c0c6590b01160e32c8582897f196c25f42f38cba0bca2c9c6570d010cae344832a864f1a2419343238d120c8a082c07f0209057e03f815e82bb01fc0ae416380fe058a295c6870a550f4603383d087a7019c1e940ab880a02aa115c0810455162600086928a6b19b48a045178cba4472289c3752225144603290c88993000461d4429800230ca20bc001185d10560008c2a881f0004613440d8002308a204c001182d0fce0008c1287ab000460743698002302a1b3c001180d0d7e0008c00869700045fe433f8002300a189c001183d0bfe0008c3685fb0a6490542f78e0208b217ac5e50d210afe07c812980c604a214dc2510e3e0a163df87088507111c34842318bd209a2114c27701ca0d241514149a37a1c0a095d0e9218d03de03383d48173402417d8f428157024c93586870156) (q (ReplayFast.packedGroup 6 0x42de2f18690a04b06d40338061204a42dc864ce931d120f6c75150b7a04a409e0338061204e3a141f28e96a0cf0cec73c502780c20f641ef8e8ca04b06d4446881507ae110c6ed8690902b033c06588149bb7009400a865b0cb20eea446c06700c23a8474a83df1d4d06d60da83d700ce01840128015111a154c2148e951d4e0f6c6ed8e8a9f9712f48678e69897a39a2446c1b51f962232804c43909213f2e1ee83e900ce154c85a488d911a06d23ecc7d90be939a60128015077617941db4ddb897a0eec1db85e5219d223600083d7004a005444684bd07760edc450c65905e9223603185531eb604b47e541b5a04e06d229ece7307b639a20dac1b50a7a0f8c864453d819e032c2a18de6836b376c42188a100ce01840da853d111a13bc8128e932142227e1f490b28a7b409c0da80cf0196019c80490b10a7a12fa0dacddb108622841eb81b5111a13bc2819066836b376c42188a1036a019c25e83ad113e171480490b28c47188c17450099bb6210c27188a0836b0f5c06780bd091d06ce0da81b30c81376e2a384dd216e0f5c80488430a160f5c0308c2d1bb543a62b0857ea19f008400a8cc5023542de85b90272192137483350c987c237ac85f50b787ae210c1f583e30a16419e06780cb00ce150c85845b18e360baa2d6c5b10c7216b282cc12d1f91409e1eb90268a7b128429e50279086142a812c3d71086140a811c025002a17842ef83b89ba33744208501d819e009406c5009819e032c03086870a8210a27dcc811104a07344564fa18f9e1c6c1734f8b839a15e206cc5e10845000e008800301b13e0e1668d6c9e47177c2be4395872a1a5c3584f018bce1a42779c12d1fa13bbe94e82a4908737ac4214e4b80ca018c0308e4b1e4204b47cf4deb819e032c2a14843908637ac0318f731bce04b47ed4deb908637ac6f3806302663c026f5c8430262379e033806300c23a8470784c51d293786737812f1c05210e06780cb0a86018421488430cae376e6ed86909bbf04b47dc4ddb819e02f424a85e1091d210e27f8de71bbe032c06785431bc2019c03280611abe210c6ed86190441210e06580cf0a86018c6ae88429bbf032c06785431bbe01842148657017a019c0318deb1c1e3de47b283fb09263d6c01d8f0101c221ec7b68e4d88721a426f5c123109d379e01080150616046a6f0c06500c601847268f23025a3e826efc0cf019a019c03285870c0e376c812901d0b16409a6edcddb216a163485b4ddb8b2216648614dc79b8e44d26e9c06700c601847a08e6b025a3ed25d2c5e703d62e941794dcd80ce01946e5c5610b5d371e3bb878e8edf126c613913f22691a863508330869f1dbc1a74dc38c8a19240e44dbf897e046a6dec04301ce01c2394c0c301821822210c36f08411b1628a814c8bef0df43254255851209540df823a854301ec2ea81b10e960cc439486ff05421b142fb4db9876601442c14da988ca0df42114da78db21e126d1c6c70e31367634486909b3719843394d9389fe1caa6c6c38d19fb156c2b946218c42188c67e4d8b871617142b94d8382ea012c0524d7f8ac215f25f7c57f0afa01545f74d7d81161a0c36684349aef17bc2af85d887570e6c1d58032847b006411e4d75a0ce39d41ee906c9a3b195468e47bb8e121eea6b8c55b0aea2f6e5ed87a294db29b43f84d0d80fa02042f381eb04d929b603e8081056a22760ef8266912714b42a747f18fe2219a3fcc52f1ab91fc63f8881719d233ac65c88930ff2089c04081231e51224e6748893028629b4040807f1f05224e6b8889d010601fc2938529112614b424c8d0c9ae333b444e4d6d8cd2157c8734d67868a0d526b1c08300fe149a6afc66d22b135760918f46908f456c2a6483f8d4a309a3f8cce9107e33ac3f88143108e1ffa41fcceb004e005c41f8ced022d211e040807f108e3e0a6adc6811aaf1b942574d538bbe1a426a6c40b218d351e0a1851a9a87137c86a4d3f8fbe1dfc28d4d3b8c9e34e68a387cf1a6b198c33b4cad8cee32b43e74d3185d21f6637b87d90ced34b627d84be9a531b2438f4d2783c6099a670c07d01020af46704d23859a0ba2674cceb19d1211e11388469a3f1b9c3454d1d8e3a489a68dc55b0ae929b611388c88fc3193c27586930fca1b9453644f78fc213da68bc4ed096312742584ced810601fc6764d158cd64512688c49b09b612c2686c66b0246136c683c4cf227e12c2681c655222933f62588cf985d233d637b877499e30cb41ac4ced894214a2675c07d00fe05d2674c027002e0c1c08a4ce5893e436a670c5e304d51ef63de868299bb1a0c364857299b3214c197887c99ab00dc43dc44d10f5334e35685da999f1a0c353861299971cbc3934cc784260d72662c65d0d2133061679114997b0cbc8a54cb9804e03140934cb38d4e1a0a658c6a5095d245e3278916995f013c0524cad8caa451a18bc2270fbe26ec18b4ca7838a071c3254ca58c96071c1944ca38f021e442a64c9781e2124a649c0df01ca37aa647c04b01d209540524c87831e0c7c0ae4c81887a1a42023c04700e12c9e2e285c1164d2c862dd85bf0b6e2c8263dd0c1204616648594c778b8215e433ad0e30ce931ce2ad857698df312c06b807f065131ae3278c678fc24352631c29f21e1316e35387d4945f28bc86a4c57a2861eba62ac245249d) (ReplayFast.packedGroup 6 0x1dac2574d1f98660d422eec5dd0106107404f918d1b661494254919704de06e40288d1ea32f0a1c12091918036046a6d9d18d083610740aa8151013e46446d9826ea323020c8c84db3a32e0adc6d951998b8243928cbc023019a09028c8c1b923210aee15d826ea323078468f518d813e055c0ba518b802a046a876d0ed0a49460e2f78b8c9a73137c69c51739956287286fc38d225d17762ee90df0a49452e15a826e9bb7194c34986e51a21347e12080cd006532fe0dc857e958b14943198ab78d0e1a4255ac4d91a71282e6558bd4924b2a3c27588c7859a376c86a45dd941617744638687080a089409e86910cb2195455a8cab0caa249455e4ab58caa249456248c78bba106c3438225010610143488ab50cb219548b988c68c9b193c32989fe8bbb101411286870d222adc32c864d027a177255bc41b010620b455ac4811a3d282e65f86872296259c2028225027a282c55a8655124a2ada55ac6551956249455a517d807e20628bdc71d05d545de0f18584a2e732ac4585171871a31ca8b7c1e304dd1fce01f87f290ff00fc43f4cbfa296457409e8225197e280260bc2930c3905ae0d08551182e05aa8b1c1bf051e09028aec653107d456e1fa85aca2a3067c0b5514b8876106c20e808302b608d48a58d1f006603c40f0826ea297005408e4a0b941632d45074d1f8466056406b4cbf8caa24945564cb793f627f465ac6511957156c55f49d58ca6347a2eec7df13761b1c51385dd0c4e156c18d89d49953451c3e78c93a1aa274a44fc1a11c89205620786908e9b037c3a642f781be0bda0fbc0ef03ed1efe03e87be812300f4048416580ba0592362c815113d06160c286c4964f16dc593474984fa1d223a3c0e50e8d1cee226873a8c030644300474583221d12615c0e319252b062da8c2a88270a5c209477d81d61df2444c0770d0e01ec65b9127196a01e4655925919522b0465f863f0c6e2222813c6870d12058c017816101a62b240c78092881f032c0308067081e1a1c06790270a8a10a28a2c2d90645147e0c8851ea27f22cc89880a4a27301340f8513180360074895c23b01aa108a890c1570a4d447622c8422a1c3055c485c5250c920ca2481c07700f2242a459c0c1018608ec0188422911316642d988be910b1b8c174425184a220ba354cd110d52435a406c663122d1ab60ab90f684a3094432a807b00ea28d2128c2510bca2222127d0e1049d0946459865504a21ab42f4888484a301e403a81cd04a21bcc32a868a8d5b1954356880c910b2214356c6ad1205445e336867ea22b13fc25f91138c764502047c0db011e494c0354c5b8c8e16ba33cc61518b619e2886c0e30005442e16c83248d4303ac053400380061a82838c46b032e150281bd07120fa175481b5109871e31ca5e3c5c30b7a171c5e350f9965617bc5984b298652094c3994b218b6a170c2e08b28963b2c8c5908b1c8f7f018407387be90df039c43748e391b6238c1c788dca1ef128429250cf8322047a852c5690065428619483448ba306fc2e8460188c614842a041b7836e080a2ffc5ff01aa18025bcc4db09c2139c5bc5059859a439a812c3df1c21408e24e84ae9d0b14945644e45a2b615423a2c52102bd14f632d84178cae140a17fc3510aa21bc43a242a18d76023a0dac29f06a105fe1f48da482cb01e40d885f8807f105c17f806700c200fc71580611c5201841ed8e2e807f105c17f806700c200fc29e8e6a807f391420b82ff036a019c030902520463a1474b806700c2103c1eb803f1be64164348403f80c2019c207817f07ae037401f8691019a019c030802302ca186c2f18617203a398411d8e991d2209d472a84570b1a0a820b2c0cf019a02f4033806100ae008c248842b0bd210e411d8e911caa113c13d8165048e092473082111c71416606780bd088e433c248502780c60184265835ea04b008400a865d0cb6046a811c1b505fe105c265806300c2381c1ed8e109c8b105c17f806700ca01847238e4507b6393a7abc12d1e81105e7ab83e9082e408a048c24b01213d5e03382ff082e018c82c8f569f97177c6bf47d58faa19e2734c12d1eb9105e1f183dd036a0bfc03184cb1eb90bfe20b82ff07ae00940108015097a39a41dd811b05e215fc31f8fca9d13089c865441787ae01840a28fcb05ff0f5c17f8001082e0f741f183e121f2409220bc2ff00ce018c20b8f6307d63d9a20bc2ff036a130c20b4ddba2ba0ba220bc00107ae019c6dd8691111a227a17fc06700c20bfc7498c2d082e0f5c75183db21423a2217fc3d700c2409c6ed888d214a0f7c17f8690a14b0f5c8138ddb00ce01842078690a1470f7c1f28e84a1432234348489f913e42841f590a2913f0f9c44f4ef3902a36ec1f38da4902b0f741f183e1214906d640a8ef3036a43da880c12d1ee943f613d8c408af334a42bc50f787ae0f741f090f721f3376c6d550f787c20f8c1ee800107ae4096348888d21493bce0da881500ce018c8128ef31ec543ce13d91eca04b20541f5902380ce3f540318067025a3d9a446c0cf017a110c811849090e3232c14f8870902b06d4446806700c60184812881521e60f7c704812f1c5543ce40a806700c23a5c0318061098a38421ecce9707b23a3240ac0bd07ae033c248881500c230b40338e9307ae1a44751902307b63a22867c01517e6)))) (q (q (ReplayFast.packedGroup 6 0x101446a8bef0e0a022247dccf9096902260de85df0bc617845058a350112194c3f282c71a4623ea51acbef11aa022c329840514692fbe04488d5037a17842ef922c896712cc639494f97de1e824a4c653243d23560de88d512920e3c32986a4929317842f1898691ab177c2f189aa811306f4202808912921c1446a49498bc227d246ac5df143902260de85e30bc2282c0de85e3080a0c442ef85e111aa253c04489489417254487048f78ab219849144621859a19a4320427fa39223da0decd9b0c42020c505827f196e11ec43f8659083a1a2454f84370afa1914323863903d206f254fc5850afe0ec454f4d9b941609fc3108d9a96e7137c5b950ed9a520baa6cdca011722264c5c28655039a47fc6cd919d172d366e2e2847b162132c60d38e4493b7055c29286450c921ccc2c1843f02e9247632387329233194c9084621a36609fc23f862091b3194c65846218c42276c13f8a0b11b224746cd920f1231366e48e8653080a366c8e390e09b37247420d919d0ca6020c20287fb12263674319918f0a4a17b46cd491da41e467449a48d98c421a2446c91c2923323b44728941039a24741c6847b1231236631089db04fe282c202923521da2362475ca792256268246cc40511d623640e6865322f5236632988e10d261b9446c838d09d212d2475c65311d6463c34585ed0dfa187414e81a706a148d634490d58f3e2f527d0c1cd13db3e8486a48d988f62362310c62113d943b687082251969188626c862093db276c34488f102ae43b24edca0b04fe276c32989ed0fca0b1c89892319a4625924f6c6530fca0b1c6918a8293b7289c20289ed13b6287286fc6890f3e28b260bc2930645276e329841b0d12020c2028c171956463c3f282250bda450c23d89db0f3e242c4128d9b82b20acc30e49dba1be276a60bc6530fca1f44384847b129626fc60b90d494b3296460bc4eb08fe284a52ccd9b21aa272a4f6c9ed14391b5e09187750dae04d24f6c653231e11fc4f649fb8c920caa4f6c6530d161bf42f6861d053a0d440d08a1283f70b140fd494b8b8a363249cc1cd0ab20b345ed857691b714048a0427f982e438413f892313de09fc50584051272195446d4939929627b44fd808b0ca228d246dc6930dbe2d0c218899284ff305c8708a0b04fe23c446d891b11ca238c4f7893291c707341c788e31282247632986930fca1b9438485770c4a1564257893909a614d2471c6530d261f9437287090aee189426c84ae91b727bc5058c1721c209fc46d8405123a1c1449b48db8ca6101446d88e30ea51c161c786530d261f9465586df0e1210cc124910884ff27bc505827f0e0a194c202921314b248760458a3494b329645a845f786f617da909c653130648744d349d5839a45ea382c40513de1d3a13fc9ef04fe282c382922d0116275409e9212a45b194c34586f724591c162028704a45b2d54898c1cd05d51c1632989ab0e0a261a13fc27f13df32fc88e4705871e1d4a044c653011232aa13fca0b062210144f78a1d13ea02261c786530d261f948c786df0e1209fc2199109011602240d78705188127be3298cab0d2627bc4a786df0863022c218495192a244c408d5227936e44ac5474a5993062964912c1cd24470b343ca512b839a472260bca0b08b2108c0188a17982e08ea3a7c6530e9d2546016802f22551d3e4a88a1713e20e3c045874ea443013405144b38f421e8c37b86e509660b9a90dc29d04d1366e2db8d9a941717749078a0b2435481e15c9206a43f1a4c38e82e90dca12ce31484b2a4370ae4134826b03c203ac0514bef8dca12d2505c5dd141608d422c8423004a00bc1be8bef01060eac2be858506fa07b40194cb78952056c2924a0b844a10145058b85196a2e42505c6890f3e32dc32a82250bba10145058cb5243613645af921d871e1a9624d86a4a43732d432a862124362d7a505ccb7080a282c90e84d30aa9487632a921189362fda505ca0b09b245ce26a8bb09417089450586218caa188447f4cb78d121e7c20285dd044a32dc908865322e6285c4f884d92437126c1c78cb0a2e7194c8b9521986ea118421152138a4a0dec88e4a0b94162f9a908ca1b196a2892907c1571589481e0f18268a40b431c56e5203865218d46ce45dd8bba10ec15c826aa3ff156c8fd4fa1859a3e82564c43708b212fc25184a1159147f62728b2ea3f301c410e4db39b6619da8fac08321a612fc1b791f1821200ca8f7c65b1b3927a62e085c513d147b622c8ac8a3d7067c72251e7833e24328f2c0d3068507ce04184bf06de07ca8efc5c10b862cba8eec01d23b303ec08a51d58c9e194450d51d38d0e200a8e8c03f1101473e59a8bdf0b722f4a8e6c02d005e090406a8ac8a36f034406991b6a3972ea4202812b177547063c08aa48bbb17748e051c9859a0b9a23ec47d01ad04ae32a812aa38f08946554a0b8caa282a8e2c13d11e5470e3cf8be6a383116456491bf805e46f600e811aa373053c0ba41c383861eca660c655198146b637287a0997f0df48d64c17850e305a0e3c1c7197d46de1208031159146d61d28d7ea3671a244b351ad86de15f28d5c4650c0946a62b0918ca34b06840b8519f927605c2352c6a5096545be15a916e8edf2ea45c88a8f0a5e1dba8cec6571b39465e2829104a31b19b42d44db38b621f3a3b5c49d11e6) (ReplayFast.packedGroup 6 0x16b291dc07f018a031c1a191c2a473076454f523780fe00a4656523583b246ca914c0bd019e1252913c5630af9208e41188212365025e04b83ad074e1a241bd848ca43b32b40e38328a22b137c50350df8a5e437c2a5840b0f261c3c88a51c18a3614bc8e05115939a281424f9134967f157c2f785da940b14bc50240978606025a558c4630a8506962d785a90402181204bc1a5222a069434487d1012e1232213c52f1411025e34487d10bca109c224810f1562025c6c98495019e2cfc2be4ca98c9e32a28f6c0bd019e124a8e5c0cd047506960d2811121df28b486b90ef14592ac62f286450c92128c558873302e61aaa8e1c325064e02048a451b580fe020419351b3a29200cc8cec153195945461668d02a2930b7c1708032967f17942b18b3f00fa1aaa438c8711021354e8a3873f22a5304e5378a5b151a2ee629790ea91371d948e4474b8816437a355d1ed089114ce14f834c8a630a1c11d437b8cb2354a0d2c1a50607128467686ad02ae14a423189430a8506ce1b78422834b0dec60984e11752195434986f10d161aac37b87df113639142a585310a66069453882cd0cd6048c181830517720a040d98d6d0e95304e27086550d261bc46095119840e456286fc52f2382431a609c52f0a952f2e27a8cb0977318a4174437b8caa2eec5cd837b07020eb45a6898f8d06188e20586cd085d0dee5dd8b9b06f6195434486231782127c3e88bbf131e2d34341868b0fbe102c36c86f70efe14746bb813d176a15842c081cb0e660b2c17347d18bbe1e7a311cbbb173619543e88bbf12422d34341840b0db235dc5da8561177619543ef877f0c46126432490db027a1ccc2c047d18caa177c7e58bb50fca19843e844b78c7612dc8a04b518c7612e48a04b3f8aca158c8f8498f8bca11240b9891d8afa24742c247d18fa2263a53ac5df2365263e33b84d31825260e2d785ab08d20f321bdc08306f6118c3008541128703440cb913c86f70b941bd44318bca46d21bdc37b0d5a449c2188655011210144c184271b5e11948d486830fbe1b643bf894293070dec3568655080a1f7c3bf90c7175a13dc5384943928635dc8638ba29287431c5d5437b81120dec2184427a452487a1bdc4050caa1a0c36c86ad177e35dc893837b176a158433691a90b5e119414b860486f7195434586f71a46196434486910bca109c1bd836f0c4629e2492c5e5075a35fa36dcbcf071e2d82218c9250db610c45c88c270eea2f3c37b9226924b10c45d749218cb217946ce476583961602218c9830db619542028a75124a24844db894316c210c45a887649243263c59f921d124124962f28a750db61a2449291c296bb0a7c3094b51a286309a492c925172129d632a87e5058e348c53a49db865a43c24d9c5610b01260e36d91cb12a343844a885e513b524ae8a483508db7472c25086db0a4a04f48a891cb0d5a250a36dc6db23961ab42508525027a19545dc892b0872467249fc24b05d51b6e04491cb0d5a1284292813d080a2f2c3118381223219543f286930e121b6c3a98b51130617047c546db8db62d744d990df127d44661c083a30b8e2f3c4db81cd22312f2e8e58655080a2f2c91a83810ea62d8291ad1cb0942188a5e5c4a1075a188a596c7830e1e44d258fc70f0f05171e59685c10b8e2c7a596cbcb0b8a2cb2918c6551a7148a61be91eca43f0eb48eec5e50af9463e0e688e514e92ebe32a899f175e489453a51518caa1a4c36d91509697178c6ce492b969624ac8c7899e811302249144795839a1e52044c0890d5a128429291dd243e4472916c1cd11c948a690f88d4995b0ca419282910475188e32787e5058e12fc26986231959487e044865b110b17846ce416f859a22140b750e3a1c619ca909c4a1097e48461b780530771483e2b281d90afd27be2ef89ee83b715940ed857ea38f144c2d651c5932e2f528c7c69301161b6c0b749978c9e265c3f250df811605ba5c2cb85131d43562ef8cbe970b07344728a6491f319545c288f913252dd616391c8950b137c5ba41bd86860c8a044ca85037a43540448b71080a04ac5bd46758cea33f286ac1bd1401434667e8d579aae1e8282cc5e10f3d06f604481bd0bc223525adca5d1f062d6a6cdc55b0ca641644ac4b03871e0e345814bef871e2362542c08914b311fc46a4a3580aa0eea505c13d044a0ca24f1c389134f13a44a5c49d11b124ce16687c31509247e275891b8cc632b213fc1cd21a106f604481bd04fd1776018823a84ff09fc2ee8a270ca62f3c4ea89b68bbb02242ee88d491db048c4b244b384760c8a13fc089037a1aa447685dd04fe1a2486a86530fca0b1c23d9231039a12cc173838d059a295247cc1cd23fd23b604488d484ff09fc86f48dd8c5a18c42d4427f8112449c20288d504fe194c655918f0fca1f7c11285ed0e121dfc4a588dd08f61d3c4f191c50651237632987e50fa2296246ac4591b5d1d3e31e86470b5109fe0448a1d037b32fc8f640898e9e06f42f185e11416022446a85df123e178c46e81cd0caa1f94163827e91cb0b34471c6550f2923563a78089037a19542f0840511aa48745a148d58bc6264a3a7c08914011c1611288f8811306f42f085df0bc6101450580890e0a24cc47688e511c6246a382c5e10bbe178c32987050e9e275490947058ca62d4490e89a68113)) (q (ReplayFast.packedGroup 6 0x14cc5f38ba9012e007c42389f113fa13b486f45338a662eb400f8847141114ce2998bc1003e211c5094533924214cc354812b05b245a2354c533003e025c3548427140212744fa89d308161dba354c68905b20c248ac82f3220a19b439984d3027a1f4428d87830f0a450c36c84b1247114ce490809b012e269c09588d315fa233c4de8b970ca61f7c345877f0dfa497409e910b0d520cb42998be8934f007c04b89a7108e28024d3c01f0ca6127442389f5084e43aa423c2d9108d1ef616c9237021a48d42ef86a91e461ef42bf4847861625d23dec15324ad13be1c084dd83ce160204dc09b02560b648b4892109b907be16c85e5243a054c0869237246a15f42bf839f03dd137604b84dd16f6137404d84ee89d31ccc17944dd812e026c26e8b9716222b6c3278bca89bb194c26e8add17962c5a1dfc29f0f79026e00f868916b60efc04d87d1248a48a41cf84e914262d6c1df809b0d121f449229229073e13a400f809714022d6c1df809b0d121f449229229073e13a41c0801f108e2822472c29f199d211e4d3801f13d513a62f2923f05b24514194818f02a613a454f802316cd13a60ee8b66877f0efc5a68097077e2d0c1df8b4916b613761df8b0709d2194c568852f085f069c42343bf812e10bc5bd84dd16260e241df44dd893a2c6c1c484d711b110be2158097003e10bc16c925f027a2d744728b1109ba4702472c0970856007c21782d924be04f45ae865311c92d9e16c92370066472c06683432289239647287df0efe496a5aec09716e22c5c1c484e9248110be2178a1296b7007c04b89211656284c4fa842f941227ac50084e9085d2cae1849196803f025c1728921003e055c44d8b2b165b32a46564b2b82ae1924170852908c6278e8de84228edf2cb4863401f812e2e8400f876e91cb278c598401f812e0b945dc801f174219543ef87e50efe450c4728b2b249219fc1868c1f0c7a1ccc65683290b0206fc1ff821e965704f4688851b16e1239604b892111ca0b945dc86890fa22caa59dc30d15312cae09e8655012e0b945dc801f12422cac3ef86c71676445c91c4b3b8caa1f7c3bf87e524b6450c8978b169657025c1728bb9003e24845b08921222e2d0c5a48655093a2d6a48ec15716cd239692f82cb1a05193624f852f2269007e27b80970d12007c0ab889b0fa249242969247108606ec601864905c214a4231842306de2cea00fcba11b9a49c400f891d0c9a20ee8a88a708c9b195434986ed0d161bdc6a68d2314b9007e9388dcd0caa025c00f91470fbe1ee436392390c9a195434586f7093a20ec6918a8a907719543ef86c711ca0b3441d48e58fbe1b1c6b6883b952635dc52e464d97562e8c4cd8add0bde2d7200fd2711b9a2e842f2809b003e01fc0a7864d074a489c2be923f0c8e48d419180cd0685193604b809b003e01fc914838116560e7c0a9814f0bca193432391490afe20ec0e588e48c9b179404d923f06460d0c066864c965719548a387b9249612744a584e914aa3e0c595524b971a2b6c4c98b9524c62c42914c09b0bca48a4925527189ee1a243e8526d840e16ba935c63d22b1373632a868b0dee348c547491d89ee19b42b085e5013610c42be92451b99007e2f2891d03760e7c00f52638b7a433291ccb4316e22e345ca8d77881635da8d9cc03017e360a601c32918060c928c8c5ef19cb0a7c3084ca9803600b408d4b678c9212a48c88cac9677314c2c04ab5893214a21d8c5ef1769007e06580cd0686007a0ddc5e5123a0e941d892450375242e6ed890a93ef2d3492d8b9a93870a1c191490b96ce339459d464da47246ca27bc097124204ac5dc864d09ee27fc4fb8a1089ef025c09589211772193455a84f709d6242a27bc4f713852ad604b8bb913f2193455a4bb99242025c0958bb9178219544fb8b9697732e8404b87e10caa1f941638d2314d52e868a88a7a93ef1354485d1470f22055c2a5852d02ea242c89f852692a3118c211489b82ae2544293412b812e04ac326889b140e025c55a89f69137025c095889b13fe24844f98a110c9a12745dc8a24939f319c4e7489b8256025c326889b140213ac654489b812e2ad44fc46a98bbe487448e82df05c20eaa095c097124204ac3548b6f1732135404b86a9174e2dbc537849b059a19543f282c711b235b41c0889b1741247e0ff85ae8d53195434986ed17ce2f046a68b64825704ac354891f012e2dc2354c655012e2ad45b3412b92421aa40954a57918e29ea502c4d9118d27162ef90e88257025c4e28a57140a102c0954aa58bbe1612502ca0514c9295e4e2809714ae281626f88c6938b025c32a87e5058e348c530476d98ce2712217c49d071210bc811840b0eda281455249c198ce2702217c389095e10bc930c6cd0ee144be1c4912e9137158444d44ef89de2f0292fd2490e6632b400d8031076e160292ec8f316ca102c5f3525b893a436a92ac01b00620eda277cb1b1736493c277894aa4a307a42c2524f969a0e2458d524b8afa48d62b28563236537361cf8dcc837749242f2857d0afe0e7c0dd91b29b9b373491a857e85370a6c173409b8bca007404d83b10d55492632385651959007e1928327003e0b7c8e55247818a250a922c0bb01921252921d17d007e246c44052418936236200fc07f003e470a91fc1c72397472c8d9523d879a) (q (ReplayFast.packedGroup 6 0xa6414a85ac91d7193c8a387cf1a8629aa0e7c097003e2f5404b81cf1379238e3c191431a2d073e0e78097145a48b454a48df945a44ac54a483f8c92276a0e7c0971782025c475883f11be073a1adc38f129e44220e7c2d9246e2f9c5d691250e66073c8a281b904760a1c178835a839f053c24e82d90cba238c5b2888517d2073c59b88cf066e11f246fc2d911bd20fe04b88eb107e19445d686930dca345a41fc2d9246e055c885832918060cb411289430a4e10143288cb5107d23ae04b8b9691bf055c39991248edb194413f876c914728a48958a908c3f187c2ba47d58d921f52308c651228e1f7c8ff87b90d8e184412289f6907f354c57a482f8cca24ca415c6510a36156c69f8ba68a371f9434982d70dda146c53743b18ca229e41d888ea899f126c2ad8651099d1fe63358d5a8f0f198c32888fe8ef31ef45a347158ca2319a374c5eb0d211a0633582cd0d0117ce37491348357355c88440978356025c127c01f176506ae0d580971775073e2e1838d09e243420d5c1ab0ab6025c12785f3039e195c00f83091b3a0d7416185ea8be7025c2ad81ab0be6093e3288b9b049e268a2f9c68920b2073c04b82d906120bcc0e58111177e2dec68887710d922b046af8bb4854319445cd8b4d093e1f7c205877f0be5073e04b81cf03562e6c15089a28db300b48ce45f38a3a282c65542a18ab61944127ca7b0e2a284a0e7c111012e06ac16c81cf0ca21a4c376890b027a46ca0e7c0971346025c344905915ce1e1c8a282250856156c32881670d06451c3bc8abf050a1b6439f89f7177e06d42f990c5049e05f445181cf01ba237c15047878d12416419687798ca2318c5df4715839a0b3424f84f78cd61e1c8e444e988ce16b2267c2d70fc90ec633582cd0f0d07be2699140835706ac0f7439187622efa0f7c30302ae156c328809703de13a448e8b2d138e2a8433581230936136c165852d0f861de426741ef89ee27e204bc01f012e1fe40f78b9d143a2a0c24f852f0caa451c172c779226907be04b87f902ae276c3248cad094232a204bc09703de0b921c3d11717450b9632891470fca1e44172852f09c2152a172c99b14e207345ba42d7859a19ac38a41ef812e06ae4ed84a10952055c172809a812f19440f789d30356282424f91470ef2025a0d5c66b144e156c417882b0ca2143c0ab89db093219242508329195a280411281ab09aa236465a87df21ce0e3c1c383910d8e0b5c4fb801308a21d7420841ef8ca207bc0dd81570222269c41f8b708ff307bc00f830903762b740ab853b173a1fe45414add820204a40168ad185c232b2529c0510f2d269e29d81ef061206ec09e8101022214bc28d87832286309c6ae8a6a83df007c4d381ef14a62bb45ce8b55179e102c29781a71625294e5688a5315b92c4e2708ca3218d294e328852f14a52b765688651134e1a4c0d384e10daa29c4091813495a32b740f789a715a22bdc205849f0a5e48143c1870f226a292256ec9a715b923960d384e11c89238e27687048f130c2c2c946fd8ca21a2c37990c50baa23920f7c1ef027a1a2482c89a7003e238c5768bd313562e7428d87890dfa2c4a529c1a70a9d238e0f78651027a1a2482c89a7163e294c4714b1f933625e4270851b0a5e302a529d1470fbe1cfc3bf8a531627069c0da4a538a362eaa471cd3f15b920860e688e28537073414d44ab8ca2451a0f7c01f14a607bc16c863d05c212ac67582df10420cb4193913d0ba20a1c0ba9139156336f410e44ab89564502529c1ef05b20b2c4d38d0309c21944213842f13c112ae27f809a83df32b4194868920b212ac6018237017e0b242e8801b0e6607bc5968d9323f127de2ad85da8957269c6568031005a2d442554821943a2bb454182cd1041279e3448ca51959269e4d389db0c921d4a4edc157154214a49238ab08ea7055c1948753248e300a127c29f049d269e27489a7123b128448e49a782ae14a4550841b248e150a4bfc15705b248dc60189430a4e110622081749243170c44dc2cd108f07346b84821a2a630cc17446d18e361b42274c2d902ae13a223ec46d08f917666d385d890371ab4270852d085d1f46529897f244a279a3b5c38d12951c16205838f20461dac3b8813d0db21c1419447bd871e49023b7c2cd093e07e23a1c12314c51aa63448cad065200b401884ab194d13de16c84e98e6607be185851683770b6418484e8813705d4025811a812f274c2139134803f1aa404d8157003e025c34481ef09ee206c3e881ba8d5307bc00f915d0d12026c27b87d11042055c0ddc1bb0e8507be04d815705b207bc354809a8ea7149c89f81748e972ac42944743812e226c0ab92470a86030c6c146a985b2055c88583290d520b648d941ef995a008c0f746a982ae0ce46c180c31166150c89045338d4e1d0a277c0d3091d040e081812882572c7c863409b924213bc29986710256026c35488a50f791aa604b84ef0a6619c409582d90c9e2dec5df86a922d22b9a354c9a317760a7c3ef877f13ee04f44ed910a89df248429986710256025c27782d9172213ac354916915ed13be04b85330ce204ac16c84ef16e213ac354916915b91aa63278cb089df025c299867102560b6408692370d522d0c448840b246a193c27787528d5313ac32786a918ce2972354c4eb0e9514ce2998bbb1242) (ReplayFast.packedGroup 6 0xc0c26784810c7a236c16c851b0355133e5c8855b003e18f446d848109f2127c4c984f714d5127631e914086070b640fc830313e21ef44fe430383f2120416c82cb0ab60c0c0d5849d0ca227d44e9838f0ff1120616c82e10c92007c0ab8aa10a5214dc4f1430385b228020fcc1f9003e18f446d8b9105b2126c18141f9803e0b6431e82cb09021bf426788db03f2146e28d8752899f282423c84cf13351d4e24e855b0ca2252c3f2838d05ae255a0fcc49d0ab619443b581f9137d133e2678a4d071a1e52240c635003e221416c863d0dfa264c2ad8b71140212048a085010e0a170c3a94779893e1902382c55b0e0a292a3a9ca670e0b127c27b46fd8d121e7c32486db82ae110429444819402226c53543879372073451443038ca223641c687d0837706ec1c386db06062f9c5d6870516c90c0e0dd83870606055c24046db83760e1c5cb44818e6632b48928ca886072e5c3a98779093e2d943828302870f1a243cf85eb167646cc0ab8481070e1bf45c886db136e289c81181cd0ee21dd436486f70aee1dbe31382e68dfb2d143de8b6a870f12048d9814f003e1b643b78127076a2e445818a8f02460e1a172cb6b05ca4902240d1b302ae1a243cf85eb090206ac24f855b236604f400f86fd0e0a261c4fa84f714b906ae5a4899b16e228241c7849b039a06aa3b7c30b0d09120636c91b3029e049c0ab8481236604f400f86890f3e17ac24f86fd0e0a29740918485076a2c1c1c683868dfb264c5a1876f21b61e0c3848c7307161214588448196922dc41c7849b095e1dc43648481221106ee00f81bb08fe1bf2403c14f248d1bf65f3801f172e2fa424d86fd08f22cda3f0c49b0cd6048c68346a986120d5a240c1cb09010e1e1858f3e849f19b446d41bb8d12007c82c879f0db20e1c0dd8101049e11e45c88be5151e2cc41c685c30246110c7ae424f803e0e1c23c868920b2093a28ec46f0a8906ee0dd809a849f376c5888b95049e170c33688f9101228021c3c3870a3a007c5c884790ed62cc228ec3870d52147237ec38d0b864342354c49d0fc114763449059172a1474336824f9326093c5c6451d8a1e195c354813d0ca2264c56d8693093e1bb428e86fd0edf072c0e68a0109030c2c17943878d12007c82c876f0f8619fc33684791752201c1c38b9f162a126c24043879336093c1c34807900e2622404c30922b1201e5b6824f222e2da23e1c157064a0cdc19c87c28edf1dbc24d87e18ca22fda3b7c6890ede1e7a3e1d237003e055c65691370046035c20d853722411dbe5b887158db2055c4bf809a89ef194427b4611871a2c1227ccb6b1312297c59c8b0909d70734166838b0edd0b961c782e489030e342dc90d086072e3c5f78b5e85cb0e3457f427f860e0d5a127c5b50bde18420e7c48108de035a00fc1cf049e007c04bc64f1a71007e00f81cf012e2f520e7c2e504fe0b640e78a0f231e267a0e7c2e504fe0b8416f82cb0c92073c18184eb09a612fc08783810e2a1e544038809006613e41cc897c8e2b073c13f864909d6134c08784bf06060b9416c82df104613e41cc89e489d713ac18182e514ad0c0e04b82e504fe0b64508851b1341073e38a81cf05ca0c0c2f9898b12b22654332849d1b351c560e7855b05ca09fc16c82cb0ca2271c4fc86650606485c50144eb85ca09fc16c8a1285cb09fc17082df0c92025c17284eb0e2a134c25f810f09be2314461803309ea0e64597471584fe0b9438a87c30596194434586f705ce07343f047c38e2a0b9404b88a28e2b0b9413f82d9012e1c5451244eb85ca09fc16c81cf0f8613ac5c289fc8f87073c17287c3105f26dc0e689ed151d1f0e13f82d905ca073c38ac71513991e560e6876e8de727ac6c589f48a370b2c41043b1893e24ca172c2e504fe0b6426f88ea860720fc13f42e58ab609fc16586490ca2025c4ed82e512c62664150c66b05410b9604b865104fe0b2c16c855b0c92276c3ca89d10cd6281c150c52f093e1f0c172427f8de6146c13f801f175d09fe1d886f30a36156c13f83030ca20a844ca8959093e139c41742a18762156c13f83030de6146c0e682a10cc643948cc85c5177e11ec58d491b8ace42921d8c51b012e09fc1818b990de6156c24f83b084ff09fc27381ce918f15a448f427f839e1bcc28d865104fe268a415c15706491bce41584e70de520ae3c386f28fab17043ea46f38a36025c5088111039d146e28d84df0de51f86463895e8de71bcc48d851a8de7146c26f8a0b144e1bcc28d8a0b0fc2196c33186510a5e127c48b90eb0b82270444289ce8fab1f542ba46f38de648c428d476f97b631ca379c7e10a36282c04b8303129a44543b645f38ca2275227bc1cd059a13da28dca6f012e282c2f9851b027a1bca28dc50f0ca21dbc24f851a8edf189441546f3812e282c53785f30ca20ca411288a30ab61bcc0e6876f12c5228e4da922d15191bce2f9850f039e196c04b855b0ca21f943ef91ff058e1b1c2ed86f32392258a379c6510d161bcc3f282c71042093431482cd0c1a304c44288a28be7025c32889d10d2614bc24f85f294df073c04b8a0b0606266450381cd14de19449114a0b82221f824d3c1d703ca00ca4a1c3cb0b5d24ce3278955105e25923f0c7e1039d23ae327868b0dee451c3e78c93118e44c44b247e18fc223aa48ec3431217)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b242fc09f10bd28462ef9250941f179c8bb47bf832e1efa048c0df0121076e2f381da941719548ea49178d12245a503d1270125280e68f85f4927f451c3f2873f058e24fc1a849fd8572077c11149f980a644b408b49f583c643a24f8c04500e127b627d855493d315f490783aa876f014c1db49e38c9e139c47f42bb812a0aea475c0d101a618123b5c6590bbe1dac0f388ea93b701f40418448939b01fc041852892b31b148644885a17e42c41f18ea08ed722144ac876a93832eec2978ba892b3177c32c91330d2215f4222894a910b1dac32c88848ed7177c32c876b03c623ae5fa857e81cf039c052476b8bbe196453a89cd13ca1dac7e5895911d6252c34849598cb2177c4ed89c08ed7276c2ef89590cb2278c2ef84770cb21dac34890d517d525662ef89db12b127962ef83b324a1278e57489c108ee237c1ac49db8bbe276c8748213042205144b349db8bbe19644ed82130422051434849db85620b1416189cd0bbe16142bf83b30aca080c1878071043d0ec627383b0939b177c4e6876893ab03142a149cf8a8a15524e6d12d1335271e2d1864a93831e1c05f80eb12f526fe01f8882936f17f4120499f82ea03ec629499b80a6046a451c8a315f926666d78092932b00cc0a991c2849b089c126498b9b46176a059c40901660d2a4c4c2450699261e03f8081065124ce041893292ff065c192497d92fa40bc76c82491fe125f64be824504963b4a4becec9048e3faa27cc32f13a505560aa84f892f71a44926817492bf150c29344ef817e13ba4acc78712af1ca430e40b3a32a02cc12383f292ab06e411f494d831e45924a5c40f02ea01fc48b80fb22ea014c049893386de00ca490c2bd04dd247e14882408ff31fe44a94917806200b4343916522f2034c47ccbeb01251ef632486470f7923ae23f8bf291bf0a6430448c39fba440475147d58faa26f2451cacb065e2a5244dc4a902aa20fc44cc9510a5120fe29185250846055488d482f893e126c5b7480982a214923c3c7870c391fe64eb822714491f565f3822715951f262bf85630aca1f0e08380328f2b0b6c16e80328ec7013c3b1478788be123a3b6c45d091d1dae348861d229a024a38ac1511065071e0e382408e0b2294297889888df139c23746f38b22335236dd05b209a0d247db46d982a214a233ac0fd01fe192a339c2cf059a28ca28ec09502e913e6254852489d7065c1a1449d866e1f22237c4db15b107be09b84d303de007c2aa880708de147424e801f0aaa201c23782d90f86151224ec54502ae13e40ba8635088e3672172c4db09d50b7e26d8b9283df07bc273813685071364271897a83df0a0c172813709a61a243cf82df03de18ec41f42df85be04dc26d899285bf04dc269851d050604dc26d84d3093a0b7c5c886890f3e1c545b88a0109ca1c12308c649097d0a0e09b811105be0a0a2bcc4f1166d0a0e26983b1003e11bc32e86890f3e25fc1418555029e15121d8c4db076113ae2728b0c8763139458742df88f2007a14dc905228906ae26d8990826f1a240d5865b0c220a6c34884eb026e17ac3398675003e202427d82df16c22a3c4db8b3107160b340e685c50af20b9a16fc55b0762297416f8a548763156c7d083b1133519d600f865b0f0e13ec3318a2713d6156c2e290e30de519ce00f81570916360a09bc01f03561a2432d86910db2147427d888509d6184409b882f0ab619cc1d881cd1f421f54549467394e23e844cd4137910a289c4aa89e90cc619d433987d70daa1f343bb876d13a627ac24f8123026e134236cc4a10db513ae344801f0356196c34886d90ed617ac275848b1b06055c40444eb803e13f427d8be7137a2a5459b84eb16c91dae00f851d09fa2f9c27e89bd0cb6221427d84fd166e2fa44908a948db31a240d5865b05361a44308876b0bd61b643c3c01f19d61a242aa848508ee122c3e9880706b20cdc8be80d68db3007c0d586110db11dae3b5851d8d12007c32d86910aaa110c40384bf094214723b5c01f0db313f451642df8cc617148718d8a85371e1c14d413787ba04da165c5b70b82287a14dc6110356196c3fc829b110a1b6432482cb0c7a0b7c25f810f070245040f8830f1fea3ee43b591f520de208c3ca89b5039a28923cac40b140e1e544cc482382ae14a236cc7f9053606ac32d88850db2202600f8555100e11dc2a246d9803e12840ab8cad0062202228ec51d0aa90a6e34481ab0cb618443fc88230dd2007c44d88a30536201c28e429b803e226c18786d908de11e4516829b0202230c1e6801d09460e746df48c39e8a41cc265906885370ca40ba82250535228e0ab86ad100e300a44dc649097e1cac087839d23a248ec8a4483f888612fa411c01f03561a243cf87f90bd6196c141855502ae053c28e48098d5a3004294429b810a26f414d82cd15291fe60d5801f09fa184417247d1818202fc1a142838d120a0a3dec37f22911dae4c281cd13e51d4e1b683d08dfb11dc2458c6e8c3f0884023821a8c2304440d545318b722f7228dc531064513e60ab8b2c89ef0c1c54c44cf82463d120d5c787035512063f289170e12187a181c9a705e50a0e141817483770e3c30841ab837606ac16c82e58ca21f9416388df137907e6328871c83570c0c00f863d03f2236c1658481099e06ac1728b0319f2408a0d5c1f9003e) (ReplayFast.packedGroup 6 0x149c19b88969753032406380290c12080c5d3ce990b1a391a5d0c0c5004e049c704812310892e7e06480c70a6a182254fc5e5153d2e6e018802f05c52e662f1879e9717106c29b85229713077c1344b8585a60ba25bac38f19f928668d190f2942b195c32d850885970b2c50a85bb143125a64b485aa96e30f9c6d84331835a09d4198443f887e0ef25b7c403031303ac222818896db156466e4b6b8d1e18725b4c6570cb62de25b0c6590cb61d6a5abc6590cae196c5c18b930b862c3a542c4f30cb2196c5ab8485150a16dc5b94b578cb2196c5ab85bb0b822df25abc6590cb62e042db8b88869b0cbc865834d044a486a5a8c67500652d1e29490cf0a451e9600d87a495df078c2f3857e94df0eb425f497f832225fa4b9c97315de089c54e475580b21d52168c2d105d11d5602d805f1c11039e1a482770ea9010e02180e693eb01345f9455d80a612fa1c2c5e713e9004623586ee800b092c00880050df21af434a809103a615741c28cdc911b17942c248298876012c5f947a7a0ae1644802474d89b62e2a1cac03b06c610b41ca873d81b601aa375c29304811b0622d83d28d77432c197873c884313f48a042f784b6407c85685992179096e12d901b0b16408212dc5910b1a42ba05ac8af102607344144057868e151c32d8085015a015c25e8555111a326c5ae86bb022205d43488421016a29bc12d835316d62d9a12dc0dd015a12f444680570d76044464d865b0d2215540428175084202d4537803d088611741a3854706b2066c3e983d7074e096c2f58243011a1b0434c81a902fa05ec702425b825a2d8205ad22b16ba155422e805301ba0d1c2a38353040e2d9c3d382430bc6096c37581a9016a05ec37782f7006e1d3217bcdff1c160bdc70946ef85321812375c25b04862d9c06e86eb0d7a1bbc046827304ea00dc72047a78af6110c5888031077212142f546ef8dde46bc5b380dd16ad1aee06e80ad097a22345ae8c9b0aaa014c02b83470a8e196c3d382430d2217a435d8a6f04c20bc45a88b6706b204540cb8027004203ec86c8b4704e205e4151871383521a6438946bb81ba00f404686bb0d82478434c81a902ee02d40be817902f62d1c07d811f062231045b481331e5e0c7c7a84b699c0a321c6ff4b5d96ba37823d3c7a7111a12f42aa80ad0cb62db405684bd111a326c25d865b0e560e9c24286e896c30d1c0998f4506a601ac7a886b502fa2da23d3c88d097a015c05683470a8e2d9c5b0835d015a12f44468c9b00a6196c1788115005a1e9c5884b6796ce04cc0968f3896cf2d9c7004b6d993611740cd4b6196d629be5b0813314dd2dae06e81410eaa1b0405a8b698d3206a25b3c12f1cc92d8671d812f1bf52d76099812d1e892d56016811496a3014c178857b0de52d1601583b8836710dc0d949818cea0452446c4bd0e8b49942aa44219902118c2908420866f3a5428a8e908293143c0af4057911a02b40b3816904fe015c1eb83470cb612f42aa845d03362604188835d23260cdc07d8c870e8a1ec40a48b45025e40947044b4581ba01d47068e931d36399472b805b02f61134123827322fd05268c980530266037409681151e723cbc17881491e21260625e855502ce433c0568169066e223644684bd0aa9223632d805707ae02b40b3816904fe11740cd83588de70ee4017811484ff409c19f419b8d22110c379405796a209fc5a8810b16aa110c25e855502d202b402b888d03360cda379c7d301e2124219bd193168d066e0b3808500fe321c263835d13020bc41334057897a15540cb8b51021611740b380ad074e121424383ef168a01fc08f8c870e8a0cdc24e87e304f6015c42788b1119a048c2e084e71ee9015e032805714ba066a13dc3092209066e06e819b1c1a3d8c7908f750de63daa0cdc0dd00ea04cc7088e091bfe37f4705859104f60d9422683c723ae066c8ed4b458aaa065c0b48127168a04bc1838eec800716440014b51897a014c0b380ad23b2014c5a84b5b87de1ec25aac4bd0aaa014c0b48167015a196c6ce90cf067e33145a8c16902ce045407c8b47968e2d125a4c365089a0f1a5a3c133025e37e25a2ce1b025a3bc2583c0bf01a612420d9c459036526064c0808b160d2ce600c8b3886330b5418c4b43a35e1d1a0a4c1af048a052259cc02f077124a6018802f05c60dc217bc5d505ed243e49481a7121d2cc6022811a965b11841ba80f6963f2c7c573819f12292c7e0d3819d12612c562f182689627038c777806a962301540f84b098616079c93582f28903170432884808357139c0d547bb8f7615ca582d0d3097d2c0e2d2840295ff144410d4af5857a0d62574c68719892b762cc858d20d52b6613a910c957f0c9431a8327010236742f4913c94e301645f84a6f825a3c4252fd00b05f6416a432ccf5184d20b6071806a8e0b036c43d4097812e1c1401080150236233c3ecc4ff137d1c1632f8021002a20b45388a6f022a1c148a088ce8e0b033c0658543114a018c33187d91a6a21943eb86ad0de21c146f38a5f1ee529c6010918a94df13844524097812e2292421cf471bbe39c232fc8a50cbe210a52fc12d0a99210e467863b081e210c6f587050a461e7c80e843923d92976091884a8c830b3c3204a57989201aa526c5e3057a1872525c0a304dd28ce32d8a258972192a50fc06700ca)) (q (ReplayFast.packedGroup 6 0x21361fa86c0908b10dc277481784f2205a418c3f50a25205e30682a890170a5c2348602900b018407680d68e0305f413b8700854b0914152422984521c4e1a4817d0e251ffe2798b728fe3178c15c8b888f9f2bc4561832f15151e9e5418aed065e2af23b0c97912ca0cbc4b7475f836e088a3aecfb70e9338940988ef88e771cec12482451d611cee75682471e111c1e1b08c3e887f37946e085991a5d013e02786590cb610fa08ec053023910fe1b7843e81eb03d413646dd8dba16342c88dc48dbb34cc2c58d248d7710ec90c46b9809e2d82351c329031e0c8a2a0c541004e035a334c0ef13e117665358aad065e2b6a28cc0ed00930124038433b8586088a13ec2d5065e0c5a0d8c29f0d75068e2f281a2810f072c04341a3875a276a07ac017005203d2006c1a30f9e435c00641a38d4600320c2c0c7018a0d140c2414b866e1fc2006c00d11a503d615c81f0816b102c2ec8518804f0324062808300fe257a006c00d019200ac07b800d019200ac1e686cf0bae005c013811a80e7178c15c861c801b03d419b886701ea02e436e800d00d201cc43a80b510d502e619b8a6c80e71b740638029040603d419b8cb9001a01a4062807f068e0cec35c80b5109a0b54197814b0172068c039859102463d320d1c2f101e902e64268669018e031407a8337068e0cec36e8029040632e40068069010601fc10f80b903ce22bc32885590346225c55a90e6816b031c0628337067600a410180c90106020403f830b043e33640ef814b22b202d42a2860905ee06c480a851504fa201235cc0c7018a03d419b834706761b740148203001a01a445d884506160cbc10f86b903be202c11388b48dbb03d446986cf8616357a35cc07d01023b3c01b80db0106020481e887b207515fe01b85cf0e7a1b0c35c4435811610d2208cfb1025a3cf20a5cf890b223e0207acceb029501ce02c808300fa01cc040807f1ffe3e0476690111e36403c7f281af01b600dc07a83e306ca295a195c1a1125509f642e8227112906c60d8858d0b1640020d8d0470b22400a057c5911d31003600680af04fa234a057c00d036202bc03e808100fe0cac2f3916f15de085c323863906521b3a195c213042e031c05d84110592177c2bf86470c720cac367d159018e031419d80290406213443a886311760cbc3d3432b818e0314040807f06860caa216c65521e11046040807f0fe20ca493588d28363031c062808100fe06c420890a10c7a19fc4694411818e03141a143158c8e1602188c311062a37b41228df0862b091c1248e34836306c400640af9182031c06486090052080c0578ba684fb032406391a904b6177c30240af8b2202ba12dc5610cda16bc88c90e88363096c13e8853062a06c440b4315865e232403e8081044e432c767902b0e62092c1638fe72392079c418427da36a219a12dc87d00fa02048da8d270fe106c603e80811a4d061667488fc801b00340c288d2830f18f462d41858176005c0388185061610048824185802e02ec0388027166213fc33e863b07fa12fa0a5c017004e045205ac08300fe18ec29440878572099a006c00d0362031c06280b5015e164445d88b5010e46d433f8342810f031c0628345010d051e06380c90c1102be06380c90c12031c01482030106392404080af1ca2162c45a40b58c7a031c062808100fe428446480879972031c0148203019202043048087015e164446040af9c8217547284087818e00a410180831cf6382c724825b05f62112006c0c7018a020403f800d010e18f48504087801a031c062808100fe021c05785a8810f021c06480c70c0902be32390a0810f02bc3ff8087001a06c406380c5002e00a448e834519c20cdc88b80b503e2132c71e40af801a031c0628083010201fc29486492141021e006858703620324062808300fa00ac00b807f010e32e46f48e0b0ffe143c67685430a5218ec32285a9015e381c1dd8485002102be1b2844d07b610b46e883c6810f32e42c381b1010600ac00b807f1bf2383c705851508a60d9404384110eba475c1e384c107ae0f6c7068ba11c0d021e70780831c1601fc6fc8515010e358c44b40878cda020c705807d1bd200ac00b842b085a381c1dc867d077900360d8805f010601f4039802b002e020403f88d319722bcc4ea8187028e37e46f48dff1c1e382c28a845306ca003439d84111c2610ac2168b9f1c0e0fec1dc400d84fa145418a87610ebe02bc38386dd0d9e06140a58087001a1d220a3cd5f19722bcc2c3807d004e020403f84cb1bee387472c831504fa2ea43a891f3230a31040a38e3d02ce443a5d4c0831d3a0d94226802b002e0f1c26283d707b622147458ba1897a0eea579c9d51c0a132c73f49d58cda27342a99140939b03244ea48fda36a23f43f84337810201fc57943119bde38cc1258e5283632e840d88337062227343ffc0c9018a1512188c0c7018a020403f8649214201fc70c80811caa39e41958310866f01fc70c8083066d0c4618a8862836319b48ac866d222e0c2c3ff858700fe38640408e55018e031400b80291c8e16bc0d890f30c8e1be48f983111c7207c412183290e92419a188c0811caa06c403f8e1900fa37cc06380c5049243f43a4831120cd1ffe0628027024e38240408e5500fa082c1038e6104ce38e412281230ffd2e865d48ba0866f) (q (ReplayFast.packedGroup 6 0x18c0308e9702623c7230ac5b511990d461d28661007e21e406680bd00c6018444088ad0c2a0d440d388a5090a0b244388b668c2b01840338677007e220420183810ab2161c0328615043a077c1874615853a0ae446588b90f7618521a8c8ad00c221e4032865f043a0a7437c83508cbf01840338677007e2204201802305e22c421d2c66100ce01844df8403074e0e94447865307021a921d2c9bf0cbe018403280bd019a019c20183a5019e124c46d863915de0b2410e83a70cb21d2232fc9bf00ce018420183a70cc2121432f88a510f2019c032888f034e13b44ed465f8cbe45024f1d09f2032164484746618cc2278a4edcf9f1fa216447ee4989865e262486548b797263d4a455c8b718ee22aa45cc5c10b6a22e2448c09f13b515d633185748fe7079c10f4749881e019c0308025002a100c23c86910af60ef233bc6770042005408d86770e921fcc415c4fb012d1fce03180610eb91fbe52f8f448cef19dc3ebcddb11211bc616c882a8cef1d246e2887900c601843ae84fb022222940d38ef914ba018c45281a71df201843ae84d31ba601945f28a2f0cc619dc3eb86f10fde132c8af47499b8a21e4032806300c200fc8e88d311b9604443f9819d17ca3be43a48835145f0bec5174dcb80c60184284875c9a6345f46e291d1007e018c030875d09a6198c69882cd1069371643c80cd019601940318061068626fc34288a5109e069c5f281d105f63be26dfc5e3198931ee033806518f5369e285875c8c1f17bc3074da3819e03343028a1e9b372e4c7a84b199632170c5de4d9385a6427a4b5c63b09fe25aa6c8d09f212617548214d8ba0f241ac2658f488b8f171c5e691df17c535de2138a129ae3196c5bc8dd69adb17948744341818a0cdc1a04d5d9f5e3b6c0b48f869ab719443298b82976f1314261905097272e4c26584c321112e4e84584c521292dde1e4874e969f2d3c7b0844f1ec92d3e229844d1ed92b4e24f8ad2895312a42538032967b3f8c7ea85991f4513565bb8bbd09aa2e4a580c1311fbd0e461c88bb6920f2c0459e838d169d125605f80d30929240648089069aaf02245184b5180c201145a84d5397c22fa42da8bd49a9b26bc4dc85b51351350e078849483db179c0f681db075534fe26084c31e9934e60c8846322ce00bc5f54d338c7a191c2d54d2796e616ca497c4a50229244e49789129a4b072c68e4b45802e2d120f6c57d146e07b42c2491583aa078401949019202245227cc4f913b124be0d3892e92030cbc4804d1f8a22099a68bc63d0c6a190c32488529a0f191c31e86430c92329c8b186eb0b5533f63358a94862b46d489e428183ce0c520fac28103e9226e016889a92971a244a541ef8ada07ba09bc56d026d2ba62f48ae890171694405436381e20d8a059d1a1016533e615e8b148e7b00dc39e49218bc6248267ac4010cd133a631b863f0bfe16bc2348687224e1bbc0494a079b221a1c50347e189b61f8206cc0d90f3d226e00c889a85af195416b4cd581c621ea667c5e7240d1d7e3af8220996301448ab4cab87ee19a2652c0510066314c0f883a116091c1e1ed870685ff043c084891a8343068417f4ca38bc6200a64dc32f1891324e609801e990f364c31d867c8f0314bc6a387810f2213848af4c818cda43a41038dca98df440c633c45d017e150a62dc5e123a515360d384ed0a99312616a8d14988717a44014c4188d61812619c3810969309e336856121d244644c14c138bd23672605c6591e01133e27384ce8e2713f460f46f989561cfa34ac297044117e6072871288232f74288832285a72f845f485ef17cd07462088e66807b3ef47a5812d1ce900160d6805d049600f403a86f9000a1a542fc81d105a6340a600c01d0f552e2628384850a112c2e27084db09ca2c2a39dcb890e763aba5fbc1230da12fd602984bd225a046a5f8c15719592fbe8768ac097cb3e7478c812d1c852f7614a820297b7063c1a14bcb883a28c23cdc4fd2209199633285758c9e447a09cc1cd0f361c6c3b7857480b7016c02c8138978f2cdc26f8b1a85670acc1ac47138e261d1a5e2c5c30b822cda5dcc2c106b92ebe0ba8197053211ac5d4c54502ae0d125d3c12d025e37d22b5c9d50ad644ec00d811497430e94446445182ba058c0c88522830311440c04b9f80a646fc1dd4b89810a1cec783824b1e4d2dce3f683cc96c3006c016811696bb00b40189255153e0eea599c10d020e246a593c2f118a52c8659880fb02e92b361978acc963b012c0ba45838bc6474a0f5ca3703d6160a579c0fb02bd2ad602580a28da304d43688d2294db048c53d48b5963e3eda298c8b5178e14c42e285bf178914c65e3853117a114e629c88088a6315b45e3853094af00c411f49e993d2483c51b83ab24a10c5618a916893b717a413749d5805e007408a48bb91763b6c76582451da9271e11383c5206525be621919e92bf178c2f484909257119c464475d96ba1d7247ec5ef0b7a183a2c1c5e70b0523260cb8542918303ac05047e7808a1f9a45dc8bb206209247f948bb8496091c7f64363851a1864164418186c6060245acb1d164e2c8459942a584e60a92457c3e3187d21ae078886a912f0a2410141f585f607d244ac325048121f62cf85a70c9521d62ce89c690d70a3490542538372094c11d485d805e04a2429cca70481) (ReplayFast.packedGroup 6 0xad43788c1b1a0e09a211ac235039113ce408828089bf137c27949958bca26522dbca7f0b6e2a1a26cc4d917011c168448e7d21323fdc77190910072162c3824bc58c7619140d24b9d801a18ec4638280902308d44084b939e7a04c47334b8b88be181256ac51104d12b460ac8a630a4e19244bf4a6382b214a2525c01b03aa292a530caa714c62dfc4c68e8915a913ce2798a6086ab48640d9840282b7056c56841b78586088c11081b7052a0d52258c3a9073212c25aecb5d03ae008a5aec2f3021a12c2159c0c1017e030c1a282b2968f0b6428b8b4717b61cca5a3c2d90a2e24141914b338bfa16b2591c33922892ac62f187f103be0ae42888ab104dd10ce9308432934f269c13449078712241a56ccad90f0d27a600689e922d22c461d08b0585b6229256cc0eb04d52b366de8222955f14bc5ce4aa38322150a271c4e31a752a864758344953f079c6b6429b81a20ce414d4a97980201c252fc0c10402187a52ec0c3059128fe1468220946f0e7c8ee4a2f8cea045a4f4c1e713d1287e0f481d900652816629899b0b010c661ab83190aa927a600685658b02158c2b288a493b7030406a8492937f0674487495192a202224d3d22104d526561d68c0f14dd2606241847101ad25be89d867492671a240f7491b8d12050a48ac1fb043923de1cc84c691b746b42bb48cf8ad62602466d1bf0232226c0a8809a919712845a348bd846a09a20f9c55d03e5229608988a49173150c0c88528916302b410e478d89421e32456c19701ad058e07d81629157089c81a48a5821600ca29bc5370a462e2c20f911c8f1b196c34380510f19223e16c912503ca221e399888381f6045a378c2d9060e306a030c15705b21bc403081971805220659b8a5509ce31aa43fc09f02e9199659b8a550cca2c945e28b3490f321e451f8879159a2a5a43ccaa3065e2952438cf511cfa04b47e0486b93aa254242acca7047d213e080910a9097022c4b746d1833a1b42424cca3003d21060cf84e117ed1e660918f488d8f1e6436389f6869f06741a748358182215215bc2ad056e035a2a7c52f0a9d20ae5b38fac904b332c6244819865e069c1a7c34f189120569098a30902307fc6e147fb843e1fec10d4519843e146410d47fb81da01c23f9cb9b16e51f6614686948faf19143248d268f9b14c43e4cfbb1ce604b47a444a9831e2c1c223817486670b041994015802a12a23e3c01519611f0e00a891483db00540f642ff802a0bfa3dec015194907ee00a81fa83d700540f547bb802a2d723cac01512351d5e00a8b32856700541594749802a46ea37fc01510d51bf600a8a368a8300542a04333802a0cca37cc01516091ba600a89e88d2f00544ca4679802a1ef233bc0150f9114ce00a8932893b005424e44c7802a47c2258c0150f29073e00a81ce895b005437e447d802a11f2207c015134d0f1e00a91c28757005454f41f3802a07ca1c9c01507550d4600a8c4a865700543e34319802a131a117c015045d035e00a80d68607005486c4033802a00ca140c01521a507be85b81368377048c78141b5982607ba0b0c29f0655050e32e87ca819f050c2588aaf063103361838c228197197486e40bd8bd2027c13640b1961e06ec5914061821a018204bc015060501960da853319c9018e8aa855080c300548708aa1046a12a201fc39d097d009618f81608047005408687c2802b0d4400a830d002a44143eb87d9002900862698c1e802b008c1a88015007e008408d830700c6018403340238046005401f802500ca0ef423c80bc80cf141c3ae406586a2005401f802102360c1c03280610fe5008e01f83510042005401183070235008e05e83d70df20d4415a80cd00ce019403180610046025c7a08f191c063d2479f83610b2200ec11d8f2921e61bfc8d187570d5e0f1c058806a812f019c05e8061012e100c26983510502048c37c835105860a7442588411092170433c4097802a00fc010811a807f02f401f80cf01960e4c088882b012e2ff44e743938cb602f41a886f9056a0b0c20783a707461ba205ec03f017a044492184e723a102f68e886771b9500fe00a8021022a008400a8117095a0d4418380bd0df20ad4050806700c6018401f899710221fec42591d102463d047018eb3006e1cf404586b1110e1a5c1d18f3f06c20e4a37cc74910961be48a888248e931d2437c87bb0e92005437c80211056046a3ddc09700ce01842018065043a009400a84790f760ef432c857b10291eee242806700c2100c1c08065043a072c2078021002a008c32d83a71622099408a835100ce01942aa8359175e16b433188ab11ee22c23a4d1d10df2139c01f917d106a34d43e6872506a20b346788d148df30d440328061060e0882352c5e1100519de1a8803f10fe0c1c41a8a051031198639d812d0621197e7118ef702623eb230ac31112fa04c439d43a589a62fe21a8c677074a0d448e8830b22fa00fc8a8883486a319dc1a8809706160e944674351874a0d4428088ce874b0d442698c6b109d0d461d28da306a222f21d2c351007e019c0308883117a100c2428a1f0c3206cc4528351007e21e40d384e100ce01847258e2d1fa23f5c7d6844d15b10d4633b803f06a20e9444184850616025a1d2c3a5116203342c380cf0c0e1854032806318f6197c2628f250b323df232fc06700ca)))) (q (q (ReplayFast.packedGroup 6 0x1c20a5c02109ee052c184810d04c60bbc1ab835d051609840b98b2922b218dc1a284a90f3d0986010827b0296098418481110a0a0d741ab828b19d605d40c781ce84c70c241ab835d0a2e0bcc321879f24d21df40ba426182962c24010810d02960c241ab835d09ee1974131825f02ea063c4bd82610bd5098e184835706ba145c17986430f3e098c93481748297052c13dc30704330afc3ae41dd9d722e9c761414b8042044428440a38fa6088a010c3070041025e2b485ad03920a4c5c5405789462292010c2e500422ee44e3402185ca086402b82f30296190c16d8cc5114a00841ce8b11067617aa010c057043e0b9413d805705e6192425f84fd0c86331410c82db0a2e08fc0a583470cba0d741ab87d305122f744d98a87132e17ac44088eb0872008202bc4f704320b9458b814b03ba08640a582e504f62c5c02a84bd1772025c05185eb198a0d2c02b8366962f0b9410c8b17097e052c2524b1785ca0afc13d84fd0432154c1ae8357040a44a40f38b170d8214c46c54b1786ba0d5c1458347132e2e2c8e38881004327a481b802084f713dc13d49ad8d8210e41bf427b85ca09ec4d64b0f89ca2f1a0eec1dd0742229210cc21905c909ee285867105ca0d1c13d8020961b08340c34b058c760dfa57bcaf70b1a16448364af7a00e162c80640af815e391c2c58e5095bb00f456e8be4958f1244583842508be16b2427d193109d2a9e184835c8777014c1dd42e589ee0b92550c031079902be2c680ae8b8f412c82483dd1cb915865c7838916bd0b962b082e50b8d15864cb8560951f00bc00e8116950f1a440e785ea94cb159c2d691ab06fd294622d8d42949f0a645504a39962e14bc58d43d98d8a0f62512c45d0aa927a65f485c317a9271e0898070935b12349228097894a12fc1ce810b160a025a3a1c3ad09190a6e2f2880284f709ec3a1829a92c343e459a429b84f6445c2ff829b166a43e418482bf1e961aa400580cd20f60f4c265906c84f713f413d4743861244144b08742925719744954961a22e17fc14d89610d510a6e10c8b0906121a2416c85170e660a6c579879f14ca17aa4b0d11706120afc06683d322b218f417984bd198e2a9a495c33705b222ac5124807900e2efa3a1c6a904322c2488b830922b202e43a1863b0c6e18f431c85170e660a6c0eb84bd114a2bcc3cf85eb083a148c495837e8e87462415f80cd07a61d0a4a7c64706fd22ae2b3856911491d0e3a181231e523d041e286f08e8728e454389c712c11bc65e189ac8ac31584269827b076115863a189e9060e1bc43a185090a8a158415f8f451156170c0918a80915722ac0918a689157048c4a78a808de31d0c28483070a8a2d84378888f13722b1c11f88aa8e870c2415f8a8f0e86357c2ff90f91e9641f41848d5f1612048c52885b5149d1d0e3a18a8e954f35d455385ef02462a2a3a1c309057e445c58489190e852a9e7a48f3f07b63d023a1c5ff154e1d0c2e1918320f92a9e2ff91831e952636553822713192a3e5478b34929f0e344a78d8c951f2e5468887710d920c2458491590c7a0bcc0e5917117a52a365e0819f128d27a648c8b0e9283048c53c48d9844e2642403c52f1755033606a920c8017065c00588c880432bdc01080cc8f330e9c17889b280432f9c01083090f320afc7a28123151d1e6627f85c792322e422a2c2d317d5033657b80cd23fa134c13d40cd95ee033418385c70a8a41d22e3cb2f17c6171c2de89e90ac22f622a2c5090a8a171c54682bf0f3115164a088d9136a27a46c38cc50bca2d7c04586a11dbd03361849105019a0c248ac863d05e6201c25e8637198a2c2408586390c76357c2a285eb066e1ccc14d815f012e107451887b706fd299621c8c6f14611516184854506ba0d5c24a800891b312f45d248078a8a2caa312c6530d061b241c685730c4a23622a2c309220a445c18484fd057e24645328b0d02462e1c1e286c11e8113a640385450bf613a263bc08100fa09b207ac5e3010201f407a826a8c43127c3104ad389362b4a45ec03105721f0c2f188bc9133128444c90f692e3067c4b84c33833a2442600d11101111bf608781090df907ae083810d186607aa5f5c5ff20ed2b7e32e8d9c925b177c87d46778bbe043433b41ed9a1a041c0f649119222069c496490d921a06748f38ade959b0f441bb84be90931a2442446418caa1902521c66319f928de31a8d068e0300a438043ab927e0eaa012c18f0049226e017889a927f158c51b464f8c9e356a115c68d04de08ac13647bb8caa24fa001c3e300051c0600d87ba81cb0394380422981ca08a23a6c4e70e99188632a862081b32fac06c41eb9a1a07aa493cb072301243648681a7124d23d647a819f14851586183856103ce1374408c0530f891bc637882b5060e306c0ef865d1022300210cc30702261bc415a821922c62b3248ec6a3123906f635181bc98d7423474083dd2109312e1378c4b04d9224605e889118970ab412042199836077c10c8dbd00e222740608d16986f1bac2d64c0f80a60ef2566c1df159a2272600c2231a0e21bc44e4bf7955a34b21a0c0c7068112961838649094a128c04b4aad8732229248ec91d064508d60ff8234902317a4408499397222ab456d8e8913252f6e32382db05ba0e4c26e425f84be30da5c0c3fb0aa92046183865d03be) (ReplayFast.packedGroup 6 0x22040c28a8f067e103e3d5827a8723420473e83e9212d0cfe19f86cf057e2c24004833d094a0cf41c8434b91460d061699060867f0614284411f867a265c08f4185830a00248828997067a220445184e520b5061605484fd024f00244cb833d057e047e45181d08153002405480bb066e0d044f88cb903a2336443340a9801202a460d863d023e06142c98126830b141408fc0a91836190c0ef864905b218f426482db114a047c2c9833e823f02a460d82db114a12f460d864303be192416c863d099227f43238419044502a6054811f00124414093cb791169047e28280a98012061405482d9168e0c1c06089c70eba002416c8b470a2e03044e382b103ae14ac2088220815302a4085812723c6448c08f41278226042c0c280a9001219a413f834b03ae103c140803f024d0d2e334865d0145049e277811f824e1d72054c61303ca061408f80a90906028208fc4bd0c26075c0f288a505020614004865d0cd209fc3e9850b20b2456433684ef0c721d7c360811f06fe035407b8dae84ff0cf4189827f06ce0d2c0b48900872307441c887c88c270bcc31e91590a150616004818505b2145c5a381d703ce042c45280d101aa057c309841d0bd6474a309c543146114ae34484f71255061633481848433417c005905c830b06140eb88a5043221743ae4219830a079c0eb81e5114a0a0432e84bd043218dc31c84f70d2226b42f544f78cda142a10cc18505de00240f381d703ca0864295828103960cf427b81d10f4e1f3c1c885458ab20de227bc65d1156151210cc85d11490616004833d132e197417981130c92190c31e82db10aa13dc10c89f101da03040c28dbd0012165c587897d0db625da27bc66905e60b6c27b88a48a570cf425244f785e6088c32484bd0c8e10662468a510832350a264c65d13e236f407680c10d89129643c81d088c321e482d43918f9e16e43d343798ca247ea19fc02f0252369a18cc0d1017e0b220afc15f18050c1e08091930649061610187fa817316d44d740ab89c22ef2005c77d100d002627b818503ce077c1838bb90042197405c800b06ba0abc1098009015620346ce4009828a0022005c307030a331c183835d001602e41838319030a079400581d701720cfc0f3830706f20084342866f022e19744cb913b0bfe0b4c264867486f306140058021060e081414e81e709a61a141c8915a867f008455684a51a5906160058021060e197489285170c92190c31e864705b606145fb8379145e01b419f830704450cfe00583070a2e061418c83070016145c0c280210cba4494323864905b62fdc31e864306f228bc03682af053a0cfc1838517224a00840c28bdb0c7a45641fa84d30e9e0e462f68d3b0c250de65dc835d056a00261ab835d0d2200240c78175088e360a1afc99717d10d6e5f38b65172e0d6c5ea400b860e2a64005433b932e0f62184ca770722048c7bd42538bde2f2207bc74b0a49033e11085a70805002e183800b06b9019e4a38a8d10962d92005c33b03be002c00f80668157053c05540678676084c18382bf0eba002c08883070a0e456431d806706be20240cb86a880cf002c15f8067060e0cec08885070a76079c6af8213019e0de2033c33b057e084c18387c880170cec16082130172079c183802104a6103c07c80ff01f6002c033910b093a11841e584670a560de43e480cf8efa210a033c00b04a60c1c0338d5f061203da033c33b0172094c207830701f2075c452821300cd02ae19c910a80170cec05c825303ce075c0f288a523ee084c010865d0016100c1de8437088602ac348400b867602e412981d7114a077c067922b111e002a067c33b03ae02e412988a503be223c067477d8efa214c2da8aae90a714bc5d1477d976a16d45d94379900e210a067c3070676075c05c8253114a141c6af84d3081e03ec07f80f9061243fc742852b1b160814915832d15ee2b0c5c68a8b1746033c49e4253867647dc10980b905de0794010865d005e045c252839904a6307c1bc840284a70cec1578253067607940178117004213fc05c82af094a1974177821323ee0de418384d303ce077c3be868916461a44406c47d0bd50de61e48b2d06f219bc055864a8efb00bc08b8399040a0abc1098a650cde214c5c588cb132214ec40682d307b2430a309cbe90efa184a429c37d0a8b0514325433b89ee0cea20cc41906fd0f665e0852f17590cee183835d00420f64088830705e60cec32e86430c7a191c16d80b916a2214c8ac850716f2265c2a24a4f8bfe293a1ecc3070172008419d806d05e61f14258864907b212fa527d0c1101a0b4a1ecc021060e0bcc31e915901720cec32e86430c8e0b6c5a8885317b60f644c8c9971aa50f66010830705e60cec32e86430c7a191c16d80b916a2214c8ac84d30bfe20341ec485387922c3219dc30706760c1c429822292b3117c64b4853860e0bcc31e9159060e0afc0338307055e0cfc17982db0172008445283c917161d3a3bec7b909562f52362c85304cd02ce4d485c3137102ae049841501660814055435f86be2a9a1ecc2d320f90d7e00486a8867f0bcc10f82db04050c2606686a885cb1a241ac8409149e47a20bdc17902f60cfc8c3835e8507145474f427b92b21b1485183d884c7127448f4261850613c44c8414b9f9a39a47464021860e052c010810d1772)) (q (ReplayFast.packedGroup 6 0x456433687290c121f9c51f414380621bac3f88009132e0ddc19e88a308d60b52093c1070062104c00b812708d2050c1e490ff04420fe4882414388d20f4c08885050b2d049e00b810702220ddc08f8009067a265c2ff88a3079211ac093411f81060dd45ae410780120cf408381850126050c08f86cf0bfd047e004833d132e228c00b81110a0e047a0c2c107030a069482c863722b1069600b8009020e265c08888a3030a11ec2f0833d0a1a2de46cb8cc4830b005c0418b5d083a00bc232860511d60a5c0c28ce9198906168b28440820f002419e8017030a0694584910522b2134c31d863d0c7219b417982bf0396075c0f28107022214142c9837f07020ffc25781d088d7148c294846b154512be3d385d90f9e126c2ac88db095d164e5ae911b018e1822197cab915ce0cbc53d43718182030c30341a586e2306c0ef82db034a0ae43f889b715fd06960048017034a04441b88c1b16f2191c0ef833d030a2bbc2c986750db61b164cb8afc8ceb19245868c2f0a4619d22c9c95904450dc60048371067a0614049865d13610dc60d2848d06e20ff43624461851a0b221b8c009067a061404980170cba100c230845f06c6124c2c982230176168c5ae82ef06e11b1622f86c488c31f643038a5d0ebd069600b81110a0d06160c2801701062d7401886eb0fe2306c31e8da908ca06942ff4185802e020c5ae81110012061417981e70efa44140e58b7908c11df6018823f067a134c295874b87121f7c4dd8919132629aa1c4c651071111864cb835a830b005c0418b5d06de119432e8643030a11844d886c5892601bc2014461802e020c5ae818506de044423280091616118424780ef04f5118619e8460830b18f400b811103091aa64bf85428c272e548c18b908c23214c5da45938b5a15861b182208a8b16fc2e28b7c899303c416444b1841a34ca252c5311b25049e2818b790a760f6484a4117822e049c5c14481932e1f52237c9970ca21f943848be7172e26445ba8b648713194c69e898d16fd0de61118897043d0d064cb8be085ab0f6429d87d52081028e55d8a81179a0b540514317a10240fc2b08117131a049e1c4838d16a5045e1c5838d168102a6409822710c5028e55d83171351005e051801705b2164c28b40178152045c0518685002e077c3e2806d024d005e0548117090a005a184c4d30681005e00480a3002e072c0f383090c9e265c1a081ab08de318c16f434192322e5a184c64f0f4e228c273848109910a264cb821b8bfe0d0210ccb9320b5005e00480a901461f140368017022e088c10f831905120c0a08bc4a503ca077c051811705b2221a08bc611096202a425280a303be075c11f8009067a079415f81170912028410c81d104262c7c7d48efb1d7e3e9412388ec84334414269852a822f079c0f2811701fe220c15f8a8f00120cf40e582190436074410982090a4a1f0419e821b20be17fc1848b1f0d523efc2c58fc686130cf410d81d10802151210dc61306f2136c5ca42198bfe0afc19e853b0432086c29583790016138418446a989c22ed233ad075001641ca1bcc7a70f9e15642da83788a8b0cf42a286138f4e1f3c328855906f216d426446118d9e12c625882d9014612942c9c1e51106077c39944b1894a002419e80a309620afc3ae8b790426082436d87ef123229022bac19f033a2b922a2c7ef0db623d47e044a5814602a417984a50f8914ae48c85d88993451c48c872715522b5c64d8a668963028c28344a580da0afc3ae863d030b4564283411f96f2416a051c0a90146075c0f2811f030a33b406480c509f6273a0c2c28117ed047e05181e503ae02a408f8185066e12920c2c0a90146047c00481d703ca4414252800d0309129614084c8830b0cf40c2433f9f6204bc79e421b867a417c3d385450f9d047e0548401023e028c0eb82d90d12002410d81df0cba1f4c110841104022d1a08fc0a90802047a10dc0090146077c0eb80a9094a0bbc085821b066e22941cc8bfd067e057a10dc009014612940f281d7067a12c431d82810f12086a258c009067a02a405181df094a12c410991e303ae132403f800d20be24043b08cd91aba218414f8856899322941cc84be8963129408581290eb912960548401094a042c00480a303ce077c0eb865d023e1a2419b8691114a17ac5a380d101aa150c5e5815e823f02a415f800909fe047a252c2ef014702a417980a30a2e002431e8789067a1844258821b801a061682f85751145028e1798517015213fc15f80a3030a063e15c87f122c6086a0c2c0090a2e0cf432180cb132e228c0e8905f10de0fe40c29163041a099a0c2c997030e17fc0c740a385e6190c054865d0802028c11180f10309063e57b8be0830b002410f822305120b22054c669031e4414054818f030a0b6428b81e5183613f4443418f830a063c16c83070eb9063e0c785088833034418c875e831f061416c851703ae306c004818f168e0ac41a1c22114be10420c7c4a5030a02a42a980090fa2042c16c86890cba10641948691031e0d0c0af80d5201228c2252c18505b20c8c05485530833042c19b851703ae229416c8c1b0d12002432e8691067e057c518841f087222cc248433f81a22d1a0c2c33f030a002419e84191612079c4088aa51366265c2ff88a305a60ec484c4419830a2a3c19f83bb220a) (q (ReplayFast.packedGroup 6 0x57c633852282530cdc16c810b0012197409481ff03ad00be005830b0012079419e8881132e2f544518be90b8600ba0f2c00b06161434246865d19262a3c093840f0cc9075e34484bf17fa18ec0af80d311d61f5a0e8c33d132e228c58782bf10e1061e0c38c6a836b265c451418f8c3a1a543af4187830e39dc1f1907e830f0fa41ed8e78830b045c2a285bf120d050e4cb89bd132e2f9c5658afd1d122a52094c1130df1005e2ff8997067a005a093ca8f0775047e4cb88d28193170c5f4402f8a1a2de484b401791461292005c0090cba002c017801716962d1c24282d90a2e0ac406081d713e20d0a00bc00b005e11fc005802f090a00240058017024e079c0ef81cb12aa0afc094811f0f36032419e866903a1047e19e8997023d04a609381e703be005c4aa8009067a265c367811f9146044408f4127802e002c01780090cba265c19e82f30c861f2c1bd863d22b2228c08890b70c922154242811f876a220428483b1062d00be08f8517005e079c00581270d0a265c16985ff132241f2093c02f023e0b6428b81d7002e0c1c00481e718361a2432e8b47018203544f887cd0f3e0f4c2f581b50886049c0e8828b0685049e196851b0bfe00f44b085c717a626ac14f8aec823f005c08f8009132e002c093868511460cf4017821a824f049c5848009067a00bc00b81110cd204a460d82f303960324189879f0bd6456431d8639088626b2094d26b024f00bc2ff8009132e033e19e834a819317643d38879071a049a017c01700121b3c017833705b2044428b8b5d18360afc5a380c10402031c2d683c90a12011c3ae40c781aa1bbc60b402f80121b3c00b802f002e031c08882bf00120cf4367865d132e228c06483c106ee0f2450383b10a1221f43f780a2819300243678997018e0bcc60d8975057e04a406488a3067a0cfc067412980121b3c15f899711460cf467a81d0819308142d6885908c1031e3678017001204a4017cb5d0192031c4cb8605005d04a600e82dd02520b6c32386cf002e002408882ef02860db41e484dd076214243fd8413019e12c43ae41438e9e061c083c2971715033e19e86db067a41d482d88a30f4e17042678a468147265c54a400b802e002c16c8c1b003d01be06a91e48017005c005811e805f00340418081067a23144518d908017002c01781df031d00be005806f0146005c0888009028600bc88284d3067a00c411f874a81470e6c496402f802e002419e810700de002c018823f028600bc4cb811109120e245ea80a307020dbc1b68397195e033c5f085590d061b242b985770b16421c81d8ee10baa09244da40cf867a0612051c0170012002c03789970222050c018823f08f60cf41c48bd515962e5c3ef89bb01460e3c240903881472b3c52d89851d122d7a017c111005e0f245bb85ad05e608240948507043101be005806f18361fc451b8ab080df002400b800b01461dac4408107132e228c19e806f07020db41b980cf0222193c5ea8be10ab216e466e41a5a13e423c1f18e82819f00bc2d6874f0b520bcc27b820902520862051c111232d01be018823f0012265c19e8111125a465c44088a317aa2de42819081207e0e34129400b820e002400b806f014624fc005838102220e5c06782d50302258414485c30b722f7a067c7cf0f4e033c2dc8878830307945e9400b8012041c03780170062069449f833d0222295c0a1838901460d6c00587df0efe265c169818107ea44120c0c42b06ea14ec1c9908b2136420c82087070b161d446db8ba3176a06048634393900e18442f789c0801724fc19e909f06ea002c29d909c86eb107425385290e2a148a1adc009067a24fc1ad8bd303ca41821adc1110062069452b8009067a0d6c4b08613071a421481c85b90b861bc45eb435b80120b5619e9060851325843098b0b0c49094e5c788d9155507961298bce834b077c44840cf8f4e19445b687ce814701bc08380170ace028c1cb83c90442463406740a380de2a7c00b8009132e0cf43678881114604445bc850317d22f542e1909680df00c4004833d00de028c246814303ca077c0d2828883cb01bc051848d001200ac1fb841913b610943af41a5834a0bca0a1c017001204442ec84db0285069631e837907f21e220a1c1110a55028e03783c9091901be0188107002e123403781430146069460d81df0c7a0de41ff8788834b1234037814300120ff41ba41278bb2136c25740a3805e00c40158393022200244cb833d11460b4c05181df06f20ffc0934143805e00c4246802b00de0e4c1b980170222265c083918d16ee0bcc5bc81cb06b501be0378107044206940a181e50f11050e00b806f02860bcc0048c1b020e088408881e7034a072c269852b05aa1fa41bf437d8b1a162c807437593b613243af42d5867a00c411f838909321a2c3418bf90df61b245c68a6115822e52110c567160a16a20f2c63b0c720dfa0d2c009132e0b4c4518031067a050c60d823f030b1f5482241438c92253a037c10706fa050c8c6848d030a01bc46a841f0925061622c8c9713b61d7a0a1c01706de0df40048997020e0cf4451848d09ba033c1698991213d033e1b7811106fa16b45bb85a905e6141c1048205019d049e5bc90988147228c327846f0145041e00b8107023f33ac5ae4107802e041c08f84690062104c0938143220a) (ReplayFast.packedGroup 6 0x241c2811e80cb265c005830b000a0b6409380650222025c0f680c705a62f845f38b97137a157c3298c631876334a063c00503ce07b40644097800a01940888127132e002c185809705a62f845f38b97166e15e406389bd0252089459f8c5703d5031e2de8997172e194c1df4097800a079c08882d900160c2c0048a9f13660e1492a801f195a01bc5f8814f0a12273a032c337000a079c032813f0012265c005830b17ce04dc5f0855f000a079c16982d9172e2d84329841119a6025c112812880cb049c005830b132e251c0ce8be7018e2cdc1698be10b7a157c03289bd025208942ed87ad0f7223f209fc3a70ac904de00281e705b2002c00483850f3200fc04b40c7800a079c16c8009153e26cc1c2805313f200fc1d0810b018e12ec91e85ad018601c40e441278012002c4cb830b15f90016005830b132e2fa40028009132e002c18582d3024e0cf445185ff238a0d042da909e824f265c005830b17d20024005830b000a049c0948225132e0b4c4c88be717c22f544fb87ad0f72183a094c1df05b200240de832901820ab4118826702e62ad2093c99717d24714328899713222f9c5f089bd15fa32cc8c840e795962bf454a91470d161cfc37d834c80c307f40de402b8202300c0c98324800b0024005830b000a0184088864f132e00aa030c00900160c2c4cb80051146251c5658afd069e2a52011d163186d001607381df0012265c002800b06160cdc16c884f026e049c088806100460f2448e822502522f5423c8b9717ce2d945d68d110ab6102c55987708253265c2838b790a760f6402b8f72824f039c0ef82d9026e002c19b8009132e00141858127114a044c55682810792159c1bf891d080a08948e28cb517cd049e005884f01ce0b64004899706160014094891d0466049c1848a8f171616b4107840300a611e41de4127932e049a09bc569046904a600283c901ce077c005884f05b21a24004899706161974094820b0b4e167c43e8a2f0932441c025826f0bd248645688b971806147c09383a50aa9049e2838126825300141e58cab000a039c0ef82d9066e04a432e821d04ae3672093cb79024d04a619486a311060adc0864127963e015c77f40e780160bc4073411f932e26f45658be915fa2a543ea81b0821b01b410e40e78012265c005830b01924714328802b914600aa063c0c711d646ac6208a3102bd032e0658133025e3812065ce2702623bea064c00905b203240638b8a819300fc2d680c91956087204bcb61195a220c03680c9043900fe10085d1037900ae0158a94805f14e406b402ba28e1c9c6248aca802f139c16f4005801200ac005830b002e0b64002899705a617fc0b3853105e204341838ffd1fc63df40968ea91b7a085c0388eeb20aa1f4407384a4800b002c185802b0a6200244cb85ff002e0b4c16c8de3005e3aa46de8217042a083c77590551ffa40a41838045035a00147be807103ea1f44252402f8056002c1858997166e0b4c2ff8531005e42a401f8a4f097a049a01fc3e10a7e42e2017c99705a617fc1ee86c1217100ae334802f03be00fc015865d02220eec1da80310bd2027c1158690805f00fc005830b001219744cb8097007e1974344802e812f228c19e8313005f00bc348403f80560444005830b0012265c04b802b0012002c01f899705da077c088830b0cba1a2419b80610eae08d40118509166e09ec22d91270fda217c2d38b0703a100fe0158009132e0444005830b007e025e19e88811146094a01fc02b00160bb4004899706160c1c01f80c90762025a064c0f11002270c1644097826e20ac5e88aeb053e26a201fc99709a604dc5ea402b801600ac0c4811f0192077c176803f16b6025a064c1df04da2274221820b01e20ab45a28ac6812f458c10e809704ae312a01fc289005612f4089800b05da047c0ef810b031206cc004830b132e2cdc19b83070f2a2d6c11a8755007e032c58383250646057c1198815171608bc0948bd50192139409f412982521394382412980ae3d5208fc02b0312002432e802f15be09fc348402f888617aa015c00b0616265c0178289025212fc2a9811f00560afc59b89e903ca3d7470883dd1ecd00ae00582bf02160bb4178830b001219743d5845b0a2600ac5188187067a228c0b18313033221f40e8c2b70439061e0af8c13160d04a631d864509461eac5e2845f0b51047e005830b132e0a240048b370cba0bb4089810b02520cf4451811f030e0c4c3ca87ab0a26086c51980310b4208fc0eb41298512042c00582ed05e200bc004865d0d120cdc0948691097217ac21c81d102be23ac18c821d03fe21f411088a483af27a46c88be680df035403784b283930db4004865d0d120cdc0eb887d0f2a0f340e4823714ba087216ac1ff04390a26005830b0cca2a3c0938509081d094e28483b1072104fe7748fdd20a642cc7fd90c102fa0d2413b8455027d086e13d84bf08b618ec5b942198c8a18ec3eb845b0b6507964cb805683a31a442a984390a45015e0918a94807f015c01f88a481971f440378490805f002c185802f0a1614c45878a4e805f19a4005830b0a160024017800b06160742017c02f0222002c185850b005e032c24641d7866e2292065c2d9066e1a24005800910060bc4065810b02261e5409484bb073a10f445281ff039208dc10e83190592))))) (q (q (q (ReplayFast.packedGroup 6 0x7162f0847b146a08ac22440f580f611340724027838a03d423f802704660ac44c0847102b20ca44648526846702642f080f50466071423f80270c3a0ab41948981052e08748f188b108910ca60ac89fb14c50ab6241832b0532149c0ac89808467055c901421b855a2a020e2c0f50d0e178466280890a421a4431a832881eb178407a81c50d0e1484348865d0111071623f809901ea17845628a170836071435440f58bc21a1c34886330a46298c23f8832813310442f086870d220dec57480f515a2086c11982b90c6a03d42f0826b06460264195861c8823086c1c8c5e10d0e148420d86910c6a25fc192832909060d42119c2331301086e2088cb71ac6148c31984a70722027410d439195a2178434387d307222602208c0050111068e90f81a30df90f2607583c8881f065c5d4404380862c82165cdbd164107c602580fb02e6045200ec031003a07c2117c2cb045d08b6071822d00721d621e9cc9b19963a22081c10124ca040a1e5c0c1051a25a218fc31f123d0f26223895f17e503963a380e50e190ef645c853a8207040c292431b8a1e43d208dc0f9008a046a034c0691f3903fe08c811501fe12fa034c0691c860afc78c812f19ea402a08dc005023501a603482bf17c902f62fa871913760b3c05e8225063604f443f43bb832a20ca1d5c66d0a1105ee0bd8366874b21fc03f80fb03c60eaa1cdc689236e459a14ec6550d161bec68e81cb085a1ecc14e822516290e5e4cc86908727293422f88de872308cc135424d849a1daa0b8cd23033e05c21c4c65519a6189c681437fa53a21da1bbc211220909fe13f8d9a86eb1394266435b88ba22b21a7c4bd13350d3600289ea845f08bc50d434b93ba069c506401b80362d521a4c9970b990d0e3df8bae80fb0cac03e8bae867f265c54843378a1e14ea196c359047205d20e1c1c30be9089e113898b0be90c662ef83178d0e259a189c4df14d213b453c430f9e46158c88e405f80be01ec22691da8327243c0c9819f15c10c2e488819f18662b8a184ce6d1ce2145470a4307800a0c3a179c12f026238ba136c26d07b60fa471542efa1b6188c3c242ed981618fc57742ad839a0ab216fc33d01250b760e687dc85b71fcc1e642b78caa45ea156c00513a1000e071827500050a265db8f3b09823cd2065c0cb10e109fe69f88b684db3f241f18e2884bf1a2419e8093080a0c4c093858884af03043ed425393aa0f42054c0a9118909361d386fd0af908fe3e18266846f092481641718dc605c211acb1f0aa102e605c89b8846326840cf88e8845f28a42da8a208457013446042218a261ec4224421b805200ca10cc8c1089103de25080f683fb01440f841f581a2034c30441ef91ee1be20f6c92f0e5507ae929873c83cf466c1ab41e581f2026a0efc679065100be250802e83af42342cc901683a301440e4c797022906c62ae86f3097d00a601488bc833325ac33e4193868e26fa0c8c6571ae1061e07d894c805f33ac29b802e82c7239c0ba415f9a523e2a0a1c29906b104fe5cd85f6826f126c3204129856a001a093c879078a1f3a08fc19101ad04163638d1a812f32b404b81048227013412f410d8cd6199c544410b9f323c540968e3e81cf03c424740c98c1a0932063c62b193502fe328916081631a2462140a7822e02c2050c6510ef501be68f821c80cf45cc5c1402b8d56012c4604009834e0022005ca7f0b7629f2004c19d11c10016004800b0056001418581b4800b019c004802b067a001405085e300dd02864cb80090056002c1858acb152a20940a1406f8cba331455b8a590125019e004800b061600ac4cb88a3000a049c5e08067044a1fc43ea406795962a540d3872d219501962ba8912805700ac00286891b7d00ae19b8005005601940f3867680cb00ac088800500561974344801f00160c2c8e281ef00c312141d8402b800a00ac244800b061611ec05380668057002c33482f1000a00ac16c83370d1200240328b6100c2200c30d821c80c314440304065882201bc04b8914807f32b404b8af280571a24002865d216e001432e8d9d0c2e0014015801f090a001400482d9007e00ac005830b003e246c2d69219066e04443ab85ab0a1218ec2aa882309d100ae002802b00ca077c15c85e304de122423d8ab480cb00ac00282d90d12002c1858009007e02842fe85fb037a241403286a50d42019e242899700cd02860158005090a002c178800900160c2c4cb802b000a0b6401f85ad079612240328113014211ec033c9bd132e019a032c2d9066e2d846568097110607ec086402b800a0b6419b86890cba00ac03281df0572178c1378dbd009608742d188750b3a13cc517406580120b64002802b0bfa06f4344823b16c2185c401402b800a19745a5800505b21a24004865d007e16b48e3802b1236019440185df043202fc0638c0315e6154c51840c781a62a8404b40bf897e15743b3409781a208ec351402b80120b6401f800b00ca0bc4005830b0a16471c00285ad0012265c16c83370216044c0158a3117fa25fc23381fb116100ae2858b0f0056057c29d83d9017e3f6c7b98071025a3a82032c00905b200fc2d682d916c22a3c03783cc80c7069c031400580160c2c4cb8be90012002c185899700ca228c19e800503ce025c2ff82d31b3e047c2f380e6812f0194002800b0616) (ReplayFast.packedGroup 6 0x140e2814f02fa284c0b68ab900e604dc38c417d8ca6001415b8d77085d053e5698bf8828f000c07a84ff045503d62ef825b00be28442be80030c3a0bb40e28505028e1ca437e82190f0d037656d806316f5017e00185df07f6187422f81c500be095c304405f80060fec0e283ad0a09000e2ef861d08be0bb40e2860b17da14d48a09105042a18ec31c8f230ec614fc11988df03ea1ca430481b3230209c4001805f0f0e29bc585405f8ce215b41eb827f05e6173c381871100be0c643a3828880bf173c38187110afe017c7108e231856311202fc71102fa1d1c06e8e6300be3982001c5df0a6a450431c8f230a7e44145f682150c3a07d48c087550366117c46f82ed0ec6081c338856d0c16077400188c3029e0f5c2bf8e651c5a3a6c07a8e92829f177c30e8535038a1ca460f910517da081c22f88df042a450431c8f23036614fc00180050c76051c0f481cb241e1e1c1cf8a6f0a46046434b88790bb20cbc442814f084d0df67728e7f0afe426a001c003212d04de333813686eb27bc5184339934e292c375407395e22b0c0398819151501ce0e28a7319361c9c385871b0e5e1d0403991c9131226720ebc37d03ad044e84d85491f8903a608980e9195e1612072c3e307b63a2a03ac07501c90c7e03a8a70860301d4180401380ea004a163c07523610ace03a917e85272d9c32f4251800a20ec5044241848e092c7f4419b833609241258d36833733bc1238cf281072c9c32d87c680030afc000404d86b21e2a007c09b02310006227845308ae00047b88f7710623da2000c44f089614b40078f431ed62d3c12183f500023cdc64a80831ede066c14982991e5a3d3c1238eb70ec601347ac83c907d20d646ce88788337090c1fa80011e6e020c7b789051e5a091c75b876304a23d64305812510ee180c78f86af0b0e2862041c3f504863c3c12582451d6e3cb43b182c6800332540008211033621b42cd82b2801f000422982430106003c7b18c911e82090479a86ff0c3208447268da9160e0fec34885810bd509061218240801f090c41888291d72003c79c824704963cbc4848f1085e32c9c1788a5285f310dc1db42c78ba60ace7878f590b023dbc1f4848284a31d8c7ac83f513ea3dbc12883cf006224fc002913884830904795890910523c341258eb48483090c12382451d6a3c34026824084a321dc1f486b7166a1acc30585870691089e091833e82df393c74b85991d5105b650986730931053e43282ea823f117408f412b81a20ce40a7815b02ea2afc6478326819303241134079888204bc0998e1280ef310c08c809f133d00ae1d685e50b0a068c49f8391005501d64cb807500f20dd40b7407580ea19542574075927604ac43980790ffa01dc03a819d02d901e603c88d0848310ec5f9407b832e150203cc2b302de01ec03a80790d121a1c4448241189e094462f42419112245c3438689013e0b1c18f8241012603546d742c79112461c03d807918fa35249378d391a9d0ace03d807500f205bc444922f05f2313a0b7c005058d04ae09588d1183e140427e802102de0b2c03d8079058e1a24343888907e61054128d1cd056505be09588d102de307c280802109a609421bad0271111094632b8251156e01dc03a8a9b1a221fdc373877482df04ac4688c1f09fa1404010807700ea20743fa816f10710b1e128879e8257229c25888d1000a0b1c259807b218e1e0c3879117117e12ec03d849f0a5e04ac1ba88368977307c03d84ff025620e2259c07b00ee238c47942c7903e12cc42d89030e620b1c2fa44b3903e12cc445868904a2200a259cd110eea1bdc691883c8963234432b8ab7000a0942257c005104d129e4cb80a6808f03bc02342df8d120b7a252c3071f7601964cb806489330b9c50944838ae22c92179c8c302e30bcc0b84481932e26f223bc99713710c9624e832488df119c39c446b8182499a0b8ce1102663c0a0afc15f2255022e045817082c7058c1334465800a28aa1e6c9d50799087e183821e85df127c177446184ce458c10e403f805a042407e803e88ab3d7c747812d1f9d002e00585c1024616da005c1230015110e2e08be0888338c45808f04801300244b888d6887b194434580a10dee1dba0d7c273035e3152208d0ed05b90e6e372868084db09b42084027804e2542159c68707350436331810c805300b40144261932e28a204bc649012d06161eb818480cf1ffc03341db87ae098205dc0bb056501ce0ed80730dd6333a21cc67d0c6e328a18bc0ef062d09362ef824c885b0f3c3a985631e450db633691590a6a177c7e58c8107e20db46134425857a2b6220fce1707b6386220dcc351b820f746d8441992da1cec209c123147510467ea8fcd07ba38ba1cbc64d13a1086e10d8962825704ac3264027804e30021c8c4a10a4a01448ec437b8cda1082194c501183d0c5e05680470b09000e848904f1cfa4224809844d00050ab67aa908d098a425a0e2c5df062e0ab424281c508fe00145fa855486333b1476084cb1d550ab62ef87688457001408c41c58bbe11fc32c84770b1e065c1cb40a9932e02a20adc33906b10266016815a804f02642f08027038a1a1c0ab86910c6a1cca0e2c22b07220712119c1b9142d071604c8319004e1a1c2f08cc5003a200c0e2422b804e026434385e1198a0c6400e80891aae)) (q (ReplayFast.packedGroup 6 0x196432b822f0cc636ca076c347001a002c31a865717c21b7422f832501da35842c88d1881db196432b80e310ee1adc8d782ab054616d413b827303862aea03bc0f3011a01dc007800b0cb2195c32d83f5185a35a46d580e310ee1adc8d7820705e234ac121827501d903ce046800f01e6196c59380f917fe04bc60240f38016196432d8131040e2c9c17880f9048631fc63c827501e61c4434d8877026f04c464640f381c6195c076c1430545023603b800f0cb602341fa8c351bae2c9c07c8131193d023603b83d7001e30d46d88dc100760d840058d6f01c6196432d865d040e0bc408c8d2f164e090c0b3882d01e61ac40b286bd1aa2023412c8c6481d318c4316926c80ef03740bc845b001e1964317865b0cba2c9c178811900ee03ec28e849081c3196432d83ef0eb502a632b82d2803b038c1bf88168017002c32b865b0152038406e80ed01d2007423487a9034a3082074c0e901da007400586590c6218b432b85af0c3214c2074c0a901d103b6054816c803b02a400e80e9841a082c60c401d81da002c36080ed003a002c06e86590cae03a429886dd05722f842e289a481d304dc4cb80ed0152002c32b8be10d8203a2076c6310c5a16ac46e868f001602a432c86570cb608341028c39186a30244cb80ed04420ed40538c2081db265c054800b0a2630a432c86570d7209546108c110ae217545e640a9830e002c06e86570cb602a46e083e102dd02a632d800b01ba195c1f583e30a1236ea00ec00b01ba1964318862d0cb6197412180a9003a084c51a820513060f440bc40a9848602a407080ed16b6063c610800b01ba195c32d8c35034b0f942848c2c831f03b40c3cb5b030d06361f58b70830f002c06e86570cb60ec428481859b5605fe1f48dd682fb00ec01c8cfe81db038400580dd01da1d8c0bcc41b029f053c0bf8c24829f0f6c1f18c2081db319462c83e317f50386106821701c218b431885af0016196432b814f1b090386078800b152d02a6054824301da05f400580dd0cb218c431686570cb605e40708da507d20f946128dbb041a140c2d7853108fe06120bec0ed1b8205e6143800b0bba1eaa0b7c5091bad03b600580dd01da0f8c1ee80e11b6103b6076816d986a04de10b8d8481db002c06e83db01e203844f88c2081c30a1c005865b0e0208ea054c0850016037432c86310c5a195c32d868f01520ed411080e101da0f8c09b820d0b5e053e298899717c2186436e41379822092460440a9810a002c06e868f015204dc11080e107b603b209bc00b01eb196432b865b094d03b668782491aa1038668082491a8902a667f82491a81002e054800b001a3612054c00b01021a3c31a8987001a195c1088d5118ee02a2007c0f502dd002e32d865d023203b410b820b01c2301400786570cb604dc5ff812f185a141c60686590c6218b432b83f5090a002c61240e181da003c10586590c6218b432b865b01c2330c09b8c710262337c28383f5090a335c005c5af0b22002c5f040e181da04cc09680e1001e08441eb86570cb619748df8137193231d428388510a8e1ad434c814f01f605cc1a78c3d08f232342b88395223a32520a7c0e102ce195c63681790352050e1a38306826f196c32e810103c9003e32d865d19ce053c64f8101001d03b6076813701eb196c32e80f5031a003e07c800e826f3614318862d041a084c0348cf707ee35ec2c885af0cb2195c5f084e71b020afc1ff8c851af2048c2b88a7c81db195c6c2814302de03b41068069132e2f840b68136828705bc0a186310c5a08344a1880482df460407a416d8b2216346bd84691b1104de318862d066607ec06b83cb026d03d607a8c84829f04b410b8c34828f196c32e8118828718c431680d5079504de31a865705160a1c146832311460b4c6d040f5983204b466640e9981a30942cc8c3881cf134c48c40dd869a454452a40c5860e088a057c7770e4a0b343108123060a16542684073a17642fc28a8f908033061c0ba4015851a050a001c005000607144198073000603142ef920f038a066423d86e90a7627bc00c80150db20462039c003032e034c1b6865900e624fc47c82f480e707142ef848f01ce255a038c0af02dd017e0eb89e28007177c001807300e2017c1fd858480bf000c17685df00e211ec07483d700be01cc338856d0c16084410991590c723c8c1f88e6b20d615fc76e40718cb201c434382f50006177c0398071038a0dd428240718bbe0db4360805f241e000c158820300e60b1416182ed038a14144f2807106c60afc052861115ba084425e8584814b3a547b2812d1fa501ce1bb8bec80bf017c00182c314ea0cf202fc5df0006017c1088bed0b0a0fec17685df241e000c02f82110b0a2fb410b82b106da080c16282c30ce207142b6860b0a0a27941d680a513de28c403991ef024d01ce1e0807280bf037402f407381ea0d8c0d281d70c2201ca07aca3906f903768ac86391e4612f488240739cfe0f8c84d405fa2b218e4791910507f644140e285048007177c001805f08020c5a02fc00300be177c1fa861d08be2d6c7e5842c80bf177c02f8cbf223a000c02f8073038a141400282ed005501ce23d83fb061d017e00185df241e096c0c7830d09a6071432c805f0b0a15f450881cb0c8a155c2b180f508f613fc0a38d9d107e01cc2ec80dc80e7) (q (ReplayFast.packedGroup 6 0x2da401c404f8072134c06e804f1842053c61a404f8072003c32c86570cb60ed423f8b78807300e40278c2c8073000401c8055009e1ed46d5405581ba003c07a847f0a7a05fa01cc0390083037432c865b076a0104779404f8cb60106000865702d900e600086570cb600e40b68dba8073003c23f865b01ba0f8c20b8dd68003003c32c86570cb6013c00080dd0072010477983b508fe2de46dd83e30321010601c800101ba013c5ad818d030900e650a8001801e195c32d8b89001e00e40208001001e013c02c860b001637546b48d951b76114c03a8cde80830004007848900161a3c020861d1b82377402a84cb193d0106000800f0912002c347800d0c3a0bf40208c991baa01862658dba8003013c0078001007232640968cde8003003c005868f0c3a0fbc244804f0c1601540008d6b1b5a37746cc88770d6e46bc3a38ce280ab32e417e4001801e182c027848900161a3c30e805519a2003c305804f090a002c09083d70316018401d80811ad2038c13b8b1300020c7a040c00f090a2da2030c3ef0cae196c5bc8daa80ab0fbc02a81331b55015600581331ad2375c006887705fa1adc5a18d94809f003c32b865b00822e246164041801e00e632b865b00c22de2007c00b0cb2195c32d800f010202a40598039008230546168107043a013c5818c390c1a13645e8404f801e002c040803900823054083821d0cb2195c4cb8bd10c1a03cc61c40418152002c02081431ad10106007800b043a013c05983d7001e00e402080e3010201ac35b86b3015201542c38b0301b618346898db50ae2139c2e540db8b0e01de1eb834880ab02cc1eb800f0072010404086590cae1974117899700aa183413c8bd10be62c4a02ac0810cae196432e822f00aa0ada033c5b50885015604086570cb219741178cc1001e02cc1eb80390082038c03586af23c206bc28880f31aa9013e05983d7001e00e402080e3010201ac35b86b3235e02a42018d091b5615c402a804f00ce18344058dd880cf0a942888d4a809f0f5c2c38b030b9218346ec40398152013c0d98dc901660f5c054804f185a002c6b4800f1a1200e441686af0d3a0fbc6dd805501020d9466a88af0b0e03cc6ec404f8cb2196c027823d0cb619744cd404f809e0594007808101660fbc02a80e907ae003400586590cae196c215847908da111423e807702ee036c6b08cf3007221ec26a85b500cd036e03b80db1a02311c2268037063e335413c82770b0e13046898cfb0f3a342a06dc039105a1ac435e809118b233542c3858b0c0631a2027c16501660f5c007800b009e10ac21b84451a0a359406d8c5c809f059408e804f0266336a08ec6590cb608f40b2800f01660f5c32e811d00ee002c0b3816f1a0a359462e885124a605020b7c6590cb60dbc6074165801e020405983ef00aa03a432c865b02ca30a41b78437181d03a6318862d052e16a4074416582ca02040058c15016602a41f7816f001a05c40758b6f0ec6124c06b81670486151c60285550452065c60e4171801e30240058c150cae196c347826f17f6092c0d5416581660fbc6128365015205bc0078c090016305402a83d7010210ac2228bfb01221afc8eb8c3f169230e42c382970c05053e1f283e9185902ce04086590cae14c4007800b043a07fc11180dd0152196c32e878b01660ed413d845b0922059408c40b3801e002c04086570cb2087429880dd0cb6197405985a5173e053a059c0810cb2195c29880dd0152003c00586310c5a1a3c2d4899716ae02cc278826f185a1ae40c240b381ba02a4040800f0016196432b8b57016613c46848c2d1ad2092c0c2844518c1059600586590cae1a3c07582bb065a05944cb80b2815302a450a4107981215c461040a980aa041c05441658016066c6288c47048a3132079c29710d102a61fa8055001e002c318862d0d1e16a456a800f01020fd402a862d0c6216a400586590cae265c2e880a881d3195c32c800b0d1e0a3c1348997015335340548d731a2609146aa4055801e0152040c0f30102059432b865b01d2154c28340e987ea37046ee84cb2326327a040c0f30cae18cc040845908ba11cc291899707b23772040cdd7186a03cc007817101020f5c0058d6f1a1e100c6e080e3007201ac357869d169206cc6e7408182e230d407983d702ca003c00583ef1ade343c02080e300d61abc35891a30d7a0cc469780811aa208b440581791bca17546e74081852a343c0058d6f0d1e06fc04080eb19ce09bc6328239028205a465d408181020d6c3f180e882f3002c6b783550d7610ac0488c6482e3003c2c38165001608745ee802d234e05c20b7cc25185a11742608c3081e7003c50a8c351a1e375c07080f282db154c2814165801e002c111800b0099050e0058133199103ce06e800b0cb2195c32d868f07ce0f846d28d61076a11141378c590496076a074cddd0986327a070c45b01ba1ea40c640db83d6024203bc00b01c6036c628405580160872020c17d18420104604400f801e01dc103862d0c62015407085af0cae265c5f085ff011b1b7421f4077801e023403b80f3039618c4316865701d2309410385af02863032074c0e91b4a072c318862d0cae081c2d78d210287050c076c59117c103a60e586590cae196c32e878b01d2081c1178143164e0bc407d824301da147408c41438cba) (ReplayFast.packedGroup 6 0x4760338b5908162f8a07bc3f90b5a19bc07b8b30823710cc25a41178296183422a410d89ae0372083cd1109b61b5a05ecd250179040e0ab81550d5a026a076c5e301d9039608180e50a2a107a072c0e51d29040e74383db1d2101b6036899e8197032c149861504523f4477e81311c5503fe0e684108003000409f40f7800225ba07ac0011c9903ce00082da81db000455b40e9800224ca071c001216d0386000880e81b7000449440cf80024372064c00112f502ce00089e6815f00045a540a98002367204ec0010381025e00087d280db0004132406b80021a4201dc0010c9500ae6438997000a01b401585e500760e8c25f80ff0c8a36e2015c06d08622f84086802b04a201ac01d8479012e134c04e8a791a46127c0578718813b134c036802b04a201ac01d8479012e14bc059854b039616c43c8408f860e1d72036c02b04a201ac01d8479012e282c4ea83a3011e17a435583d900da027426981ec812f284c477878113ad023e06d82b6811b086c2b782d68103284c4778d4713ad00ee23c81a3132e000401d811100560cec505853b057e01ac1288081193a1a4201dc3a3022200ac19d8a0b0a760afc035825107ae265c5ea80811e8e3d6c01d82151e2615c47bc403b82ce10ac7078f5b0076023c2238eba8103104c4a087e519821c3c1cb40758002324a035c00100d611e4649406b88f2265c8f785e500560f645ea865100da134c035406da28e1e445e0915f128d01ae8f7802b074617a425f809700a3001400d402b88f601ac0158431010201444658405132e2f544de80050be602a2028c02b086201ac040806d00a200140e4406d980e134c69d83a300d6020460384fb005610c404c8005022a012c236807500da087410086050ba2040c0678bd5011a032477a8f9b1f26183411340cf8cc208c2064c3870ae211543068f331f5604b472f408d917626f203ac081180e13ec035802b08620e8c676846d000a02341838065094a3ecc7ca8571132e01d2046c2c106660abc24e8159062902063438c4280d7000434390dd132e301c27d8c5b003e0444015843117d201ac565401d9c1e3dec7bc8f5b003a3cea03dcf531f8604b473f406b945a2f544de807b17cd00ae01581a30cde301c00284fb08f601ac00f878d01020004084810f180e13ec2508ced0d0e11b420080c902a220cc1998a31043a10740e08032810317fc4cb8307019d01ae000868721b900ae000866f000a301c27d83a319da1a1c4ea801b01c600ac50785e912de01ac3e1914b060e0de2015c0010cde128434383a3000a00ac2b5864b12de006c171808d0642233c036878d180e13ec071847b0bfe0434269810301d22f8416980e10102048c7828ebd1e2e092411840e9941623fa046c001000a1a1c337802b12de006c250856b0c960b8c60384fb21ee14a407b84631192034418a402b8746301c27d866f01c611ec00289d509a6040c5d085e5005607a410c806b08da20cc30088c91a7603441e381c70119038e00080050d0e012c0f888cf01ee283c89140e184362a445408bef13a1036e8a8821a819312840ba843b0a5102ce1d1888c8153289c50d87f9196902362ff82d30faa020672d8fa7025a3cc203dc55b0bea1c7c14282cf039a032442340758002282c50d89a917a22ec4575829f02c2069c49a8a0319262aea035c44908022b22034c4e301b9018600085e9001e437404f887f122e45d49158c4a80b321242464055914218dc33f404f8936194c1cd8d10809b16f406e404189ea037201cc5550256163a00bc38d01b9003e0008c128017001450e4001809a000401c83f711ba002c347861d001e195c32d80170e9a02341078d891ab218346c2400f801e000432d811a801f00e400086590c6218b432b8041009e003c6eb85310b56083c6c0400f8072003a027c04100020fdc6eb80391bb2195c6dd88dd0b160d02020c04100720004005868f0c3a03bc2a987ea80830004027800101de32646ea806107ee2a5a01cc04d132e00e40008041041e01541fb8d2b1bae18c431686571b7616bc07640558002013e200804c8083134c32b865b0cba0464020855516f10136000865b0cba0b2c0a34041807200040058343009900e632b865b0072141c5b48d8080730004318862d0cae00e420083f71b0a36046bd804100d216bc2c88a8517c1010600080391b0a0ff46bc84011b02196432b865b041233dc2b884e71bb62e0a01cc001007202b46bc40398cae00e432c8d850a62000407780dd00160f6c6bd85a50c3d00e632c86570cb6121423f80dd076a35e44cb8116801f002c5b540018072003c242800108ba010400586350cae196c41986a9119206541ac804f1b1e32242628b891b29013e32b81b48083002c027800108ce00e400786570cb61a3c30e848509120fd40208075185a2ffc60e8059181a0bec189404f807201041fa83ef009e04dc020803907ea0fbc027800b00aa04c463f4055807600e41eb80e300aa01aa03ac29900f5015635b804100720fd41f7804f00aa0166007800b0d1e049430e405580aa04c463c4055a35e038c007860b04ea0aa41a381310f163212027c00f00161a3c30e8039091200043058dab1ad2375c43b800d0d6e0cac8d78d950e8e337a020c001032a00e40078485106500e601c8055009e003c23f8040807300e4070804e80ab)))) (q (q (ReplayFast.packedGroup 6 0x2ecc368881902cf24dc4248abc829f015c5788a23176a20644208ac3109224f2005c00b00e205048e780710282002c1fd8bd3183e2bec32888e5177d05061d3874281d3002c0748a9282370c340db40e980062a0c545838100ae19f431b8ca301d203fc4b240e9800a274a005c00b01d216d454540e9801603a41d38a8281d3002c3058071009a12341d68a7c8017182c038800b091a0eb4097804d1791002e1d3800b0b6a0014065d1511445002e8a8800a80f301e42208f77025a3a92038c071074e032c8a880e9001616d40028a2281d3121423240cb80e20e9c2428a8b150616d454940718a7e046c3348421057e18dc25b84fd0e2600140068071038a11fc0d88b390f4a2e643de8763038a04a409e80cb0282272c53e895d01d2073419e87cf1fed050602b8133139229144ad8ee71d2604b43dd407182360afc33484fd0a7e01c45458129827a048c065cf6302a23832038c11b0e261e6c27e8497009a015c03883ad17a501c65128057009a19a4248837117a601c40a7858b02a23a92038caef0ec60afc33480050a8e14fc5128491018203c41b887d100e215ec10e8203037e006c0b380ca80e301340068bed241e081c3de807100be03ec0a08f8d1fa23b9c41581690bf1046e25e853f068205b402681c5132a046c002826107420ecc0068129241e0a0401980fb027a04cc02e81b32156102c08f4129838a0d0429f857b0bce01743b18477027a04cc7fc8ee7049204a41c4416d8682015c8e24165838a0eb44934163815a058c0b28e6f02a22d6c8344165815a058c0a0814f16b639aa0b1c0ad1ce612f483a815516b641aa0b0c509075645620adc039005d03761f680dc82b30f0c06e415787ba03720aac3e101b905461f180dc829f0f7c06e414b870603720a3c3db01b9050e1f480dc82830fac06e413d89ca0372099c3c501b904be2e180dc8243149c128411f8a520942082c15904a1040e0ab825081331a1c128403f813200fa07bc36f05f103b60088d8280ff01fc08f40eb80060932072c267026502d605a80e51da2091476b40e5848208da070d097098a3d5206bc38b01b9033613680dc810b0b3c1668084818f033407b806d04fa040a05acfe91d8e091c7f740938cd6031a018c11d039a0482012c5e301ae02d40108119000f00c405a8021057a178c0128ca3015e024c8b6800708fe0ce2049c09308b2275447c402595ea02d454c80ed004a24846de892119c20af4526821d08be03ac0df8262804b2bd40188583016a2a6407680250522089412880dd05da471467082bd039606e412c821503c246845268281188617b483884ef068a0e4c18e80e100ba23542ad81050bb61ebc3848c7307020fa407240ed95ea160c1288031016a0af42f18cf904d608545268425087641c462190270e4502d602e8a4d016a11d446f8af481af006403540b585da47142ad8485149a11ec2f680d7006203b4128833b025e02d405440d78bc6122452685fd19c211d406b82bd08f6056c19c40bd93aa212409e80a7017a43ba09ec031027a1b1409fc031036a43bc14e80a6827b02a409e82ed1416025440d805d04a20cec153413d80621b1209bc6ad04a102064cb8080811b265c04640ab932e02aa099c997083104c64cb821a8173265c05c412f932e20ba095c997163104a64cb82d2824b265c57c4121932e261208ec99713e5046e4cb8b62822f265c4a24103932e277a07bc99713ad03364cb89d0816f265c5de40a9932e2d92053c997159502564cb8bc0810b265c51d407d932e251a036c99712a501a64cb88ee80bb265c5f340578b72037201dc15504a100e62508250806b0bfc01d40318032328a017c52304a100b687b8250803b1784675835706ba12a414581ce8033006434682b5003a0014134868906b2247c01681f6803b006434682b504d24964121834708120da41ea805d04ea06b40bd8359241247a4159869f0069006600c8213042a0d7200cc14500320ad41ac40198d0e1a24121834700320d4c103919302f6025404f8259081202dc90091e9241201f4214801d0c162354163844f0829007605b83470dde112c159401185da33ac03082b506b2004400e89ed09f6043c0cb8a2503de121c2c78351005a00c444c8173047d0076008801d018603540178251056a0d6406680a9144a308c186806917aa018406e800519d6235422d8b65007204f40ba8b1d04ba04241a781de80730e2c1778be6803b308c186806917aa037415a835923260014030801d018245b428e809522d6038c07d840f02c6040c01c8be9042a0d3c2e1814b07162d9200ec011056a0d6403089f1003a038c2c188d522ea17c412881970e45007603084908023308c15a8359061a0014030801100d20ed416580a7081a038c0368163012a12441868509144900464cb8c23061a00442968b970fc22a52008c005090a0ad400882e500da0184611835923260c3467585551702134c24384730dde1274230821d010a0a541819233119a094400e899717aa2fa45b28057071e045c7c285150235015e5558cc113fd00764cb82b506b2121423986ef068e2e040088c232326007418680568023004420085548023308c1078485056a0d648c9830d00c200440cb8129000a33ac07b830307ee242c8df8b31223a226c128899717aa2f8416982f7023a2cf47be812f2181) (ReplayFast.packedGroup 6 0xc3400a8c1f09a6246400e80431246005400e801116f601e432a8c1f09a647aa030c2cf059a28f2021c043184601845dc8d8280870d7415a801500ea054c00e8d5f00c20014021807118a60de203ac35724d20d72030c01506ae0d741458077065201d49198015003a001403b80610ee6357c60f809b00e2294c200837880f3005403c80e7183d01f60cf810713a501e6002801d140101de00a801d183e00442824071800a0074654406f9abe0052010c74902b5007600a830d06ba005460f84ff058227c400a867f00de18dc1869117003a307c27f80210e26006c1bc81d1053601a2037c015061a308a01fc10b007e050c0a38e38803b0054186801c80b301d402c401d802a007460f84ff0e2601bc82c80971092095c2778d6680df005460f84ff0e26123424a807503cd007600a8c1f09fe2ee400e401982a20062036d105002901a600a819900061232033c003222606c2032c09919450176328889e80ab03448a740538266013406e4015800a0054877403f9f2e38dc0968f0a806309740ba402b89d60c9a014c1030241009607d81488047043448c401d93e20512008c005002243bc0088015a2a2028a008c713061a0014008867f0c7204645028bb900aa03ec076401196760ca4389830d000a005400882cb028a01ac00e85ea80333d5c7da40158e2608aa006cea70506387a005c31102a202d2003c007001619b425e9140800f014c0028015075a001c0058385074e20d458383a1001a006407880ef004a00cc011803f0689008e1d3802301e20d62012c1d905a9008e18380248033001c00a83ad074e002c1c2876307420064006849108b6117c2d6874f03fe17440198165015a008c19184bd02c6082c10380e50c2a330403640238016116c22f85ad0ba21d3c00383a7075a20d458380fb2141005602e91c5004604bc1c08015238a04bc002802b005247143288031026245440368d7d00d100561f783990032121c01583fd0016003426381ff0b5a01940768b81002a01fa032c3070ac101768e28023025e002c00c839907fa003402e8065098d01768e28381000a01740e5843d21dd017600c91c5004604bc2398487000a06241fd83fd022a03ec07e80f90eba003418382b500b9019600881ff03aa087a02ec32508c1008e003835e803300640038023091a0ebc21b8141238a04ac0058b5b173a01040b4852f017e4712011c3ef0752002c5ce8381000e050400c806f238a017401580a90ca2263a00cc45b01a6001c0a091c5015a12f48c08019025e04a419f40198732034c8c084bd00a602b4005845b08be16b42c3800d03fe131c0c4806700f21d741a3820b05261834615881700ee1b0c38b400780a601c400c8189000e0014005838116b62e7403e848b038a47145058b390f4a14cc02e8023015e019408f802f00fe0804599402380ba11440118085023d01f60058b5b173a01c400c8189000e00141c084ef04ae20cc03e8345010247145058b390f4a14cc171815d005e225402e80858ab6001403280870141020600c813e80fb01c400384ef1066002c5ad8b9d001a01f48e283a1138a0e1401f8a1e80fb00141c0856d16721e941dc8533005e017432880bd00c901c600c800500160e041d6843708e211fc8e28a0b00ba156c5ad8b9d077a00bc05087e50d261f7c37680710162127c04690ee80e3290c04080850ef1019e18384bd0eb90066087800d01d6001c002800b00ce08040ff80190c6e18f4263839d00ba038c3b181fd047601c416182bf015a01f405d808b09ee1854240408b81da48cc1ac407d909246e4256832280e306f40758a0b238a031c042882109010066005806703fe00140068b5b098e00641b985a88033185c0d991ef01b60b7c00c87631295019e5ad800b0b5a117c2fe8617242a01aa003c3a70056001c00583a907de2e740028a0b238a11d4242838100ce01be0d9816880cf0174032c55b01421a0c3118030800f0ff415c8007018a001c1cc83fb07fa00343e180f9011d00a63288683087a1b3408e806d086a01a2012c4bd02c5002e0058071004a05040b683fb005247140338125016e0c1c0d380ab1f6d00a6005802500e205048e28067016e05b41a0855907520fec1fe8005141608bc0068381005207bc19f82cd01fe02e415a806f03660a840f88039023d00a603380b7022e210419f4025800a002c1a08071012a43bc0148025090201940b683ad0ed602a403e808b0145019600290ef004a12041c0802b074e02a48e281cd05ba1e843d186df0dee10d408d807c8053001400590ef068200341c086c500ca03ac0b691c507f60ea42ac802901d21202014c1ef000a00a2032c00b0d8a001403890ef0caa0d041c08065027e47140518939197a120405780a6827f01f400290ef0caa0e041d682ed015235f4240411b9092021417340e9839a0282037c1d500dd00a6014813e8017053c08d800b01d201c41c08167176a001450989390872268a0b3c14f0016046c1fd867d0c6e307c1c0816715e200144f08ca301fe25e20b3c14f0ca2002c0748071000a059c424871d1a4620644ec4169877a00ba0b3c005029e194408d83fb183e0ea40388b1f0a9e045407d88930059053e005811b07f6307c07480710006001450e8aed1766206442081668237002c00180e900e20014056811b029e2874091813d15da)) (q (ReplayFast.packedGroup 6 0xe425f8399002a044402888a4802b004c0008077002e151c19b8039097e0e0400a80a7013e021c04d8559017a0184174871f0d92001c2b9401580020afc0328014802f000403b801300ca005c00c800100ee029c009809f0a5e00e4016815b03e6014408880bd00c207e417440198002004c03b82bf09c23f6c7b981a70246016a00bc081008e18ec00384be802301dc1fe8030800319a402084bd0082006400b80290026151c032819f0022000415f852f00f5004600880a0803300a400280cd06ce00f2008c041002e00a40098547000214bc2148023019a00440d380188047001401e4011802e004c2a38041005200042978429057e00140528011118e12e401a810905c5006604a80748003001404c802102b600040468018802f010401480050026151c1dd89cd066e319c3b6910308ba026401c800301e60ef401d800113e2033401180bd013e067c0508109019e005c04b81cd007d008e0098547066e00e401d80410052001404c845d01e6319c4f880cd077a00043b68833139a069c04780130a8e0194084810f019e00cc04e88c703ea017c05b80930386008a020c08100f200dc31d84bf0026151c032803b000e011c00880412165011e08990968027004c05580470cd20afc01580810c76013e25f8049800e0bca023c013015600ac040863b057e34b400383fd05e5004e0328013057e005603b80810c7612fc1f780070559004e00a8012807b116c079403b88ba20cc42283bc802b01940158555002a00ec003802b211a0afc070403b805600c601884be802b00ac5ad8015017100c631d8080802f020c00b402fa21e005a014c07f002d0036039800d02aa00a2005c00b117500a685690b50a2a3e3a00bc2bf002d006607a848c802f0014014801700da01dc0e584d3056e2464500401780de006401481e30006005c018846b005d00c60238029803201bc018803b241e16141bc80290a3100ee0188019002e000c2f2848c80630064037806d000a01dc02e86390b020ffc6548378805f00ec3af4029840603040244019803200f401780170026069c0188a8300ae3eea00cc03d005e005c036800500ee013c5098a1d13a6280440c8123003201f44ec8f490a5a14bc47885b500520224515404f80da01dc021d1511bb629aa01ec06f000a032c545403182463be2017c05b00de005c0028123190601b4021803100e2014c16685590542013c0338077007204cc0178f40807703c403140198936371c2a64017800a01b4015811900da030c00b8553010a02fc3a9802b000a0d3c3e480f701f600ec00c8308802f02fc0368085018602c4015800500ba18e400b803d195207f41bc403da3ba16044fa899e802f01b4426855301c6302c062806d005602142ff80170079031679f906309964192061c06d010a36f40158005164102fe036802b010a0582017c5130f6e00ba05ec4f900e102ee2978012802b128c25f40118022049a001c003002902e623780148013004400440b780220d2a05ac011032502c6008825e8157004419740a980222432053c1990029028e008830a81430044480409f80221e9a04dc0110f9d025e0088760812b004466c4093802225ca048c4210029023e0088b1e811b036400a408b8022300a043c5d70029021628080148103450400a407f8cf6005203cc66d002901de27f801480eb004442b406780222b6a032c0110679018e00882c880bb456400a405b80222922029c01115d9010e0088af080630044573402b89fa0052011c0111539005e0c080170c25008606980c301aa1174010401d8022040c09b8055006200aa009c011002a2b9c0098003176619440118057176a14d400284d3177629ec509855b059a007409186d11262212455c83d30126268c24f8064803b2dec00b801c8047005400980031766008c06b8b4d14f60afc0918ca120b1008e01180051426004c53d80150022000c5d9815f0246268c2f1880323de0cbc19e82bf1915008e00a801300062ecc5bd8017000a008a00ecb7b1426043447d4013800a00445df801d176604bc5738a130026268c09c87b92199004e009848d013e17a424a80c8803b00445df8013003a2b9c50986550d061a2c36586a70dee010c1c0813d00a62ed41c28007219a268a021c8a90dfa1d941758a12803b004c5098bbf16f600740118381249e0e942f289a31afe2ed40268011177e2b9c32a83bf0bde2eea011cb7b142619543f29143021a12d200ecb7b14262ecc00b89488027004c011801c80270044498801315cd00de3a98acc802700440218b1f027a004c01b87210daa29b409a40379a4629ea009c13d0aa2018c0d0816b0f221e4c3c7827703061b8438d86d3234a348c5c282eb05d20b442fa805b0276037c01b83350496189c31487370e6a49e437a8013230a1af418081d3029605641b5814d080e0242021c04300e20674515805d144601d4026813300cd01d600a805d1446010c5158071033228742da80150332287432884ff033a01dc50987450376274a02ec01500e201d40cc824f143a0174509407789c2227a03ac015008601d43368421091901d603a837b002901d6008813d142608d4492879109562872038c01113c1010e00a801113c2010c5098003143a0176270805c80cf094c7ea4043802a13f423f848500ce005200eca6b000a45445004011802a) (q (ReplayFast.packedGroup 4 0x1c0018087000a01e40408009097a07c44ea8091000213bc24a85e1004e1122005c0070012034c01280208013000c03c8091010e0054000868900120b840598c43015e1232004c00300f202040008087000a001c00d84bd012200bc08a8045009600341e680cd002212342358d43001e002411d800a80230004344806b000601e400a80af0c2e1d3c059400d800e000c043800513aa000406987ab08be1d3c04540078006021c000807901220162001c0030056005425f80ad057e0122001c0070cd2000a003c0110007006436080190006000402c8007002e12f400980cd016a013405140078032001400b80150002157419b800d00b24762001c0190002212401180030202007400384bd05e5008e0028252800700643608017066e0074001831b000e3f847ec85151efd000e00b8337000221240018019016a02a405d813300ae42d200ec0011092000c00c80170026033405a80570151003600c80370032005c00a84bf000e0074006401980ee005415f804e802f00640ad8001002e1a24010801f81ea00144ea8422803b10dc0349210803300840008019020a150a00cc001002e005408f86a900aa232416c8abf10d5005e00091ef003a007a00ac63b09720202009c337017642d485381571d4d00060098547000201dc00b89cd066e) (ReplayFast.packedGroup 1 0x3000a00046ed8a008007010c000c007000601e404880010d120024005800d004a20cc00f815a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35755 : (runProg 6 (evenMask 217) (s35755,get4 s35755 0) p35755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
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
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h74 h76 h80 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35755 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4200,Z7571,(R u1 Z5 1)⟩,⟨(R u84 Z950 84),(R (R Z5381 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1862 104),Z5964,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6753,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4506,Z7772,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5497 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2071 104),Z6192,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3120 u128 128),(R Z6854 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z5658,Z1361,Z1361⟩,⟨Z2285,Z6374,Z2285,Z2285⟩,⟨Z3517,(R Z7199 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5257 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,⟨(R Z2610 u116 116),(R Z6554 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3735,Z7323,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4286,Z7622,(R u65 Z25 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5410,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1919,Z5998,Z1919,Z1919⟩,⟨(R u57 Z2940 57),(R Z6781 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z294,Z4666,Z7799,Z294⟩,⟨Z1198,(R (R Z5520 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u121 Z2115 121),(R Z6228 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z6878,Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z5017 u117 117),Z493,Z493⟩,⟨Z1490,Z5695,Z1490,Z1490⟩,⟨Z2336,Z6418,Z2336,Z2336⟩,⟨Z3569,Z7223,Z3569,Z3569⟩⟩,⟨⟨Z774,Z5296,Z774,Z774⟩,⟨Z1746,Z5830,Z1746,Z1746⟩,⟨Z2656,Z6598,Z2656,Z2656⟩,⟨Z3782,(R Z7420 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4346 u91 91),Z7657,(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R Z5433 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1960,Z6040,Z1960,Z1960⟩,⟨(R u121 Z2959 121),Z6806,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4708 u63 63) u127 127),(R Z7851 u116 116),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),Z5578,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2194 43),(R Z6296 u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3376,(R Z6939 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z606,(R Z5052 u117 117),Z606,Z606⟩,⟨(R Z1603 u127 127),Z5715,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2451 u127 127),Z6462,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3616,(R Z7250 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R Z5316 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5852 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2677,(R Z6646 u116 116),Z2677,Z2677⟩,⟨Z3833,(R Z7457 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4412,(R Z7740 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,(R Z5466 u91 91),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z6086,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6832,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4930,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z5633,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6336 u80 80),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3452,Z7002,Z3452,Z3452⟩⟩,⟨⟨Z649,(R Z5219 u91 91),Z649,Z649⟩,⟨(R u1 Z1663 1),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6506,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,Z7272,Z3668,Z3668⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5351 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,(R (R Z5868 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u126 Z2812 126),Z6708,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3874,(R (R Z7486 u80 80) u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4228,(R Z7591 u28 28),(R u1 Z11 1)⟩,⟨(R u84 Z999 84),(R (R Z5396 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1876,Z5974,Z1876,Z1876⟩,⟨(R (R Z2877 u117 117) u127 127),Z6757,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z265,(R (R Z4551 u63 63) u127 127),Z7778,Z265⟩,⟨(R u71 Z1161 71),(R Z5501 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2075 104),Z6198,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6859,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u74 Z473 74),Z4979,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1433,Z5664,Z1433,Z1433⟩,⟨(R (R Z2292 u76 76) u107 107),Z6386,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3531,Z7204,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z5269,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,Z5780,Z1723,Z1723⟩,⟨Z2617,(R Z6566 u28 28),Z2617,Z2617⟩,⟨Z3741,Z7363,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4308,(R Z7632 u116 116),(R u65 Z29 65)⟩,⟨Z1038,Z5415,Z1038,Z1038⟩,⟨(R Z1923 u117 117),Z6006,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6785 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z298,(R (R Z4672 u63 63) u127 127),(R Z7817 u116 116),Z298⟩,⟨(R Z1207 u20 20),Z5548,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2128 121),Z6244,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,(R Z6883 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5037,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1498 u94 94),Z5700,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2346 u110 110),Z6428,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3575,(R Z7228 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z782,Z5301,Z782,Z782⟩,⟨Z1753,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1753,Z1753⟩,⟨(R Z2660 u116 116),Z6608,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3800,(R Z7435 u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4358 u91 91),(R Z7689 u28 28),(R u65 Z65 65)⟩,⟨Z1082,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1082,Z1082⟩,⟨(R Z1975 u110 110),Z6048,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),Z6812,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,(R (R Z5585 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u43 Z2206 43),(R Z6306 u80 80),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3385,Z6955,Z3385,Z3385⟩⟩,⟨⟨Z621,Z5197,Z621,Z621⟩,⟨Z1614,(R (R Z5731 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2461,Z6472,Z2461,Z2461⟩,⟨Z3620,(R (R Z7255 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z859,(R Z5321 u91 91),Z859,Z859⟩,⟨Z1794,(R (R Z5856 u63 63) u127 127),Z1794,Z1794⟩,⟨(R Z2689 u20 20),Z6658,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3841,(R Z7461 u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z141,Z4437,(R Z7750 u28 28),Z141⟩,⟨(R Z1124 u94 94),(R Z5471 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z6098,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z6840 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4935,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5639 u117 117),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨Z2253,(R (R Z6344 u80 80) u116 116),Z2253,Z2253⟩,⟨Z3469,(R Z7032 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z654,Z5223,Z654,Z654⟩,⟨(R u1 Z1678 1),Z5763,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),Z6518,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z7277,Z3677,Z3677⟩⟩,⟨⟨(R u84 Z906 84),Z5360,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,(R (R Z5872 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u126 Z2818 126),Z6714,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3878,Z7505,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4246,Z7599,(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),Z5401,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,Z5982,Z1893,Z1893⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6762 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4586 u63 63) u127 127),Z7783,Z270⟩,⟨(R u71 Z1169 71),(R Z5506 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2079 104),Z6206,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6863,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u74 Z485 74),Z4988,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1447,(R (R Z5671 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2306,(R Z6396 u116 116),Z2306,Z2306⟩,⟨Z3547,Z7211,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),Z5275,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1732,Z1732⟩,⟨Z2623,Z6576,Z2623,Z2623⟩,⟨Z3759,(R Z7393 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4312 u63 63) u127 127),(R Z7641 u116 116),(R u65 Z33 65)⟩,⟨Z1049,(R Z5423 u91 91),Z1049,Z1049⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6018,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6792 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4690 u63 63) u127 127),Z7827,(R u7 Z306 7)⟩,⟨(R u84 Z1215 84),(R Z5562 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2159 u10 10) u46 46),Z6260,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5041 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1574,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1574,Z1574⟩,⟨(R u43 Z2406 43),(R Z6444 u116 116),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3593,Z7237,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5306 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z5841,Z1757,Z1757⟩,⟨(R Z2664 u116 116),(R Z6622 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3806,(R (R Z7444 u28 28) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z4367 u63 63) u91 91) u127 127),Z7715,(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5449 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6058,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6817,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4731 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R (R Z5607 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2213 43),(R Z6314 u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3433,Z6975,Z3433,Z3433⟩⟩,⟨⟨Z629,(R Z5204 u117 117),Z629,Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5739 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6486 u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3644,Z7261,Z3644,Z3644⟩⟩,⟨⟨(R Z885 u20 20),(R Z5325 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1815 u107 107),Z5860,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2731,(R Z6668 u116 116),Z2731,Z2731⟩,⟨Z3860,(R Z7470 u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4462,(R (R Z7757 u28 28) u116 116),(R Z189 u76 76)⟩,⟨Z1129,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1129,Z1129⟩,⟨(R u104 Z2059 104),(R Z6174 u80 80),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3071,(R Z6845 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4951 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u74 Z1328 74),(R (R Z5646 u63 63) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u12 Z2257 12),Z6356,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3488,Z7184,Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5240,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5767 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z6528 u116 116),Z2576,Z2576⟩,⟨Z3712,Z7282,Z3712,Z3712⟩⟩,⟨⟨Z915,(R Z5369 u117 117),Z915,Z915⟩,⟨Z1846,Z5906,Z1846,Z1846⟩,⟨Z2828,Z6720,Z2828,Z2828⟩,⟨(R Z4064 u91 91),Z7518,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4266,Z7604,(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z5405,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1898,(R Z5990 u28 28),Z1898,Z1898⟩,⟨(R u104 Z2914 104),Z6772,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z289,(R (R Z4646 u63 63) u127 127),Z7793,Z289⟩,⟨(R u71 Z1175 71),Z5510,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6218,Z2083,Z2083⟩,⟨Z3321,Z6868,Z3321,Z3321⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z4998 u117 117),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5691,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6406,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z754 u80 80),Z5290,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1740,Z5821,Z1740,Z1740⟩,⟨Z2632,Z6590,Z2632,Z2632⟩,⟨Z3775,(R (R Z7409 u80 80) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4331 u91 91),Z7652,(R u1 Z38 1)⟩,⟨Z1070,(R Z5428 u91 91),Z1070,Z1070⟩,⟨(R u104 Z1953 104),Z6026,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2955 121),Z6799,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4702,(R Z7832 u116 116),(R u7 Z317 7)⟩,⟨(R u84 Z1221 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u74 Z2166 74),Z6284,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3359,Z6913,Z3359,Z3359⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5047 u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1582,Z5709,Z1582,Z1582⟩,⟨Z2431,Z6452,Z2431,Z2431⟩,⟨Z3610,Z7244,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),Z5310,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5848 u117 117),Z1761,Z1761⟩,⟨Z2669,Z6632,Z2669,Z2669⟩,⟨Z3827,(R (R Z7450 u28 28) u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4390,(R Z7735 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5460 u91 91) u117 117),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6074,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6826,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,Z4925,Z334,Z334⟩,⟨(R u121 Z1268 121),Z5615,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2245 43),(R Z6324 u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3441,Z6988,Z3441,Z3441⟩⟩,⟨⟨Z641,(R Z5215 u91 91),Z641,Z641⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5745,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6494 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7266,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5339 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1820,(R Z5864 u117 117),Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),Z6698,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,(R (R Z7477 u80 80) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4466 u63 63) u127 127),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5492 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2067 104),Z6182,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6849,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4958 u91 91),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1355,Z5650,Z1355,Z1355⟩,⟨(R u12 Z2262 12),(R Z6364 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3500,(R (R Z7192 u28 28) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5246 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2586 u54 54),(R Z6538 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3718,(R Z7290 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R Z942 u20 20),Z5375,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1853,Z5942,Z1853,Z1853⟩,⟨(R Z2850 u63 63),Z6748,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4108 u117 117),Z7548,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4221,Z7577,(R u1 Z6 1)⟩,⟨(R Z969 u91 91),Z5390,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1868 u116 116),Z5968,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2874 u117 117),(R Z6754 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4510 u63 63) u127 127),Z7773,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2072 104),(R Z6193 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3121 u116 116),Z6855,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4967,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5659 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2289 u107 107),Z6376,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3519,(R (R Z7200 u80 80) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R Z5264 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1715,Z5777,Z1715,Z1715⟩,⟨Z2611,(R Z6560 u28 28),Z2611,Z2611⟩,⟨Z3737,(R Z7333 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4288,(R Z7628 u116 116),(R u65 Z26 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5411 u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1920 u117 117),Z6000,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),(R Z6782 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z295,(R (R Z4669 u63 63) u127 127),(R Z7801 u116 116),Z295⟩,⟨(R Z1203 u20 20),(R (R Z5531 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),Z6232,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3331,(R Z6879 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z5020 u63 63) u127 127),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R Z1495 u94 94),Z5696,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2342 u110 110),Z6420,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3570,Z7224,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5297 u63 63) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1749,(R (R Z5831 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2657,Z6600,Z2657,Z2657⟩,⟨Z3783,(R (R Z7421 u80 80) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4350 u91 91),(R Z7658 u116 116),(R u65 Z62 65)⟩,⟨Z1076,(R Z5436 u91 91),Z1076,Z1076⟩,⟨(R u104 Z1962 104),(R Z6041 u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2960 121),(R Z6808 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4714 u117 117),(R Z7852 u116 116),(R u71 Z322 71)⟩,⟨(R u84 Z1226 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2196 43),(R Z6298 u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3378,(R Z6942 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z609,(R (R (R Z5053 u63 63) u117 117) u127 127),Z609,Z609⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5716 u63 63) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6464,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3617,(R Z7251 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z853 65),(R Z5317 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u43 Z1767 43),(R Z5853 u117 117),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2678,(R Z6648 u116 116),Z2678,Z2678⟩,⟨Z3835,(R Z7458 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4416,(R Z7741 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R Z5467 u91 91),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6092,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6833,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4931,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u91 91),Z5635,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u43 Z2250 43),(R Z6338 u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3454,Z7005,Z3454,Z3454⟩⟩,⟨⟨Z650,(R Z5220 u91 91),Z650,Z650⟩,⟨(R u1 Z1666 1),Z5750,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6508,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,Z7274,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z903 84),Z5355,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1828,(R Z5869 u117 117),Z1828,Z1828⟩,⟨(R u126 Z2813 126),(R Z6709 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3875,(R (R Z7488 u80 80) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4236,(R Z7593 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z1001 84),Z5397,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨Z2878,Z6758,Z2878,Z2878⟩⟩,⟨⟨Z267,Z4559,Z7779,Z267⟩,⟨(R u71 Z1163 71),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2076 104),Z6200,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6860,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u74 Z476 74),Z4983,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u84 Z1435 84),Z5665,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6390,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3534,Z7207,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),Z5270,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z5781,Z1724,Z1724⟩,⟨Z2619,(R Z6568 u28 28),Z2619,Z2619⟩,⟨Z3754,Z7367,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4309 u63 63) u127 127),Z7634,(R u65 Z30 65)⟩,⟨Z1044,(R (R Z5416 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6786 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4674,Z7819,(R u7 Z302 7)⟩,⟨(R Z1208 u20 20),Z5549,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2131 u107 107),Z6248,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3339,(R Z6902 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5038 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1499,(R (R Z5701 u63 63) u127 127),Z1499,Z1499⟩,⟨Z2347,Z6434,Z2347,Z2347⟩,⟨Z3579,Z7231,Z3579,Z3579⟩⟩,⟨⟨Z811,(R (R Z5302 u63 63) u127 127),Z811,Z811⟩,⟨Z1754,(R (R Z5836 u63 63) u127 127),Z1754,Z1754⟩,⟨(R Z2661 u116 116),Z6614,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3801,(R Z7436 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4362 u91 91),(R Z7690 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1088,(R Z5444 u91 91),Z1088,Z1088⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6814,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4722,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5586 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u43 Z2207 43),(R Z6308 u80 80),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3386,(R Z6957 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z623,Z5198,Z623,Z623⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5734 u117 117),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6478,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3621,(R Z7256 u28 28),Z3621,Z3621⟩⟩,⟨⟨Z864,(R Z5322 u91 91),Z864,Z864⟩,⟨Z1797,(R Z5857 u117 117),Z1797,Z1797⟩,⟨(R Z2690 u20 20),Z6660,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3854,(R Z7465 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4452,(R (R Z7752 u28 28) u116 116),(R Z164 u20 20)⟩,⟨(R Z1126 u94 94),(R (R (R Z5472 u63 63) u91 91) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z6100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6841 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4945,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),Z5641,(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨Z2254,(R Z6348 u80 80),Z2254,Z2254⟩,⟨Z3470,(R Z7036 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5227,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1680,(R Z5764 u117 117),Z1680,Z1680⟩,⟨(R Z2556 u117 117),Z6522,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3707,Z7279,Z3707,Z3707⟩⟩,⟨⟨Z908,(R (R Z5362 u63 63) u127 127),Z908,Z908⟩,⟨Z1838,Z5878,Z1838,Z1838⟩,⟨(R Z2821 u117 117),(R Z6716 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3879,Z7508,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,Z7601,(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R (R Z5402 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,Z5984,Z1894,Z1894⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6763,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z271,(R (R Z4588 u63 63) u127 127),(R Z7785 u116 116),Z271⟩,⟨(R u71 Z1171 71),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2080 104),Z6208,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3318,Z6865,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z486 74),Z4989,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1459,Z5680,Z1459,Z1459⟩,⟨Z2308,Z6398,Z2308,Z2308⟩,⟨Z3548,Z7212,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5276 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z5786,Z1734,Z1734⟩,⟨Z2626,Z6580,Z2626,Z2626⟩,⟨Z3760,(R Z7400 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4319 u91 91),(R Z7645 u28 28),(R u65 Z34 65)⟩,⟨Z1051,(R Z5424 u91 91),Z1051,Z1051⟩,⟨(R (R Z1949 u46 46) u54 54),Z6020,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6794,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4691 u63 63) u127 127),(R Z7828 u116 116),(R u7 Z313 7)⟩,⟨Z1217,(R (R Z5565 u63 63) u127 127),Z1217,Z1217⟩,⟨(R (R Z2161 u10 10) u46 46),Z6264,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨Z3353,(R Z6907 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z564 12),(R Z5043 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1577 u63 63),Z5705,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u43 Z2408 43),Z6446,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3596,Z7240,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z825 1),(R Z5307 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R (R Z5842 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2665,(R Z6624 u116 116),Z2665,Z2665⟩,⟨Z3823,(R (R Z7445 u28 28) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z7728 u116 116),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1103,(R (R Z5450 u91 91) u117 117),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6060,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6818,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4732 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),Z5609,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,(R Z6316 u80 80),Z2242,Z2242⟩,⟨Z3434,Z6978,Z3434,Z3434⟩⟩,⟨⟨Z631,Z5206,Z631,Z631⟩,⟨Z1637,Z5741,Z1637,Z1637⟩,⟨(R u104 Z2485 104),(R Z6488 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3645,Z7262,Z3645,Z3645⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5326 u63 63) u91 91) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1816 u107 107),(R (R Z5861 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2732,Z6672,Z2732,Z2732⟩,⟨Z3861,(R Z7471 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,Z4463,(R Z7763 u28 28),Z194⟩,⟨(R u7 Z1132 7),(R Z5489 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2061 104),(R Z6176 u80 80),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3092 u64 64),(R (R Z6846 u28 28) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z387,(R Z4952 u91 91),Z387,Z387⟩,⟨(R Z1336 u94 94),(R Z5647 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u12 Z2258 12),Z6358,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3489,Z7185,Z3489,Z3489⟩⟩,⟨⟨(R u74 Z683 74),Z5242,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1695 65),Z5768,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u54 54),Z6530,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3713,Z7287,Z3713,Z3713⟩⟩,⟨⟨Z917,Z5371,Z917,Z917⟩,⟨Z1848,Z5910,Z1848,Z1848⟩,⟨Z2829,Z6724,Z2829,Z2829⟩,⟨Z4074,(R Z7520 u116 116),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4274,Z7612,(R u65 Z22 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5406,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1899,(R Z5992 u28 28),Z1899,Z1899⟩,⟨(R u104 Z2920 104),Z6775,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z291,(R (R Z4647 u63 63) u127 127),(R Z7794 u116 116),Z291⟩,⟨Z1177,Z5513,Z1177,Z1177⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6220,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3322,Z6870,Z3322,Z3322⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5008 u117 117),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5692 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6408,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3564,Z7218,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5291 u63 63) u127 127),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1741,(R (R Z5822 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2651,Z6592,Z2651,Z2651⟩,⟨Z3776,(R Z7410 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4338 u91 91),Z7653,(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5429 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1954 104),Z6028,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2956 121),Z6802,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4704,(R Z7838 u116 116),(R u71 Z318 71)⟩,⟨Z1222,Z5575,Z1222,Z1222⟩,⟨(R u74 Z2171 74),(R Z6286 u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3372,Z6914,Z3372,Z3372⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z5048,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R Z1600 u91 91),Z5710,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6456 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3613,Z7245,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5311 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1762,Z1762⟩,⟨Z2671,Z6638,Z2671,Z2671⟩,⟨Z3828,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4391,(R Z7737 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R Z5462 u91 91),Z1109,Z1109⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6076,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6828,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4926,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6326 u80 80),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3443,(R Z6990 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z644,(R Z5216 u91 91),Z644,Z644⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5746 u63 63) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6496 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7269,Z3663,Z3663⟩⟩,⟨⟨Z897,Z5340,Z897,Z897⟩,⟨Z1821,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1821,Z1821⟩,⟨(R (R Z2741 u54 54) u61 61),Z6700,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,(R Z7483 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4467 u63 63) u127 127),(R Z7767 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2068 104),Z6184,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3107,Z6850,Z3107,Z3107⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4960 u91 91),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1358,(R (R Z5651 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2279,Z6366,Z2279,Z2279⟩,⟨Z3501,(R Z7193 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),Z5248,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5773 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,(R Z6542 u28 28),Z2605,Z2605⟩,⟨Z3719,Z7291,Z3719,Z3719⟩⟩,⟨⟨Z943,Z5376,Z943,Z943⟩,⟨(R u104 Z1855 104),Z5954,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2857,Z6750,Z2857,Z2857⟩,⟨Z4114,(R Z7562 u116 116),Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4224,(R Z7588 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),(R Z5393 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,(R Z5970 u80 80),Z1871,Z1871⟩,⟨(R (R Z2875 u117 117) u127 127),Z6755,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z247,(R Z4539 u117 117),(R Z7774 u116 116),Z247⟩,⟨(R u7 Z1149 7),(R (R Z5499 u91 91) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2073 104),(R Z6194 u28 28),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6856,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4971,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z5661,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6378,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3521,(R Z7201 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),Z5266,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,(R (R Z5778 u63 63) u127 127),Z1718,Z1718⟩,⟨(R Z2612 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3738,Z7345,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4306,(R Z7630 u116 116),(R u65 Z27 65)⟩,⟨Z1023,(R Z5413 u117 117),Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z6002,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2945 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,(R (R Z4670 u63 63) u127 127),(R Z7813 u116 116),Z296⟩,⟨(R Z1205 u20 20),(R Z5538 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),(R Z6236 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z6880,Z3333,Z3333⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5035 u63 63) u127 127),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1496 u94 94),(R (R Z5697 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2344 u110 110),Z6422,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3572,(R Z7225 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z776 12),Z5298,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1750,(R Z5832 u117 117),Z1750,Z1750⟩,⟨Z2658,Z6602,Z2658,Z2658⟩,⟨Z3795,(R Z7425 u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4352 u91 91),Z7659,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1077,(R Z5437 u91 91),Z1077,Z1077⟩,⟨(R u104 Z1963 104),(R Z6044 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2961 121),Z6810,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4716 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1227 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2198 43),(R Z6300 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3382,(R Z6943 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z615,Z5054,Z615,Z615⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5728 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6466,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3618,(R Z7253 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z854 65),(R Z5319 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u43 Z1773 43),Z5854,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2680,Z6650,Z2680,Z2680⟩,⟨Z3837,(R (R Z7459 u80 80) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4418 u63 63) u127 127),(R Z7745 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R (R Z5469 u91 91) u117 117),Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R Z6094 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6835,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4933 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,Z5636,Z1288,Z1288⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6340 u80 80),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3456,Z7006,Z3456,Z3456⟩⟩,⟨⟨Z651,(R (R (R Z5221 u63 63) u91 91) u127 127),Z651,Z651⟩,⟨(R u1 Z1672 1),(R (R Z5752 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6510,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3674,Z7275,Z3674,Z3674⟩⟩,⟨⟨(R u84 Z904 84),Z5356,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1832,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1832,Z1832⟩,⟨(R u126 Z2815 126),(R Z6710 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3876,Z7492,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4239 u117 117),(R Z7596 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),Z5398,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z5978,Z1885,Z1885⟩,⟨Z2885,Z6760,Z2885,Z2885⟩⟩,⟨⟨Z268,Z4562,(R Z7780 u116 116),Z268⟩,⟨(R u71 Z1165 71),(R (R Z5504 u91 91) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2077 104),Z6202,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u126 Z3197 126),(R Z6861 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u74 Z483 74),Z4985,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u84 Z1438 84),(R Z5668 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2294 u76 76),Z6392,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3545,Z7208,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),Z5271,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R (R Z5782 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2620,Z6572,Z2620,Z2620⟩,⟨Z3756,Z7379,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4310 u63 63) u127 127),Z7636,(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5417 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1931,Z6014,Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z6789 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4686,(R Z7821 u116 116),(R u7 Z303 7)⟩,⟨(R u84 Z1209 84),(R (R Z5550 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2136,Z6252,Z2136,Z2136⟩,⟨Z3341,Z6903,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z551 12),Z5039,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1553,(R Z5702 u117 117),Z1553,Z1553⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨Z3589,Z7232,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),Z5304,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R (R Z5837 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2662 u116 116),Z6618,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3803,(R Z7440 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4364 u91 91),(R Z7693 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5446 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6054,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2965,Z6815,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4726 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R Z5597 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2210 43),(R (R Z6310 u28 28) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3388,Z6962,Z3388,Z3388⟩⟩,⟨⟨Z625,Z5200,Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5737 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6480,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3633,Z7258,Z3633,Z3633⟩⟩,⟨⟨Z882,(R (R Z5323 u91 91) u117 117),Z882,Z882⟩,⟨(R Z1813 u107 107),(R Z5858 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2691 u20 20),Z6664,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3858,(R (R Z7466 u80 80) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4453 u117 117),(R Z7753 u28 28),(R u84 Z183 84)⟩,⟨(R Z1127 u94 94),(R Z5483 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2057 104),Z6170,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z3046 121),(R Z6842 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4948 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u74 Z1317 74),(R (R Z5642 u63 63) u127 127),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u12 Z2255 12),Z6352,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3472,(R Z7178 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5233,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5765,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6524,Z2560,Z2560⟩,⟨Z3708,Z7280,Z3708,Z3708⟩⟩,⟨⟨Z909,Z5363,Z909,Z909⟩,⟨(R Z1839 u40 40),Z5890,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2825,Z6717,Z2825,Z2825⟩,⟨Z3881,(R Z7510 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4249 u63 63) u127 127),Z7602,(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),Z5403,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1895,Z5986,Z1895,Z1895⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6769 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z287,(R Z4636 u117 117),Z7791,Z287⟩,⟨(R u71 Z1172 71),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2081 104),Z6210,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z4990 u63 63) u127 127),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1461,Z5684,Z1461,Z1461⟩,⟨Z2310,Z6400,Z2310,Z2310⟩,⟨Z3550,(R Z7213 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),Z5285,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R (R Z5787 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2629,Z6586,Z2629,Z2629⟩,⟨Z3762,(R (R Z7401 u28 28) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R Z4322 u91 91),(R Z7648 u28 28),Z35⟩,⟨Z1054,(R Z5426 u91 91),Z1054,Z1054⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6022 u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6795,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4696 u117 117),(R Z7830 u116 116),(R u7 Z314 7)⟩,⟨(R u84 Z1219 84),Z5566,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2162 u10 10) u46 46),Z6268,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨Z3355,Z6910,Z3355,Z3355⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z5045,(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R Z1579 u63 63),(R (R Z5706 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2425 u63 63),Z6448,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3608,Z7241,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z827 1),(R Z5308 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1759,(R (R Z5846 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2667,Z6626,Z2667,Z2667⟩,⟨Z3824,(R (R Z7446 u28 28) u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4369,(R Z7732 u116 116),(R u65 Z71 65)⟩,⟨Z1105,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6068,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6822,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4921,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5611,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2243 43),(R Z6320 u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3437,(R Z6980 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z632,(R (R Z5207 u63 63) u127 127),Z632,Z632⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5742 u63 63) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6490,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3649,(R Z7263 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z891 84),Z5334,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1817 u107 107),(R (R Z5862 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,Z6690,Z2735,Z2735⟩,⟨Z3862,(R (R Z7472 u80 80) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4464,(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5490 u91 91) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2062 104),Z6178,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6847 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4953 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,(R Z5648 u117 117),Z1352,Z1352⟩,⟨(R u12 Z2260 12),Z6360,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3491,(R Z7188 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5243 u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z5769,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u54 54),Z6532,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3715,(R Z7288 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5372 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1849 104),Z5918,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2837,Z6727,Z2837,Z2837⟩,⟨Z4083,(R Z7527 u28 28),Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4275,Z7615,(R u65 Z23 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5407 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1902,Z5994,Z1902,Z1902⟩,⟨(R (R Z2926 u116 116) u128 128),Z6776,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z292,(R (R Z4648 u63 63) u127 127),Z7795,Z292⟩,⟨Z1182,Z5516,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6224,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,Z6871,Z3324,Z3324⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z5011 u63 63) u127 127),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1484,Z5693,Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6412 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3566,Z7220,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z770 12),Z5293,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1743,(R (R Z5827 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2652,(R Z6596 u116 116),Z2652,Z2652⟩,⟨Z3778,(R (R Z7413 u28 28) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4339 u91 91),Z7654,(R u1 Z41 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5430 u63 63) u91 91) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1956,Z6034,Z1956,Z1956⟩,⟨(R u121 Z2957 121),Z6803,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4706 u63 63) u127 127),(R Z7842 u116 116),(R u71 Z319 71)⟩,⟨Z1223,(R (R Z5576 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u74 Z2177 74),(R Z6288 u116 116),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3373,Z6916,Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R Z5050 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1601 u91 91) u127 127),Z5712,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2449 u107 107),Z6457,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3614,(R Z7248 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5312 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5850,Z1763,Z1763⟩,⟨Z2672,Z6640,Z2672,Z2672⟩,⟨Z3829,(R (R Z7452 u28 28) u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4392,(R Z7738 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1112,Z1112⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6078,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4927,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R (R Z5631 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2247 43),(R Z6328 u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3446,(R Z6994 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z646,(R Z5217 u91 91),Z646,Z646⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5747 u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2515 57),Z6500,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3665,(R Z7270 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z899,Z5347,Z899,Z899⟩,⟨Z1822,Z5866,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6702 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3868,(R (R Z7484 u80 80) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4468 u63 63) u127 127),(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5494 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2069 104),Z6188,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6852,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4961 u91 91),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1359,(R (R Z5652 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2280,Z6368,Z2280,Z2280⟩,⟨Z3505,(R Z7195 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),Z5251,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5774,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),(R Z6544 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3722,(R Z7292 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z944 84),(R Z5378 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z1857 104),Z5956,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2858,Z6751,Z2858,Z2858⟩,⟨Z4115,(R Z7566 u116 116),Z4115,Z4115⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4226,(R Z7590 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z998 84),Z5395,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1873,(R Z5972 u80 80),Z1873,Z1873⟩,⟨(R Z2876 u127 127),Z6756,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z261,Z4546,Z7776,Z261⟩,⟨(R u71 Z1158 71),(R Z5500 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2074 104),(R Z6196 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6857,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u74 Z472 74),(R (R Z4978 u63 63) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u84 Z1431 84),(R (R Z5662 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6380,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3524,Z7203,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5267 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,(R Z5779 u117 117),Z1720,Z1720⟩,⟨Z2613,(R (R Z6564 u28 28) u116 116),Z2613,Z2613⟩,⟨Z3739,(R Z7351 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4307,Z7631,(R u65 Z28 65)⟩,⟨Z1032,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1032,Z1032⟩,⟨(R Z1922 u117 117),Z6004,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6784 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z297,(R (R Z4671 u63 63) u127 127),(R Z7815 u116 116),Z297⟩,⟨Z1206,Z5545,Z1206,Z1206⟩,⟨(R u121 Z2126 121),Z6240,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,(R Z6881 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5036,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1497 u94 94),Z5699,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2345 u110 110),Z6424,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z777 12),(R Z5299 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1752,(R Z5833 u117 117),Z1752,Z1752⟩,⟨Z2659,Z6604,Z2659,Z2659⟩,⟨Z3799,(R Z7433 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4356 u91 91) u117 117),Z7672,(R u65 Z64 65)⟩,⟨Z1079,(R Z5440 u91 91),Z1079,Z1079⟩,⟨(R u104 Z1966 104),Z6046,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,Z5584,Z1228,Z1228⟩,⟨(R u43 Z2200 43),(R Z6304 u80 80),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3384,Z6952,Z3384,Z3384⟩⟩,⟨⟨Z620,(R (R Z5056 u63 63) u127 127),Z620,Z620⟩,⟨Z1606,Z5730,Z1606,Z1606⟩,⟨Z2454,Z6468,Z2454,Z2454⟩,⟨Z3619,(R Z7254 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z856 65),(R Z5320 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨Z2683,Z6652,Z2683,Z2683⟩,⟨Z3840,(R Z7460 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4420 u63 63) u127 127),(R Z7747 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5470 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),(R Z6096 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6839 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4934,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5637 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z6342 u80 80) u116 116),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3458,Z7018,Z3458,Z3458⟩⟩,⟨⟨Z652,Z5222,Z652,Z652⟩,⟨(R u1 Z1677 1),Z5761,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),Z6512,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z7276 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u84 Z905 84),(R Z5359 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1833,Z1833⟩,⟨(R u126 Z2816 126),(R Z6712 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,Z7503,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4240 u117 117),Z7598,(R u1 Z16 1)⟩,⟨(R u84 Z1004 84),(R Z5399 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1888,Z5980,Z1888,Z1888⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6761,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z269,Z4582,Z7781,Z269⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2078 104),Z6204,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3204 126),Z6862,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u74 Z484 74),Z4986,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5670,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2295,(R Z6394 u116 116),Z2295,Z2295⟩,⟨Z3546,Z7209,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R Z5273 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z5784 u117 117),Z1729,Z1729⟩,⟨Z2622,Z6574,Z2622,Z2622⟩,⟨Z3758,(R Z7381 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4311 u63 63) u127 127),Z7639,(R u65 Z32 65)⟩,⟨Z1047,(R Z5418 u91 91),Z1047,Z1047⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6016,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2950 121),(R (R Z6791 u80 80) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4688,Z7822,(R u7 Z305 7)⟩,⟨(R u84 Z1213 84),Z5560,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2157 u46 46),(R Z6256 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z553 12),Z5040,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1554,(R Z5703 u117 117),Z1554,Z1554⟩,⟨(R u43 Z2402 43),(R Z6442 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3591,Z7234,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),Z5305,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5839 u117 117),Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z6620,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3805,(R (R Z7442 u80 80) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4366 u63 63) u91 91) u127 127),Z7701,(R u65 Z68 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5448 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6056,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6816 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4730 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z5606,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2212 43),(R (R Z6312 u28 28) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3390,Z6973,Z3390,Z3390⟩⟩,⟨⟨Z628,Z5202,Z628,Z628⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5738,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6484,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3642,Z7259,Z3642,Z3642⟩⟩,⟨⟨Z883,(R Z5324 u91 91),Z883,Z883⟩,⟨Z1814,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1814,Z1814⟩,⟨(R Z2692 u20 20),(R Z6666 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3859,(R Z7467 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4457,(R Z7755 u28 28),(R u84 Z186 84)⟩,⟨(R Z1128 u94 94),(R Z5486 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2058 104),Z6172,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6844 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4950,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u74 Z1322 74),(R Z5643 u117 117),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2256,Z6354,Z2256,Z2256⟩,⟨Z3473,Z7179,Z3473,Z3473⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z5234 u63 63) u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5766,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2564,(R Z6526 u116 116),Z2564,Z2564⟩,⟨Z3710,(R Z7281 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z910,Z5367,Z910,Z910⟩,⟨(R u104 Z1845 104),Z5902,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2826,Z6719,Z2826,Z2826⟩,⟨(R Z4062 u91 91),Z7515,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4252 u63 63) u127 127),(R Z7603 u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z1013 84),(R Z5404 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,Z5988,Z1897,Z1897⟩,⟨(R u104 Z2907 104),Z6771,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z288,Z4644,(R Z7792 u116 116),Z288⟩,⟨(R u71 Z1174 71),Z5509,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2082 104),Z6212,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3320,(R Z6867 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4994,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5686 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2313,Z6404,Z2313,Z2313⟩,⟨Z3551,Z7214,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z751 71),(R Z5288 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,(R (R Z5788 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2631,Z6588,Z2631,Z2631⟩,⟨Z3763,(R Z7403 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4323 u91 91),(R (R Z7650 u28 28) u116 116),(R u1 Z36 1)⟩,⟨Z1060,(R (R Z5427 u91 91) u117 117),Z1060,Z1060⟩,⟨(R u104 Z1951 104),(R Z6024 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2954 121),Z6798,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4698,Z7831,(R u7 Z316 7)⟩,⟨(R u84 Z1220 84),(R Z5568 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2164,Z6272,Z2164,Z2164⟩,⟨Z3357,Z6911,Z3357,Z3357⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R Z5046 u63 63) u127 127),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨Z1581,(R (R Z5707 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2429,Z6450,Z2429,Z2429⟩,⟨Z3609,Z7242,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R Z5847 u117 117),Z1760,Z1760⟩,⟨Z2668,Z6628,Z2668,Z2668⟩,⟨Z3825,(R (R Z7449 u28 28) u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,Z4372,(R Z7734 u28 28),Z88⟩,⟨Z1106,(R Z5454 u91 91),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6072,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6825,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4924,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1251 57),Z5614,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u43 Z2244 43),(R Z6322 u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3439,Z6985,Z3439,Z3439⟩⟩,⟨⟨Z635,(R Z5210 u91 91),Z635,Z635⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5744,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,⟨Z3651,Z7265,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z892 84),Z5338,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,(R Z5863 u117 117),Z1818,Z1818⟩,⟨Z2738,(R Z6694 u116 116),Z2738,Z2738⟩,⟨Z3863,(R Z7475 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4465 u63 63) u127 127),(R Z7765 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5491 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2064 104),Z6180,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6848,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4956 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1353,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1353,Z1353⟩,⟨(R u12 Z2261 12),(R Z6362 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3498,(R Z7191 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z705,Z5245,Z705,Z705⟩,⟨(R u65 Z1700 65),Z5771,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u54 54),(R Z6536 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3716,Z7289,Z3716,Z3716⟩⟩,⟨⟨(R Z940 u20 20),Z5374,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1851 104),Z5930,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2848,Z6728,Z2848,Z2848⟩,⟨Z4091,Z7535,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4283,(R Z7621 u116 116),(R u65 Z24 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5409,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1908,Z5996,Z1908,Z1908⟩,⟨(R u57 Z2939 57),(R Z6777 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z293,Z4650,(R Z7796 u116 116),Z293⟩,⟨Z1197,(R Z5517 u117 117),Z1197,Z1197⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6226 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3325,(R Z6872 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5015,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1487,(R Z5694 u117 117),Z1487,Z1487⟩,⟨Z2334,Z6416,Z2334,Z2334⟩,⟨Z3568,Z7221,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z771 12),(R Z5294 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1744,Z5829,Z1744,Z1744⟩,⟨Z2655,Z6597,Z2655,Z2655⟩,⟨Z3780,(R Z7419 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4340 u91 91),Z7656,(R u1 Z42 1)⟩,⟨(R Z1074 u117 117),(R Z5431 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1957,Z6036,Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z6804 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4707 u63 63) u127 127),(R Z7849 u116 116),(R u71 Z320 71)⟩,⟨Z1224,(R Z5577 u117 117),Z1224,Z1224⟩,⟨(R Z2183 u110 110),Z6292,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3375,(R Z6937 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z605,(R Z5051 u117 117),Z605,Z605⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5713 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6460,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3615,(R Z7249 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z5315 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R (R Z5851 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2674,Z6644,Z2674,Z2674⟩,⟨Z3830,(R Z7454 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4402,(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z5465 u91 91),Z1114,Z1114⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6080,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3018,Z6831,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4929,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5632,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2248 43),(R Z6334 u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3447,(R (R Z6999 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z647,(R (R Z5218 u91 91) u117 117),Z647,Z647⟩,⟨Z1659,(R Z5748 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6504,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,Z7271,Z3666,Z3666⟩⟩,⟨⟨(R u84 Z901 84),Z5350,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1826,(R (R Z5867 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u126 Z2809 126),(R Z6704 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3873,(R Z7485 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4474,Z7769,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5496 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2070 104),Z6190,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6853,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4962 u91 91) u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1360,Z5655,Z1360,Z1360⟩,⟨Z2282,Z6370,Z2282,Z2282⟩,⟨Z3506,(R Z7198 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R Z5254 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R Z5775 u117 117),Z1706,Z1706⟩,⟨(R Z2608 u116 116),(R Z6548 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3733,(R (R Z7305 u80 80) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u84 Z947 84),Z5380,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1859,Z5962,Z1859,Z1859⟩,⟨(R (R Z2872 u117 117) u127 127),Z6752,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4196 u91 91),Z7569,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35755 ok35755)
