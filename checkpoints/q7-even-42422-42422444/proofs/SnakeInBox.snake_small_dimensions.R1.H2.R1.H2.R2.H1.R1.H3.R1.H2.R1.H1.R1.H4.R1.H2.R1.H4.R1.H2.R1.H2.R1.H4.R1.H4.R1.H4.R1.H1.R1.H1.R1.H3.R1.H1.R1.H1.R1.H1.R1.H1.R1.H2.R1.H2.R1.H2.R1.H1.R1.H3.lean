import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s17788 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 882780299124572168) (lf 90117) (lf 90117)) (lf 12416589961) (lf 123159866671304) (lf 1736839)) (node (node (lf 1155085) (lf 891789697402585100) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 62129454243913) (lf 1117015863359963164)) (node (node (lf 1220629) (lf 972859989864153110) (lf 1220629) (lf 1220629)) (lf 11953832472922519257092) (lf 3318163) (lf 13691076684)) (node (node (lf 10805829787) (lf 108863999836230) (lf 10805829787) (lf 10805829787)) (lf 981896882577490058) (lf 3391821) (lf 7305541231908302716936))) (node (node (node (lf 1204363) (lf 5534689831825006821388) (lf 1204363) (lf 1204363)) (lf 837765199679471754) (lf 1826911) (lf 123154362794038)) (node (node (lf 647179) (lf 720657309608706068) (lf 647179) (lf 647179)) (lf 172627486793770) (lf 1957999) (lf 8265006130714777223212)) (node (node (lf 2214780937) (lf 765699902952259616) (lf 2214780937) (lf 2214780937)) (lf 8412670172895966150788) (lf 3424537) (lf 126458870415456)) (node (node (lf 123708011454623) (lf 999906876395864132) (lf 123708011454623) (lf 123708011454623)) (lf 7449747535) (lf 3342687) (lf 828744803935240200))) (node (node (node (lf 13221568645) (lf 8781316788803793485836) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 1585320401054597152) (lf 1035951066443415563)) (node (node (lf 1695879) (lf 5903651740395191353366) (lf 1695879) (lf 1695879)) (lf 12953575611) (lf 62129856913457) (lf 1867830)) (node (node (lf 120407060603027) (lf 7305676355290286866468) (lf 120407060603027) (lf 120407060603027)) (lf 57729259987013) (lf 3195179) (lf 136355548889142)) (node (lf 11476967587) (lf 62128917192777) (lf 3539307) (lf 828750301493461000))) (node (node (node (lf 1122313) (lf 6272613637970259607564) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 61029942616103) (lf 109961632350236)) (node (node (lf 10805715081) (lf 747680006884605974) (lf 10805715081) (lf 10805715081)) (lf 106115624206496) (lf 2023655) (lf 15302393920)) (node (node (lf 88521223348365) (lf 91266445082662) (lf 88521223348365) (lf 88521223348365)) (lf 119310502125765) (lf 3522875) (lf 10738270240)) (node (lf 1026915284114751620) (lf 118761551593620) (lf 16644136967) (lf 7010528434717234380808)))) (node (node (node (node (lf 548875) (lf 891787498379329544) (lf 548875) (lf 548875)) (lf 1400875) (lf 1794139) (lf 15033171979)) (node (node (lf 81000834017446539126980612) (lf 5903633724897170210836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16174686353) (lf 61030076604459) (lf 109962706092076)) (node (node (lf 116558702747794) (lf 720660609754202138) (lf 116558702747794) (lf 116558702747794)) (lf 125908377182403) (lf 3178761) (lf 15034122336)) (node (node (lf 10671579287) (lf 1071978769453793374) (lf 10671579287) (lf 10671579287)) (lf 44535388921869) (lf 3244369) (lf 5534689829625983565832))) (node (node (node (lf 1597587) (lf 6124985642184786214924) (lf 1597587) (lf 1597587)) (lf 24741897609229) (lf 123710025195679) (lf 1035930175722176523)) (node (node (lf 647215) (lf 6494019607249497178132) (lf 647215) (lf 647215)) (lf 105015911276699) (lf 13503521126143666798638) (lf 1080980470345105452)) (node (node (lf 5972860937) (lf 891813892027105312) (lf 5972860937) (lf 5972860937)) (lf 6912811079) (lf 3244315) (lf 1867882)) (node (node (lf 123708011454609) (lf 108858631127110) (lf 123708011454609) (lf 123708011454609)) (lf 6375989319) (lf 3473761) (lf 675614716265152520))) (node (node (node (lf 11074183301) (lf 6272568601973985820684) (lf 11074183301) (lf 11074183301)) (lf 7449468971) (lf 15101264032) (lf 1080990361923141643)) (node (node (lf 7600842271574581133446) (lf 828750302432985110) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12819325087) (lf 1657386792259289136) (lf 2031670)) (node (node (lf 6862900449933387776138) (lf 7305793448880598712356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 44535120453641) (lf 3457325) (lf 8486511185782886891584)) (node (lf 12013854883) (lf 14698586323) (lf 3309935) (lf 7969714090555602108424))) (node (node (node (lf 13490004101) (lf 720652913172807692) (lf 13490004101) (lf 13490004101)) (lf 11215908654132681342992) (lf 131407143526599) (lf 1026926278626246684)) (node (node (lf 1204243) (lf 101165136740374) (lf 1204243) (lf 1204243)) (lf 4765294659) (lf 136905708208312) (lf 112163608428616)) (node (node (lf 86321998758028) (lf 101166881570864) (lf 86321998758028) (lf 86321998758028)) (lf 110514207752328) (lf 3473729) (lf 13556645962)) (node (lf 88859811120685952352403462) (lf 6375923735) (lf 11543863340) (lf 7305703361494888349704)))) (node (node (node (node (lf 1138821) (lf 8781541966586139164680) (lf 1138821) (lf 1138821)) (lf 90067113590792198824411146) (lf 190221619118106) (lf 868363)) (node (node (lf 6346382602072256233604) (lf 5903651739295679725588) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12550824083) (lf 199018785882154) (lf 15302230060)) (node (node (lf 253975) (lf 7305649331493499338784) (lf 253975) (lf 253975)) (lf 125907571875973) (lf 3195149) (lf 16107864176)) (node (node (lf 14966579351) (lf 7453376426261984362564) (lf 14966579351) (lf 14966579351)) (lf 1495239061920104460) (lf 3490135) (lf 7231790284410349322248))) (node (node (node (lf 2483101701) (lf 7010429357724455305228) (lf 2483101701) (lf 2483101701)) (lf 11879686315) (lf 14967070879) (lf 1035933474257109003)) (node (node (lf 1302673) (lf 101165002719252) (lf 1302673) (lf 1302673)) (lf 104466155454618) (lf 132507192058031) (lf 125355869159468)) (node (node (lf 1269787) (lf 882793494874718240) (lf 1269787) (lf 1269787)) (lf 127007486173379) (lf 3195173) (lf 16107044970)) (node (node (lf 8265006124671624773776) (lf 118754235842640) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14966972619) (lf 3408231) (lf 6125012661583527231496))) (node (node (node (lf 73735) (lf 7305586270103599759372) (lf 73735) (lf 73735)) (lf 11879702695) (lf 15504007363) (lf 774704901438930972)) (node (node (lf 3288473609) (lf 7453205264187376533526) (lf 3288473609) (lf 3288473609)) (lf 175926223028272) (lf 2023635) (lf 15302344762)) (node (node (lf 1286173) (lf 891802893152731172) (lf 1286173) (lf 1286173)) (lf 57729796874309) (lf 3309873) (lf 1117024661869035584)) (node (lf 8338730055520019054755) (lf 14698569875) (lf 3482023) (lf 738665112659066888))) (node (node (node (lf 106507) (lf 765688909446594572) (lf 106507) (lf 106507)) (lf 11879702701) (lf 135805726941351) (lf 1116998271173656604)) (node (node (lf 12013707411) (lf 7453367393773962166294) (lf 12013707411) (lf 12013707411)) (lf 13624713411) (lf 16510730462) (lf 15302459464)) (node (node (lf 2214846487) (lf 882802290967740464) (lf 2214846487) (lf 2214846487)) (lf 58829979639883) (lf 3178821) (lf 5682227753418909384712)) (node (lf 11879637157) (lf 6510288969) (lf 136350985707564) (lf 891813890416492552)))) (node (node (node (node (lf 1138823) (lf 999873890375827464) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 122060489244874) (lf 2031755)) (node (node (lf 7527046286980775231620) (lf 693635713455046676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 16711688377) (lf 1876173) (lf 125355868733484)) (node (node (lf 10134634630) (lf 747685504442744864) (lf 10134634630) (lf 10134634630)) (lf 8412670172896167502018) (lf 3244303) (lf 126458467762266)) (node (node (lf 6509830173) (lf 909834882237677636) (lf 6509830173) (lf 6509830173)) (lf 1695823) (lf 3490139) (lf 5903633718300100444168))) (node (node (node (lf 4630814725) (lf 666609716033650700) (lf 4630814725) (lf 4630814725)) (lf 792728653582860428) (lf 53332689952801) (lf 1035940071326973963)) (node (node (lf 1433739) (lf 891794097059708948) (lf 1433739) (lf 1433739)) (lf 35738356244535) (lf 16040911023) (lf 13690830902)) (node (node (lf 85232590957989897410068490) (lf 891800694129475616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1035941177416278150) (lf 3227943) (lf 136353132675126)) (node (lf 2617548835) (lf 16040845519) (lf 3359083) (lf 7231817306008113594376))) (node (node (node (lf 1122439) (lf 7231817308207136849932) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 15369543845) (lf 8264916049926136627228)) (node (node (lf 5436219409) (lf 720658410730946582) (lf 5436219409) (lf 5436219409)) (lf 106115691323553) (lf 1728691) (lf 112163071557696)) (node (node (lf 18143888187405) (lf 999900283486847014) (lf 18143888187405) (lf 18143888187405)) (lf 57730333810761) (lf 3359035) (lf 87970996813846)) (node (lf 15369281699) (lf 119311307415701) (lf 3187075) (lf 7453232278088559411208))) (node (node (node (lf 1155211) (lf 101164465651724) (lf 1155211) (lf 1155211)) (lf 16174686383) (lf 1108016365720846502) (lf 1026943870812553244)) (node (node (lf 14161207443) (lf 891795196571336726) (lf 14161207443) (lf 14161207443)) (lf 14161600707) (lf 3187075) (lf 14228750412)) (node (node (lf 6375596059) (lf 891817192172601406) (lf 6375596059) (lf 6375596059)) (lf 120410282221763) (lf 3227975) (lf 6272523563778688778248)) (node (lf 11879637129) (lf 123709622493385) (lf 12886040640) (lf 7453340364479616499720))))) (node (node (node (node (node (lf 286725) (lf 8191237149027105013768) (lf 286725) (lf 286725)) (lf 96768164659336) (lf 136354006204616) (lf 1736843)) (node (node (lf 42333143932933) (lf 891789699013197836) (lf 42333143932933) (lf 42333143932933)) (lf 132503030833297) (lf 197919610052710) (lf 1035953269090598940)) (node (node (lf 117108525670547) (lf 7231844337501482516506) (lf 117108525670547) (lf 117108525670547)) (lf 117111478853827) (lf 3482023) (lf 131955086458956)) (node (node (lf 10805829783) (lf 108864000032838) (lf 10805829783) (lf 10805829783)) (lf 981897982089117834) (lf 3457357) (lf 7453115184498247565320))) (node (node (node (lf 1335435) (lf 5682263784414951669772) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 6510338139) (lf 126452897726518)) (node (node (lf 385031) (lf 720657311219318804) (lf 385031) (lf 385031)) (lf 1414164371814563866) (lf 62129856929895) (lf 1026926279699988524)) (node (node (lf 5972959255) (lf 7305703374689027883040) (lf 5972959255) (lf 5972959255)) (lf 8412670172896167501956) (lf 3490073) (lf 15033253984)) (node (node (lf 106113677893777) (lf 909835981749305414) (lf 106113677893777) (lf 106113677893777)) (lf 5302214727) (lf 3375457) (lf 7010438362724686807048))) (node (node (node (lf 10000375941) (lf 5903633720499123699724) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 123710025179297) (lf 136354475335776)) (node (node (lf 1433759) (lf 6272586621870053474326) (lf 1433759) (lf 1433759)) (lf 12953575599) (lf 62129856716849) (lf 15435874358)) (node (node (lf 120409073885339) (lf 765702103586127908) (lf 120409073885339) (lf 120409073885339)) (lf 40136939708425) (lf 3244331) (lf 1117024661466382394)) (node (lf 12013838499) (lf 101553310987325458780586000) (lf 3162479) (lf 7231844327605877866504))) (node (node (node (lf 4899020805) (lf 7231844329804901122060) (lf 4899020805) (lf 4899020805)) (lf 1450033) (lf 57731273252903) (lf 14228357148)) (node (node (lf 11879456905) (lf 6494019608349008805910) (lf 11879456905) (lf 11879456905)) (lf 869299194036617376) (lf 136905775325369) (lf 12885770304)) (node (node (lf 720662262378037388) (lf 7010555475006696325162) (lf 720662262378037388) (lf 720662262378037388)) (lf 110514274869385) (lf 3309887) (lf 12349390886)) (node (lf 10846928735012479320070) (lf 6376071239) (lf 10470121500) (lf 7305676339897124077576)))) (node (node (node (node (lf 548899) (lf 7969885227341442498568) (lf 548899) (lf 548899)) (lf 58827831877675) (lf 52232909840411) (lf 15033524320)) (node (node (lf 81000834017453136398098442) (lf 828744804740546580) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 132504104607889) (lf 199018987479114) (lf 112161729380396)) (node (node (lf 116558232961156) (lf 882790194729222170) (lf 116558232961156) (lf 116558232961156)) (lf 117111747322053) (lf 3227913) (lf 1867988)) (node (node (lf 12819095707) (lf 130854232637544) (lf 12819095707) (lf 12819095707)) (lf 42336231399437) (lf 3342673) (lf 5682263782215928414216))) (node (node (node (lf 1597603) (lf 6272559594774731063308) (lf 1597603) (lf 1597603)) (lf 26941055082509) (lf 15101321423) (lf 136351925231674)) (node (node (lf 81605370723245044590002182) (lf 882806691967041556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 105015911211163) (lf 13503521126143398363182) (lf 136353670332460)) (node (node (lf 5972959241) (lf 101165808025632) (lf 5972959241) (lf 5972959241)) (lf 98531217785703672605851654) (lf 3277083) (lf 16107995248)) (node (node (lf 864779649745649808) (lf 972886378143219782) (lf 864779649745649808) (lf 864779649745649808)) (lf 7449731143) (lf 3490145) (lf 7969669054559328321544))) (node (node (node (lf 13221666949) (lf 6493929530858903093260) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 15504023779) (lf 136354877718539)) (node (node (lf 1187857) (lf 7010483406417541988374) (lf 1187857) (lf 1187857)) (lf 864796144299262110) (lf 16175194289) (lf 109963645616186)) (node (node (lf 8043492070650799079562) (lf 882795692287361060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 57730333745223) (lf 3522861) (lf 1008911876761583680)) (node (lf 15235080355) (lf 14295916739) (lf 3342703) (lf 720650714149552136))) (node (node (node (lf 13490069641) (lf 7305649320498383061004) (lf 13490069641) (lf 13490069641)) (lf 11216124826914795126800) (lf 131407143526567) (lf 8486367050803601473564)) (node (node (lf 1812127763) (lf 999900282413105174) (lf 1812127763) (lf 1812127763)) (lf 5033730115) (lf 16577847487) (lf 14228717640)) (node (node (lf 87971467526284) (lf 7305766433879904206896) (lf 87971467526284) (lf 87971467526284)) (lf 118760746303624) (lf 3506497) (lf 14496235600)) (node (lf 15503515811) (lf 188022797303878) (lf 1035922479140667403) (lf 7453277314084833198088)))) (node (node (node (node (lf 1204357) (lf 909801896888844296) (lf 1204357) (lf 1204357)) (lf 90068884478223274941366282) (lf 122610245066955) (lf 16107044875)) (node (node (lf 7526974222789667537028) (lf 7231817312605183361044) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 102266595197074) (lf 1974501) (lf 11543593004)) (node (node (lf 450583) (lf 738678305187987488) (lf 450583) (lf 450583)) (lf 125908377247941) (lf 3244301) (lf 2031828)) (node (node (lf 14966841503) (lf 891820483728162884) (lf 14966841503) (lf 14966841503)) (lf 13758980293) (lf 3359067) (lf 7305577260705321746440))) (node (node (node (lf 4630585349) (lf 7231790286609372577804) (lf 4630585349) (lf 4630585349)) (lf 11611234469) (lf 1008928926708908190) (lf 136352327884864)) (node (node (lf 1433745) (lf 7453367392674450538516) (lf 1433745) (lf 1433745)) (lf 104466155389082) (lf 16175194319) (lf 1035922479409578028)) (node (node (lf 50031738724379) (lf 7453376406470775062560) (lf 50031738724379) (lf 50031738724379)) (lf 927851487757353094) (lf 3227941) (lf 2031722)) (node (node (lf 1008911880453079184) (lf 122052770775120) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 16040714443) (lf 3228009) (lf 6272586614173472079880))) (node (node (node (lf 188423) (lf 7453160222693544607756) (lf 188423) (lf 188423)) (lf 12819243183) (lf 15504007331) (lf 6862963500321660567580)) (node (node (lf 5435957257) (lf 720658409120333846) (lf 5435957257) (lf 5435957257)) (lf 175926223028256) (lf 2023603) (lf 131953878499386)) (node (node (lf 18143888236565) (lf 90166933454884) (lf 18143888236565) (lf 18143888236565)) (lf 44535120437257) (lf 3359031) (lf 1035937872572366920)) (node (lf 1351717) (lf 981901281160872082) (lf 3539313) (lf 6272640657369000624136))) (node (node (node (lf 221195) (lf 828759097855049740) (lf 221195) (lf 221195)) (lf 106114751783085) (lf 131407143297191) (lf 8265042150715703230492)) (node (node (lf 14161191059) (lf 882787995705966614) (lf 14161191059) (lf 14161191059)) (lf 14161584323) (lf 16510730430) (lf 126457259802696)) (node (node (lf 4228128799) (lf 891809488611885104) (lf 4228128799) (lf 4228128799)) (lf 99739700883462732043010058) (lf 3195205) (lf 5903588682303826657288)) (node (lf 12416508069) (lf 794713) (lf 1105974) (lf 101164197216264)))) (node (node (node (node (lf 1204359) (lf 74773770665992) (lf 1204359) (lf 1204359)) (lf 783720904639398026) (lf 122060489244826) (lf 105562176487478)) (node (node (lf 385041) (lf 828750302298767380) (lf 385041) (lf 385041)) (lf 16644571321) (lf 1876141) (lf 1080958476085542956)) (node (node (lf 10604437638) (lf 8191102054232423186464) (lf 10604437638) (lf 10604437638)) (lf 7822338331541218279556) (lf 3260687) (lf 131956025983066)) (node (node (lf 53330676293661) (lf 909834883848290372) (lf 53330676293661) (lf 53330676293661)) (lf 5436465227) (lf 3539291) (lf 6124994647185017716744))) (node (node (node (lf 9463472261) (lf 7969660049559096819724) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 53332287299617) (lf 123159530496096)) (node (node (lf 1695883) (lf 909808493958610964) (lf 1695883) (lf 1695883)) (lf 35738356244511) (lf 1080995317645164718) (lf 1736758)) (node (node (lf 87421711769747) (lf 8781541979780278698016) (lf 87421711769747) (lf 87421711769747)) (lf 1035941177349128326) (lf 3309863) (lf 14227947574)) (node (lf 2885984291) (lf 53331750395977) (lf 3391851) (lf 7305604282303086018568))) (node (node (node (lf 1237127) (lf 7305604284502109274124) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 125909249589412) (lf 8486276978811053899804)) (node (node (lf 9731940489) (lf 8781370837496880168982) (lf 9731940489) (lf 9731940489)) (lf 106115288670369) (lf 135255098540210) (lf 14228652096)) (node (node (lf 1279039888305635340) (lf 1071957877524906022) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 48933703852041) (lf 3391803) (lf 12349259798)) (node (lf 11611185285) (lf 118761551708356) (lf 3219847) (lf 747672311913824264))) (node (node (node (lf 1269899) (lf 7305793435686459179020) (lf 1269899) (lf 1269899)) (lf 132504104607919) (lf 1071983720075411622) (lf 8486511165991677591580)) (node (node (lf 12013756563) (lf 909809593470238742) (lf 12013756563) (lf 12013756563)) (lf 15235342531) (lf 3195139) (lf 123158993305676)) (node (node (lf 4228112407) (lf 999903583229689918) (lf 4228112407) (lf 4228112407)) (lf 8043708269824413548682) (lf 3293511) (lf 6493884492663606050824)) (node (lf 12416508041) (lf 136904298930389) (lf 13422878792) (lf 855758701360300040))))) (node (node (node (node (node (lf 548869) (lf 882780300735184904) (lf 548869) (lf 548869)) (lf 101166882275464) (lf 136354476007624) (lf 14630469643)) (node (node (lf 42334217805837) (lf 76972793921548) (lf 42334217805837) (lf 42334217805837)) (lf 12953460881) (lf 1621357445551800392) (lf 1080989265364385820)) (node (node (lf 117108525670533) (lf 7305631313796454940698) (lf 117108525670533) (lf 117108525670533)) (lf 125907571876035) (lf 3514795) (lf 16644669516)) (node (node (lf 12819112095) (lf 1071965575314260038) (lf 12819112095) (lf 12819112095)) (lf 1679437) (lf 3490125) (lf 630578719991365640))) (node (node (node (lf 1597579) (lf 5903624713299868942348) (lf 1597579) (lf 1597579)) (lf 26941055131685) (lf 12913153249393756454942) (lf 131948911968267)) (node (node (lf 385055) (lf 6272631656766815633428) (lf 385055) (lf 385055)) (lf 172627285327898) (lf 62129856929871) (lf 8855301941074556616748)) (node (node (lf 5972877321) (lf 792721500716531744) (lf 5972877321) (lf 5972877321)) (lf 1630279) (lf 3522841) (lf 131956428636256)) (node (node (lf 123705863938193) (lf 972886377069412422) (lf 123705863938193) (lf 123705863938193)) (lf 6375989323) (lf 3408225) (lf 7231799291609604079624))) (node (node (node (lf 11074117765) (lf 6051207673089068548108) (lf 11074117765) (lf 11074117765)) (lf 3154468903) (lf 15101313240) (lf 126459138850827)) (node (node (lf 1695903) (lf 6125039690877872898070) (lf 1695903) (lf 1695903)) (lf 12953575583) (lf 62129454063665) (lf 868406)) (node (node (lf 120409073901723) (lf 7305703376888051138596) (lf 120409073901723) (lf 120409073901723)) (lf 48933703852103) (lf 3260715) (lf 1117004870659440704)) (node (lf 15235063971) (lf 101553901283135817486237712) (lf 3244399) (lf 7305631303900850290696))) (node (node (node (lf 9740205138888510980100) (lf 7305631306099873546252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 35737416622125) (lf 61029808136231) (lf 123155772080156)) (node (node (lf 11879587985) (lf 792716003158392854) (lf 11879587985) (lf 11879587985)) (lf 106115221553312) (lf 16712122584) (lf 131954281152576)) (node (node (lf 87971467575444) (lf 7305703380186586021930) (lf 87971467575444) (lf 87971467575444)) (lf 119310502125705) (lf 3350935) (lf 11811815472)) (node (lf 10847144907794593103878) (lf 6376071191) (lf 1035913683047514123) (lf 7453250292487068925960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8191246156226359771144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 58827831894059) (lf 190221820584010) (lf 1867787)) (node (node (lf 95118293082253) (lf 675621313334919188) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827497320592) (lf 199018987479082) (lf 14228488236)) (node (node (lf 116558702747780) (lf 882790196339834906) (lf 116558702747780) (lf 116558702747780)) (lf 125908377215173) (lf 3293449) (lf 15436775526)) (node (node (lf 14966579355) (lf 882809985938522174) (lf 14966579355) (lf 14966579355)) (lf 44535388872717) (lf 3359063) (lf 5903624711100845686792))) (node (node (node (lf 7158066364012550996100) (lf 6493920523659648335884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1351106279510458380) (lf 15101321375) (lf 900825487650652224)) (node (node (lf 1187979) (lf 891813891221798932) (lf 1187979) (lf 1187979)) (lf 102816351084699) (lf 16175194343) (lf 1026943871886295084)) (node (node (lf 10330573015638220111880) (lf 7305793446681575456800) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 127007083520195) (lf 3326235) (lf 2031844)) (node (node (lf 1008894837821505680) (lf 972888576092667978) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 7449862223) (lf 3514795) (lf 675614717875765256))) (node (node (node (lf 13221798021) (lf 828744804203675660) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 15369789635) (lf 16644137066)) (node (node (lf 3288473613) (lf 7231844335302459260950) (lf 3288473613) (lf 3288473613)) (lf 1581121) (lf 16175186096) (lf 14228602938)) (node (node (lf 8043618172539944263818) (lf 882795693897973796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 48933166964745) (lf 3178801) (lf 8855446067257749012544)) (node (lf 12013887651) (lf 14295916691) (lf 3408241) (lf 6272631650169745866760))) (node (node (node (lf 900799099506311300) (lf 738667311682322444) (lf 900799099506311300) (lf 900799099506311300)) (lf 11216124835161333678096) (lf 127008828350631) (lf 864776897476165660)) (node (node (lf 10134659219) (lf 1071957876451164182) (lf 10134659219) (lf 10134659219)) (lf 5033746499) (lf 16577716415) (lf 119860189937736)) (node (node (lf 1302559) (lf 7305793455477668479024) (lf 1302559) (lf 1302559)) (lf 1663051) (lf 3522881) (lf 5460866824533992112136)) (node (lf 15503581351) (lf 188022797303830) (lf 1035922481624170540) (lf 792708306576998408)))) (node (node (node (node (lf 1335429) (lf 909801898499457032) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 122610245066907) (lf 2031751)) (node (node (lf 7527046280383705464964) (lf 7305604288900155785236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 34638307581975) (lf 1974477) (lf 16644407340)) (node (node (lf 86871553228934) (lf 738678306798600224) (lf 86871553228934) (lf 86871553228934)) (lf 117111747289221) (lf 3162383) (lf 123159932829786)) (node (node (lf 1318945) (lf 8191246189211708604484) (lf 1318945) (lf 1318945)) (lf 13758931085) (lf 3391835) (lf 666607517010395144))) (node (node (node (lf 1409392645) (lf 7305577262904345001996) (lf 1409392645) (lf 1409392645)) (lf 11611234445) (lf 1843297) (lf 981894679258415176)) (node (node (lf 1695889) (lf 882786896194338836) (lf 1695889) (lf 1695889)) (lf 102816283967642) (lf 16175194287) (lf 12885426230)) (node (node (lf 85231410240267290920763402) (lf 891800692518862880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 8486430125394151096454) (lf 3162407) (lf 16644964464)) (node (lf 1008911880453062800) (lf 14966972615) (lf 3309929) (lf 6493947543058389352456))) (node (node (node (lf 319495) (lf 675616915288408076) (lf 319495) (lf 319495)) (lf 16040468655) (lf 1035953273856082082) (lf 7084324429206577840156)) (node (node (lf 3288604689) (lf 7969714098252183502870) (lf 3288604689) (lf 3288604689)) (lf 175926222913568) (lf 1859795) (lf 16644522042)) (node (node (lf 18143888236557) (lf 855785095410728998) (lf 18143888236557) (lf 18143888236557)) (lf 57730333745221) (lf 3408183) (lf 96766418878476)) (node (lf 1315075282931302404) (lf 119311307530437) (lf 3252619) (lf 6494001586253917896712))) (node (node (node (lf 352267) (lf 7305703363693911605260) (lf 352267) (lf 352267)) (lf 132503030849709) (lf 135805189808295) (lf 8265060165114212745244)) (node (node (lf 10403111059) (lf 882787997316579350) (lf 10403111059) (lf 10403111059)) (lf 15235326147) (lf 16510599358) (lf 131954818023496)) (node (node (lf 2080595991) (lf 891809490222497840) (lf 2080595991) (lf 2080595991)) (lf 99740291233317385788735498) (lf 3227973) (lf 6051162634893771505672)) (node (lf 11208532105) (lf 729161) (lf 1138742) (lf 101164197412872)))) (node (node (node (node (lf 1335431) (lf 972852293282758664) (lf 1335431) (lf 1335431)) (lf 837765199746654346) (lf 122060489179290) (lf 109960223064118)) (node (node (lf 647185) (lf 7231844334202947633172) (lf 647185) (lf 647185)) (lf 1531963) (lf 1679533) (lf 1026922981165056044)) (node (node (lf 2214780949) (lf 747685506053357600) (lf 2214780949) (lf 2214780949)) (lf 8412634141899923931268) (lf 3293455) (lf 16644784218)) (node (node (lf 6510092321) (lf 999906875724660804) (lf 6510092321) (lf 6510092321)) (lf 5436465223) (lf 3277151) (lf 6272568599774962565128))) (node (node (node (lf 10000343173) (lf 8191020978444014092300) (lf 10000343173) (lf 10000343173)) (lf 3288719403) (lf 1585320401457315920) (lf 126458065109003)) (node (node (lf 1302663) (lf 81370840432660) (lf 1302663) (lf 1302663)) (lf 96111964126363120197550110) (lf 1974385) (lf 14630469686)) (node (node (lf 102815008792731) (lf 87967910199328) (lf 102815008792731) (lf 102815008792731)) (lf 1646665) (lf 3326247) (lf 16644866102)) (node (lf 2886000675) (lf 62127843418185) (lf 3457387) (lf 693629114774667272))) (node (node (node (lf 1368199) (lf 693631313797922828) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 1892455) (lf 774704904928591900)) (node (node (lf 10805715085) (lf 6272631657866327261206) (lf 10805715085) (lf 10805715085)) (lf 106115624272048) (lf 2040055) (lf 119859653066816)) (node (node (lf 88521223397525) (lf 882796793409601574) (lf 88521223397525) (lf 88521223397525)) (lf 57729796874249) (lf 3473723) (lf 10066984982)) (node (lf 15369347237) (lf 118761551708308) (lf 3416479) (lf 8781397851398063046664))) (node (node (node (lf 1400971) (lf 882782498147827724) (lf 1400971) (lf 1400971)) (lf 12953460909) (lf 1108012517094375590) (lf 1008892085552283676)) (node (node (lf 14161240211) (lf 82470352060438) (lf 14161240211) (lf 14161240211)) (lf 14161633475) (lf 3227907) (lf 15302492236)) (node (node (lf 6375596055) (lf 104465953521726) (lf 6375596055) (lf 6375596055)) (lf 927853687049044106) (lf 3342667) (lf 7010393326728413020168)) (node (lf 12416589989) (lf 136903762026697) (lf 13422362635) (lf 7305793433487435923464))))) (node (node (node (node (node (lf 286731) (lf 7453376393276635529224) (lf 286731) (lf 286731)) (lf 101166882259080) (lf 1117015867454554312) (lf 15033491552)) (node (node (lf 80999653353768227677749252) (lf 5682272796012252938260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16174817457) (lf 1621357445551800392) (lf 11543167020)) (node (node (lf 85771907383428) (lf 720660608143589402) (lf 85771907383428) (lf 85771907383428)) (lf 117111747289283) (lf 3383707) (lf 14631469146)) (node (node (lf 14966595743) (lf 12348883024) (lf 14966595743) (lf 14966595743)) (lf 44535388921925) (lf 3178833) (lf 630578721601978376))) (node (node (node (lf 1335443) (lf 6051198665889813790732) (lf 1335443) (lf 1335443)) (lf 26941055131661) (lf 15101321435) (lf 16644137014)) (node (node (lf 647199) (lf 6493992585651732906004) (lf 647199) (lf 647199)) (lf 105015911276715) (lf 13503521126143666995246) (lf 954875282731925548)) (node (node (lf 2214764553) (lf 792721502327144480) (lf 2214764553) (lf 2214764553)) (lf 56630151028807) (lf 3195163) (lf 16644833376)) (node (node (lf 123708011454621) (lf 999907975236288582) (lf 123708011454621) (lf 123708011454621)) (lf 7449731147) (lf 3440993) (lf 7305586267904576503816))) (node (node (node (lf 13221601413) (lf 6124994649384040972300) (lf 13221601413) (lf 13221601413)) (lf 4228243499) (lf 15101313184) (lf 126450951569419)) (node (node (lf 1695919) (lf 6493974572352735019030) (lf 1695919) (lf 1695919)) (lf 12819325103) (lf 1657386792661942320) (lf 16107044918)) (node (node (lf 120409073868947) (lf 792723701350400036) (lf 120409073868947) (lf 120409073868947)) (lf 57729796874311) (lf 3309867) (lf 1026943873228472384)) (node (lf 11476983971) (lf 101553901350691461298454544) (lf 3285391) (lf 720650712538939400))) (node (node (node (lf 9731907717) (lf 720652911562194956) (lf 9731907717) (lf 9731907717)) (lf 62126769446957) (lf 1612349146718330950) (lf 16644276252)) (node (node (lf 792721505079361672) (lf 855785094336987158) (lf 792721505079361672) (lf 792721505079361672)) (lf 1597507) (lf 16712122552) (lf 16644571200)) (node (node (lf 87971467575436) (lf 792726999885283370) (lf 87971467575436) (lf 87971467575436)) (lf 119310502109321) (lf 3375425) (lf 13557497930)) (node (lf 10847144912193109417990) (lf 5973270551) (lf 11543085067) (lf 7010555456314998652936)))) (node (node (node (node (lf 1106053) (lf 891787499989942280) (lf 1106053) (lf 1106053)) (lf 58827831861283) (lf 1558297154224209946) (lf 1867915)) (node (node (lf 112710479126669) (lf 675621314945531924) (lf 112710479126669) (lf 112710479126669)) (lf 12550824099) (lf 1630363545428901930) (lf 123156845821996)) (node (node (lf 3691241495) (lf 84669375315994) (lf 3691241495) (lf 3691241495)) (lf 117111478853765) (lf 3178765) (lf 1736810)) (node (node (lf 12819095703) (lf 104460584615998) (lf 12819095703) (lf 12819095703)) (lf 1495239061920104516) (lf 3424599) (lf 828743704423596040))) (node (node (node (lf 1089541) (lf 828743704692031500) (lf 1089541) (lf 1089541)) (lf 97318390292645) (lf 14967070927) (lf 116561118552128)) (node (node (lf 1187975) (lf 101165002522644) (lf 1187975) (lf 1187975)) (lf 104466155454634) (lf 132507192058063) (lf 1035953270164340780)) (node (node (lf 1261056276323024916) (lf 882793493264105504) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 127007486189767) (lf 3522845) (lf 16644882534)) (node (node (lf 1008911880453079196) (lf 111057654382666) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 13893198023) (lf 3539297) (lf 5903651732698609958920))) (node (node (node (lf 1105927) (lf 7231799293808627335180) (lf 1105927) (lf 1105927)) (lf 11879702699) (lf 15369789603) (lf 136355549110384)) (node (node (lf 5435957261) (lf 7305631311597431685142) (lf 5435957261) (lf 5435957261)) (lf 35738356162593) (lf 2023651) (lf 123157785346106)) (node (node (lf 8043618172539877081226) (lf 891802891542118436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 57729259986953) (lf 3211569) (lf 1117015865775882304)) (node (lf 15235113123) (lf 14698569923) (lf 3457393) (lf 6493992579054663139336))) (node (node (node (lf 1138699) (lf 7305676342096147333132) (lf 1138699) (lf 1138699)) (lf 11216124835161333661712) (lf 135805726941383) (lf 8855301932278463594524)) (node (node (lf 10403094675) (lf 7305793441184017317910) (lf 10403094675) (lf 10403094675)) (lf 13356277955) (lf 16040845503) (lf 123158724870216)) (node (node (lf 2214846491) (lf 882802289357127728) (lf 2214846491) (lf 2214846491)) (lf 58829979623499) (lf 3547567) (lf 5534653800828964536328)) (node (lf 1035923583015338118) (lf 1777753) (lf 94567328989228) (lf 792708308187611144)))) (node (node (node (node (lf 1597573) (lf 972852292208951304) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 122610245001371) (lf 2031627)) (node (node (lf 7527046286980976582794) (lf 693635711844433940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 170428463505430) (lf 1974445) (lf 116559775711276)) (node (node (lf 86871553228934) (lf 7305658338692754096160) (lf 86871553228934) (lf 86871553228934)) (lf 125908377182341) (lf 3211535) (lf 15302606938)) (node (node (lf 4362346525) (lf 891820485338775620) (lf 4362346525) (lf 4362346525)) (lf 112713499443340) (lf 3473755) (lf 666607518621007880))) (node (node (node (lf 2483134469) (lf 7453151215494289850380) (lf 2483134469) (lf 2483134469)) (lf 11879686285) (lf 53332690018385) (lf 1008916276754251848)) (node (node (lf 1302667) (lf 891794095449096212) (lf 1302667) (lf 1302667)) (lf 1564735) (lf 16040911055) (lf 13422362678)) (node (node (lf 85232590831888008332066826) (lf 7969885240535582031904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1035937878814244998) (lf 3211559) (lf 1035940071326974006)) (node (lf 1335331) (lf 16040714439) (lf 3342697) (lf 7010456377123196321800))) (node (node (node (lf 581639) (lf 675616916899020812) (lf 581639) (lf 581639)) (lf 11745452199) (lf 15369789637) (lf 7527046286976412385308)) (node (node (lf 5436088337) (lf 8191075027137100775446) (lf 5436088337) (lf 5436088337)) (lf 106115691389089) (lf 1859763) (lf 109964048269376)) (node (node (lf 15944730714125) (lf 891813892429758502) (lf 15944730714125) (lf 15944730714125)) (lf 57729259970569) (lf 3506487) (lf 9395896332)) (node (lf 11611185315) (lf 119311307530389) (lf 3449251) (lf 7305658325498614562824))) (node (node (node (lf 614411) (lf 792710507210866700) (lf 614411) (lf 614411)) (lf 12953460911) (lf 1108016365720846534) (lf 8855355975473992138780)) (node (node (lf 12013723795) (lf 891795194960723990) (lf 12013723795) (lf 12013723795)) (lf 13624729795) (lf 15973728446) (lf 16644636744)) (node (node (lf 4228112411) (lf 96764003221552) (lf 4228112411) (lf 4228112411)) (lf 120410416455883) (lf 3162439) (lf 6124949611188743929864)) (node (lf 12416589991) (lf 6510288969) (lf 12885426187) (lf 7305766411889671651336)))) (node (node (node (node (lf 1597575) (lf 999873891047030792) (lf 1597575) (lf 1597575)) (lf 837764100167843978) (lf 120410617757850) (lf 14228185142)) (node (node (lf 385035) (lf 7305631310497920057364) (lf 385035) (lf 385035)) (lf 34638576050203) (lf 131956697825452) (lf 8855274919476792344620)) (node (node (lf 1543675913) (lf 7305676353091263610912) (lf 1543675913) (lf 1543675913)) (lf 8412670170696942895236) (lf 3326223) (lf 15302656096)) (node (node (lf 123705863954589) (lf 107759119499332) (lf 123705863954589) (lf 123705863954589)) (lf 6376005711) (lf 3318163) (lf 6493929528659879837704))) (node (node (node (lf 11074084997) (lf 666609717644263436) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 1585320401457315872) (lf 1035947767908483083)) (node (node (lf 1433735) (lf 972858890352525332) (lf 1433735) (lf 1433735)) (lf 11732417495893667069982) (lf 62129856913489) (lf 15033172022)) (node (node (lf 102814874558611) (lf 972865487422292000) (lf 102814874558611) (lf 102814874558611)) (lf 44535120453701) (lf 3162411) (lf 16643866678)) (node (lf 11208532131) (lf 62128917192781) (lf 3506539) (lf 693629116385280008))) (node (node (node (lf 1630343) (lf 693631315408535564) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 61029942616135) (lf 8855211860285916020764)) (node (node (lf 11879456909) (lf 6493992586751244533782) (lf 11879456909) (lf 11879456909)) (lf 106115624272032) (lf 16712130791) (lf 123158187999296)) (node (node (lf 88521223397517) (lf 891803992664358950) (lf 88521223397517) (lf 88521223397517)) (lf 57730333745161) (lf 3506491) (lf 96767761055776)) (node (lf 15369281669) (lf 117112082825364) (lf 3383707) (lf 6494019600652427411464))) (node (node (node (lf 1663115) (lf 882782499758440460) (lf 1663115) (lf 1663115)) (lf 11879686289) (lf 1108016365720617126) (lf 8855446047466539712540)) (node (node (lf 7748434236364146507923) (lf 1071939182068891670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15235375299) (lf 3252619) (lf 126457528238156)) (node (node (lf 6375858207) (lf 107764488405060) (lf 6375858207) (lf 6375858207)) (lf 981897982156300426) (lf 3375437) (lf 7231754255613330292744)) (node (lf 12416491657) (lf 136904298930377) (lf 13690830859) (lf 7453367386077380771848))))))
set_option maxRecDepth 524288 in
private def p17788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26f2537c0ef030205740a44a6d8292053407e84188a8308940dd854088df1024219446988d211bc26d4a6b89960a32534c25305190bee17d82f909b5299e50381e494cb12cc2784a63830a0b2a4e2c05b1389298606181aa94bf064c1654a5d853e05dc09a49cb8326272a52dc11700520cca52cc2f5063d295e1da833a939709844e54a55876a0ce2529c2ef14a30ed41994a4f816602c41654a4d85de0cca525c02b0639276611f8461098227640f24a298b5a28a2505ca0b059528be177833a945b044c0f14a2588ba0cea511c1c303c1287628580648baf118c2eb853a941709842784a0388c60ba419549d3818e0b2a2efc2610bbb0edc0644541847a150410942f585ea0bcc26d45db867a10122ecc53903c5175e50e832a8a1f01c428745d580aa280a2bcc0550af1174603b8a2e89f3015c27c45cb873e282a2e4c24114450dd603b83748b8f0e7451645c386b6274a032c05100c904d6039813483c701540f1408980e20222109c075042504de0398136827301cc09c432b80ae0caa043c071010d07a602a81e883cf01540f3437380ee0dca045c071011516f61df838e8b1f175c2c745218bae14822c0c5dd0b0100362ea800c8b6717542d945ad8bb228922b7c5d90b8515b62b7856c8ac315bc2b0454b8ade152a297c56f0a5d14962b785248b5716b42d545918b5a16422c2c5ad0b0916e62e885bc8b0717442c145b78bbe16e22b2c5650b9516d62b285b68b4315942d0458b8aca162a2cfc59f0b9116762cf85b48ae7171c2ce45318bb615ca27ec5db0a61003627e800c848f0a7c0bb8247057927fe02a89fe9493137c2b349ed80fa27b24f3c07d13cd27a603e89e893c3110c4f0437b80fe0dea04cc0790131025603c8094937f01744df437d80fe0df21c0c07f070107be02e81ee844301f4110421980fa086210dc07d0435087603e821c938701f44e1421f80fa087a19ac05f066901b602c806c812701e4049409180f2024204bc079012d045e02d8116937b01ec4de414b80f6052a0a4c07b02910cde02f83368673017c19c4a4789be13924e7c2f7139d06d602081b4936f01744db4a0980b62822076c0ed0233016c08c45498ba21522522c49903c1045602d8114948714cc2a1411b80b6060c08d4a41830e110c0d64a3f888606ba19dc05f0675158e2cf85628afb15942be4a3d80e203341158037010d14ce2ea853303a904560c18114938b060c064459580fa27120f2c05503c902ae21280ab0b2a167228dc51b015528ee02a82950af1143e2878088947309dc064427984f2032251bc5770a110dd617683748af315e405549ff848a27fa51ac07d049e03221bfc07f06fd145602880ab0a2a176428480650006280a141c283019128ce07281ac870701fc1c14a3180ba09440644a2f81a20e8c27f4a2b873601441768a2a945b0144515c349065528a62c383c48a3f147c0554a27815614542ec850900c90dd6244837489ff0d3c02884fe944b14540554a0394060792511c2cf04d9282e21c83c68af315e40f344fb801a02ac50584fa8a8f167c2a34a2180b6064408b45758baa15d2287c50f0155145e28b80aa938f02ac1e389c70a29084603a82108ab717742ad45958b8e146a2acc5dd0b29147628e80aa8a0f0b4428385589437069c170416181ba0582280c0db0a01284602d818f022914fe2ec853e8a73175429c450b8baa142a2a0c541142209aa507c03d13a114462ed851093f727ec13545cf8bb615022bcca0f0a7114ee02a8a1a8a1f14542ec850e8a6b0334115826a8a0301e401d809089f314d429d84f90a0214242bd85ce8a33146405544ff8156145428c84f909fe14242bc85cf8b9e019250fc5d50af1287629d859f0af5286e0de81e49433063c50bc05b023528560648021022d284e2888a118bb6153a507c5d50a31154628085508b9f0014195416180f205842e7452b8b8e14aa503ca070a6928362ec85348a4f176c29345778bb215da505c5db0a2d053603d814c941303b408a4a078bb21422500c07d14012816280853a8b7717742dd4a038a7602ac280851c9403096410e49ff837a078a4fec26913f702ac2a685d90a29173e02180908a07140c2e7414f80f6053a4fcc4ad09e5072e18583da839307240e584da93ef13744fac29909cd159e1fe84e48aa701ac1b445078a0e159a282c5ab0a0a15ac1694297852e159c2ef855293e7044c14b459989ba13ca291c5050a45157e2cc85ad0abd164e2ef859293e3069c224458d8bbe16324f7c2b105660a3c10d428b93de136a13dc28b04f603224f7c027005211524f6c1cf04b6086a4f5c3f302260fb24f4c2590431279e12b821a93cb004c014831a93c70ac415a807d0382096410d49e1876a27224efc2c10561277603f83af05ee0e0a4edc9db102e0d1c40549db93a6206c1a5880893b309ac29a85d90a99275e05880b50865275605a80c50359274e1ac8345101d0cce02f833293a30164070806c838b02ec060802c8387070c0e284da939f017c1d78332939b017c27284df0675272e1dc80c89393061c21941b581c201641b3806c835f06d405881ae89d3137427449c78bb2161a4e2c25b0439270e0e38218891f0dbc24749c186de10424dfc473136d26f607e814a93770f2c1e6802c8993099c26449b985720a824dbc1c704ae07ba4dac4230819) (ReplayFast.packedGroup 6 0xcfc02c880507b2205a4d3c5db080e18bc48289a580b2206a4cac81307161e12482c059068e0d0423f88008c5f101c2ed805f00b22024317835108fe1ff2317c40700b2017c4074407880e18bc1a1835300be016c4d388f708862bda317c5db0c5e101a465c35d132d205e00f800f102d11fe1ec847e8c5f0cf400f800f0c5e0f6440bc31f09320c6a317c05f00b6205c1a4899511de110c3174817933a23cc2218121125d1e561a4834f1209190e4ed881c880f101c27c86428f1b1e341ad835d13551e364d2835f1351176e02f80590bb617ce3c988b706ba22e22edc5db06921e322edc0590be61e52203c43507e2176c203833d09f2101440b485b8682200240bc059102d11fe00d800f0215101e23f85db1196101c48283f110b524161a689b0880f232c19e84f9080e1ebc46dc343133d232e19e84f906be0d3c202885b80be26923d7c05f135111fe2ed847f0f1b0d3c45e447f8bb6017c45b447b88fe133c23d4773817a02bc0d9462d8c5a24140ab88648c5b05640a9885a8bb718b41ae835b0bb60cf427c805f080a26aa317c121125918b61f8805f0bb60164405833d09f21012310c1b915e1176e27c85da880f0f6420345db80b20d1c1a483450bb6207230fc61f0f1a1db40aa878a8c3f187c3b981570f5d187e0ac81530ee1187624a837c8c37017c02c87f1068e1fd22f9c05f00b21e5c1a3879289f32b4430d84f9022617cc1fe861c8be713e4089861e89f317cc30d80bd13ee02bc0d98ad10c4218b4069805f00ba016c46b88d9119e23141ce846309f21e6431781e48f33002c0018a368c5f093412588db09de232a2f9c61b017a27dc05781b315a2016c02c85f30f3218b631683fd0c5d17ce08985f28c3702f44fb80af036618845818b01160a044c30d4b0580be016c02c87ad068e1e9a581c05f00b60d741a488f9024224e2580c05f00b21f2c1a387c491930d241a3881e8c43137431084e48c6f0fcc1fa8636913704743d0488b91360484093888a9137226c08f88c895ff1ea408e879495fb047c4744afb853206ca57cc14302c9188657d8af909ba27d430d805b00b2044c3d4461b8c42067430d4afb95f202f405784dd13ea06cc02c87c695f32be4300458d8b1a27aa316c637033a18b2446c121024e223257cc4dd13ea0ff405e80af0366016c57d8af90c6e18b430e819d0226234a57dc05b11fa048449e4af9817a02bc0d9805f00b60d3c47b8af7824224d231dc2c105c118be31d819d0c5d2bd6225847c95e710f42c6c58d0b452bc611f85d495df13e40f24aed81f603c40b24aeb83722ba612681e495cf0f0c50eca1d0b112b9601d80db00d92b8e1db833495c3031405a81b286f70bc41bd4adf881604e256ec05302fa147217fc2ff09b507a612281e895b703e408b4ad98352111a56bc16702d603bc0a74ad587660bfc1be4ad38b72165a2aec1330ab9285602d8a1495a313742724acf895a2b3627084f083970ff40e54acb82ce059402180949593128c2454305860a0c440164ac7808e0262533ca6700c92b16562861893f313844fc4855895a1332427cac710aa0e1c4274ac787120e2c4794ac5957a2b0e26e84e69583137c2734abf886613da55ec2990c312aee1fc83da83bb077411c4ab980f201ec0b44ab380f201ec5594ab78956167c28e4ab580fe01ec213841c9567069c0b34ab186de1032556c07f00f62ab2444c887104205544444aaf80f201ec0b34aad8792107a2aec20b054a12342dc855c94f30e8c53c4aab8ab61552554c021016e045a42ec15902a62172553c263098d073e0238094839b07340e784da954b136c0e782b4954701d411e851c874b01dc1d285ac9543092c0bf8518953f039454ec18501912a6e0728a99830e032254bc3b706710866127822f0382086254ac18504a60b64165496b85b60b5c4b5403f807e01b252cc04d14b12a4e1c483871065049641d812510412a4606e8838951f0894108454189121502546c0490215190601b86409517094c1654a83891212a2325c07d04b20322324c04d0059084e11e81bb044a084a322c3ab08be0caa320c3890456022431eca1304d518e60c4863181ea045a191c3af064517ae0c582ab04b20b2a274c2ab13d108de11b80df0129043614c84e88213043400981088bcb0f241ed432385ee0cd218cc319002e0c8a2cdc3c907bd15862d2843c8a93050c20d452f850e0b92226c19d08810b8e08283de8547113c226802c85070f2420c415b95061924322849b0bd618f42cd85610a5e165c2a486390c8201cc0388075045a098c133863105460a0c0ca81a702b61792141c2e30532192a13ac27505052a060cf84468c7f12d4064419f834a067c064463d950618a431f863d150213743254a89861a0f6a540c6390c82109c1e4841909ea13c41308a808c5301cc03b8410854701cc03a82b705460b043144a878b06165a31cc63915061922323c1c1043518e631c8646950b01dc0388a848c8f01dc03a84910c8d18e603b80710b7e161431c84990c8918e631c8a85877e0e42276c4ed05612a0e249864495030ecc25d4a7f80aa15ec50f8a050a32001c0f24a7d80f203740644a7b85de0d841994093808e024a53cc2ed069e28de1958a3700c929de1da818114e210540d2843294eb00cc068835700c929ce12082cf0a3a158c15e4a71882a)) (q (ReplayFast.packedGroup 6 0xee44e44b09815a02dc0d98aae960f2034016813f1421073e55c816b02ca073c09f80af005920361478291005916fe4f782b3016616fc4064b0585660ac403e84d315ed232e4658aa696070b0416f4b0182ca05a406e81b295fb0efc57dc36f0ac129160c68a4495ef0b044f782b315df096c2794ae989b21344158818d08662b9e1dc84f295bf031c21949ed855e27b426d4aa7858213d2550c313153f0bc41be49b5851e113c26d4561884615844da4a8589a20f542724a7188fa11e4535c3b706652916061819313dd28de225845a938f00b414784068f5f1ebc4e34a2989261ca24edc9db13c612543f7837e93b7278c24a89da94230ad415889e784b2086a4f1c4930e59188606a86208093013402483de8bff009c10d45e787d220f210fc5e7043e0ecc2ff49db89ba1ea43f784f106fa2b5417e841b0552136a4e3c2c10b09270e2ce857a9363134427a49ab87de2b422d9c5b30a31205e14484cc811f023c40b4279851209e24d3c4dd09e126961ff84e4808b011404c42ff85fa0bfa4cfc3b3019125ae268841a9197134c4ef48c985ee0ebc1be45858b0a13d242dc1990cd10b8e18a82e28abf03bc0834327819a0c9a152c55f054915862ac8560902f042c0b448118052005c085480d8366059a3d7c2c10f5d202e225847789be11da3f7c4dd14c9168e06c8a288b27164c2d147db818606ca2fdc1810191003e00785fa8fa3071c12b82208f5f13dc27a84e10ee51ea626e84f48f4306040d8479981a62b9a3cac0551541022601b80888be70d3c2f9462982f22b7a30bc253153d172e06b85ca8b9303542e4437587460dd2309c18d14e1181612b89c28b7f16fc30280948c23086c12d824f099918361bf837d07920bc41ef421f86fe0df401582fd0a92087a304c2010999181600a80170436031c1be45ff89e213dc26882ab083517f623286428bef050c20e45e78286106c26c82b48b7f02cc05a821b00560df22dcc3b514f516de1df843c8b2f00ac0f7458589a60aba2c1c4f705c21284553457f87f211122a5c1a7088d12460a1847e891f139c272847908ee0ed453d81f308b508b63cc807700e208b42fe854b0c260ef41c8857f0b6e01d42488610845b1834247854b0c2608b424d84990c22179c2ff82670bee160c2df8585150a1824213844507fe185a2c1c54b0c2601dc564815b09c227d430b448f8a96184c116807700e201d430287950bfe18a42cb85830722130c2dc848e8c5318a4302448f891e18423ccc5ff0f2b1264306454b89261832116c07700ea184424885c10a9601c403a822d0bce126c306478d89be27d23c4c3fd07b61344272478789ae11f23b9c3b304b612ea321c79915dd07a60de81e88c6f0d242e145d9856a08bc4f145338372092c0f1447f8792106a203c4db05ea0d2e229802c8603071c4f340f580720d4418040c181ea284205fc1bf03dd02f612080d9098a271a048c047012100d62328ae8801f016c02c800f006a2c143d4404f8a66144a01ac0bd001e016c1a4834f11f9003e05e803506860d241a7800f133d00d623f800f801e0d2c05e8407006a047c19e8817009e01643e3840508860fa440c404f87f60fa427c4035823a101a007c407023a00d405e83470692016400783950f0d003e19e80bd068e0d2402c801f001e0c743c380af001e126c04a4035817a0d241a58407017e00d40608637067a007c007801d0c861dcc16d8789063a0e1424e8a45019e0d1c1a4805d00b2013c3ed87ef0bb21f423c4c0cf068e0d2402e8059009e11643ed88150fde1f441c485d88c870d2458040c18182007c1c9837c8c6f0164580844307d223222ecc1b9047e02241938513021e17622a3c2110a8e2a8a30dc3d309b50b5616a84410b5716ac2b540bf880e016405e805b017e1e841a48afc817f0164203811f0c361fca05ec407017a047c02f805b017d176e13382d48b87176c1a983571351153e08f88f6817f23dc1ae88f8817b016402f8809017a170c40540bd80b2017c40480bd080e016c3d387f1067a007c0078113023a04443e28443101a02fc24e849b063a11fa05fc39f00ba017c02c87d7017e02bc2a78637047e092c12687e912d629ac40846378c86017402f80590fae02fc027801d0a3214e44ff86368c8702fc02f8059003a01d431bc21b0fc5153e05f80af00be016400780cf01b21e043f48095092a0b6c14640bd80b2017c20387f100b2017c02d87a7067a02f405786371016101408e8afb0f8911fe02f805908fe1ff44048351101d11fe02c847f0be6201223fc341067e2692203c54f08fe017c02c84070ffa203c02f80590c5f0d4440445f3868e216a203c40708fe153c1f4805b00b21e941a087ac8a9f17cc1ab83530a9e1eba044c22b011117ce2a7847f00be176e46589928a9f0d3c1a1840708fe016c1f488f488ff0d2c23f80590a9e101c02d83e90f120d3c447454f80be01642f9847f06950d3610589b88697017c02c854f0b860d2c2ed880886970d2c1a6881a8a9f153c3c685da8a9f017c02c8642880f153c31784070f2924160de85d48f1b0d3c1a489b08c5f101c2ed854e8a77091429d45db80be1e322a7c40700be01644ed880f00be01644ed881d00be01644ed83451035143e27e854e864f08fc0dc822b0a1e022419385130a720792203c5db080e18bc482833d134e) (ReplayFast.packedGroup 6 0xae4283486391ca13d242cc3fb09c905660ac815702a6218a0acc85902b2240a44ac8951069224e44981551139225644f815511292266451883f02aa226258ac15902ae2422027c0370456013c0444b11804e041a583c02506392c16204814a911f04844474afb80262bea443c191142d1e2e44381210f152bee014831c95ef00ac014829305e909b611e826c92af255c14a89788cf701040368367089119ae33d819d0cd52bce580818302c92bbe01e810a95d703840d94ad7942e0464058801300d92b4e1d782f7067516d62308aeb0a7a16d42424a7f94fe0cac004800b0ba92b26213841a878b0e6c1e24ab9809a0782552c0e103592a1e02687688b9f11942308982842b085400f437383020522045c2ed0746015c03b81750a3e145c2be85cf0a220dcc10881330115289e0288a268c2b0e1c07a460180fa095c064400f801e2b4430a400f8c2a003c1fe860094e703440324549823e049c46b44ed89a613440a184ed0a91291624981e0934b047c08e87ca81130334044432780ae0c9a39fc17314e5123e26f848e84e70a0413980c88e771cfc4d2873b08911146228833293d7137427882610f51270601e806c936b138425c84f2935b10b422349a58e7e2694222873b87f61cea21ec4f304b610f415980fb029526964d2844309ca1cfa4d5c1a911c9269626e873e8c7f12cc31f48ff84aa2a6a472c2c505860322470c427088d235603d807f083d182e03d8079015a02dc30548c981b60252297c1a70a5d226e31c878e911711c426d480b834e05aa3edc0b30fb51fc60c0814e8f83012c085478f91161f0444d878e8f9301ec03e82b48ed301fc3b447ab83260ac2150c20b05411e260c5814e8ed30bc4016472b8e561eac09388d48e57047408f87c88dfb1bf434a413b827605940c180fe8e070f440a0870308ae107a381c41908360df40a081c48dff03e426d46fd8daa082c39946ef868e0d743f846dd84be07ba348c69116011b164dd802d02060f72078c0f101e6136a348c18702c9182e0d981628bbb067c064808d15ad174e38183bb0de916a61e7837c8ac30bbc19b45538856111a2a3c2c105c2132c27944f98022042c55c449189be269221fc2c7096a13ca21ec2c715de0aba047cad31381007e00f808f0e590d2e228834a881f114c2074307860e0f7a1c7c23d0a8d0de6543838e811f023c00f871e86ef0ff437742d587fa2b4208ac7a9022a10ca169c5d30ada176a10fcaa51421023e21f843d043e125400f808f0e560b4c37886910782099c1fb819d05a90b8e2d3858f0b010b4e36b86dd0d6a1b941e083f70226108c57983ec811f087c26e814305a60f242488aad083e0b8c210837909f2203404742d3887a154a08ac59907721ea2047c2d3022a284415a82b1002a00740138259039a0b2406483c9011d0b4e217837708390a5e089829705a513261d8843288ef2b4c24543f180be17721e9c02b07a5087e00f8729087a007c37886fd0d820eec23b8717043e10841f8858c88ef1bf41dd836f07e21582227c143162510fe2908143148910f600f8ad107d70ff43854325884610fa096c25b0435007e00f87090c16007c22784930e22050c09685210db6126410f842113561be41df868d04ce10f42d385a90b1e140c1f584c9098e0c9422f84a108ee1c3210fc143043e1072361c3bf0899182e24c8493003e113c384870f15fa1c1c37c871106de0efc3b4448f8896123a303c0c704b62afa2dfc0f9023116362c6843c8b7b138427945938722011c0b44581884627aa2a9c40115a10c46188845a8a430b04582445787620df2227c01f0e25103e0f5847c872305940b480dd01290e0600a802b0635073e0208202825b135c2278a10822b01ec0118a10803f04b4249801f06120c4c5888317061a137422b8ad1150a0fbc1ec89b509b60e040e78291022a2bea1c0c60b0c0e2c1a096c01f06260c34588849306120e043938405025a164c1a189ad0e661c141b7871c86870efc1e086e8825b0fc437b401f803e1264249878909ba103c1e48aad0922050c217843107b60f7c4da8421083e2bdc50483ef020213e41b688c90b7e0b1c27780c91016032c0f78b15162e154c1df843d0b4a169c2c085bb0a4216f41c8808102ce065430b86c3022604b447b88ff11c223941d58343048617f2361c6c515921b0a2a9c6e90d721bfc1e081130aa52c5e38186f50d8e044c1dd875c962b1bec39286bf0dde1c8408983bd0aa70ca447b440f803e1e2424c849315fa154c1f98afb081e2c52522c4dd05822a9c2cc83b9086602dc5224afb95f6164e381871b0e621bd41b783bb0ac1103e00f849909261e2457e855309b20f342c9811915a20f5c5898131081e2bee58b83bf0e2a1b1457d86bc962f1ba435c83c10e2b044c3ae440f8e061c6c39886f508460dbc1dd840e8aa71c5437d87230e4a1afc377836f02260ef447d8553162b046408183de95fb0dfc574c3b10766269a2a9c3cb079a0e0408c88fa803f2ba41e48aad0922050c217843107b6107c202849906fa2324015801f1422134c57b85bf058e154c0644ae98932124c57e8ae90e4d2bf61f9872695d31ccc38e873515fa1c122c9c4d105822ba4553440f887a164c2074b1396020ac40c2816496230f242488143085e2a8420f4b0f85620acc03e880c961b01ec03e82b29617))) (q (q (ReplayFast.packedGroup 6 0x12160698064886f05dc41d81b510660ba442084bf090905de00c80e10c5601641ce80570c6a002400582ed106e1cac1d9817708c620a412f80c902da061c0c2883d106210dc05e864e82ef038402c839d07ce0f8c410883d030618e450a88ff1396208c12f882d106205dc41480d915e118d631a872b90820014327463581c218ac1ce86350656118c1f383e31052208441e825f03060ee450a4635803203843158059073a15ec50f8a050b121cac326882d0c6a0f1a395ca1f0b1218ac1ce83b9107a10dc1e3864f905a1936100882e878f036426283c68c6b10dc41e8187019208ec12d825f105620a40de863388c60792316c005107d18ae1a48345067e1db441d81b51065189e12d83b30ee60df401584970435183e112826a890b117c41983410c8a270c24242fd87620bf22fec075120917e641585eb1045129e06c824d069217f2060c4610a7614f42b284a70912030441b44a78982118411f84a68beb130423085f100ea01cc003882b104627641558259044608722f8c23f00aa17544fd81b7037a088c4f3882a8bdf07fc41740c19072001441a89dd0bde030441845ef82fe05dc41e8417104503060b680c1104605d450b88208183105c41e817d018220822e2c83908ba08fc2f68515073a0e841cf8835108220f41788825024220840c885c48bdb00040038a6685e311740c383b500be11cc414883f047e006425c80c9107203843b6835d0bd20bc441b45e980ee0e6c28a42f1907e03843b68473105211740c384ef1062171441082f1052a20cc53f8a0714e9178e1cd85e1939e20da178c5b905e2061c1d885c5024a1db41b183328b8b045c56d80f708d107d608b8820800b117c1a3824309860e74002832b0af6167c25540058986090c22f839d000a1714255400580160014261824301b21784135822308be0d1c285853900ca07943b6882903ea209c11283011055178622f824309860e742a6856f09551676416824301b20d242fe88290b3a170e0f9882e8b3b20b441f845f0692130c06c882700620194243c50d0b3a121a2d9c6391045165e05f82068a931524114822510951526422822711bd151623983b704be165c19d452b952622d227dc4fb11760e2c41c44fb871a0e1c41b44f981a628741e243218056124c1904483809a0c821e2c387078911de1248a82881b0ad40c582ae871f03ec0a44371808201b2132c349067e2012107c3bf08810836133850683bb0fe4224413787f20f7200cc0190c3103ae1b784770819006600c80bb004a0cec00c80bb004a0ccc037cb21148d01861148227114d006600c861913ee01bc07580b70042045c056801100f6041c0d58061026e047c09388c0826f1e2c448406f80de03ae55789f7016e02b407581b282530d3c2e140eb8042137442c84f880df27dc05b80ad035602ec05c80b7015a04dc3018a15155a04a41fe806f00fe047c093854911a2233c20580ea82530184094872a826f004401081070bc602dc03c802100f6045c44481130be903ae1a7863480df02ec05b8aad07f610ca00cc60f015a02e40378019158a124c146406f8936183a00cc60f003201bc59180ad002201f403d861915a22b0c0ff806d06ce0ad426b845a811718b444a406f8c1e077400c808b164604dc14e80b9004607bc05b807f00de008403e807b022e1e1410685ed041e03ac3f487eb0fbe1ed43ea879f074609140de81750ba903ae464807f00de01f403d8265044e099c07587b30fca1e742418175074616ca107c07f00f201bc03e807b0ef21e0c3c087710ef61ddc3b781bd074605d4578420d80f2083c106878108c61dda107c7e908c61f52106c8c9017602e403f806f00fa01ec075845f08c61f4c3ec87b10f361f74113823d074605d425d84bd13f503ae464807f00fa01ec40387e30f761f5c3d38245037a089c0ba80eb0bde08441c7854506e214ac09c413780320b042fc408b8c1e112c270847d011607ec56186188117183c22584e108fa077430c8ac303e617a403c807d01071f340418775044a1dea041c22704521f3a00cc60f00fe01e4037807d00f62b142f880190bc2189c3268633161a2aa431587f705721edc3f0877d0ff21f9c3d1820d0416083c06683a305da05d4075808b0a3613ec1b7852b010604da00cc60f0be2006401280210022008c03d84dd15a22b0c2cc8963089611f40f98b0f0526193a4b1c599017602e424984ba8fef01f403d87e30fee1eea327c0b90046080c0f7846b146e136c1ea86028be302ec05c80ad002217c45688ac30b3201b40ff8367092628dc25d45f18c9a189c00c8025002201f403d8ac50c6607742f884930c9e2c3c133862b0572082c4b14b258896138423e41dd80f201f40ee4b23817202dc56282ca8f0f134c3c34b2187fa180a58fc22510591fb62b383208f0b01e43f6877b01b21e123f6c0cd019e1fb23e6c7790f9a08ac3ef47f7853e1fda58ec02b00520a4a58dc41713912c660dc823f03c92c5e0e08a8691ab23542194413830e060446542fd85fa104c1c14a4b802a292a247c48f134d23fe1dc88fe8f5706343d548d782ea05bc0bc88d69193014402980570f4d09b606884c504d900ee01d88c892f3012c1ed40f381de03cc20d495592f2118c4aa4a7f8496079a4dcc46314fd17f61d585fc920712ec1dc84f4913f096c11045079372) (ReplayFast.packedGroup 6 0x118412681e50a7a15941aa401d804e00e40fa845d003a07ac414401d8246008c00e8039031201d403b882b106e093c1d7836381c603243b682e781ca177a0c4c24d0742034c0db85d48247008c00e817d02e205ec41e882510620ed430b40f588ba11cc2e3883481ab08fc0bb882501aa0edc0b8805506ca048c22e83350646295417382ef106e20f441983a5152615c407a883e824708fc06a81b903ca14dc5028531024620f41cf8add00ee1782091c3b7139e16e4199883710660b9c30a883e81a320ac01fc075044a27ea01cc1230eda00e419e803f01a220d2091c039107200fc41a80c506b60d4c21b4039907200e41cf883d0246143c3b64123907200e41cd8837007e20d4091883b02570d944e74123907200e41cf883d032220840c380bd8246209201cc0bd1062063c0c98821107a00e41f2883a807300e43b6803f106a0d94068c0c50162062205ec83901a6034401c876d007e20d406280b1017a2084095836503130ccc0b6c01700d904ae095883a817b02f4414883901a606240b6824b14750bae091883a831300fc41a80c500ee01cc41b882305ee06240c68821107a0f941998365107500e601c882505d601cc41181890dfd0bae41c80d301a202f4414816d06f6145201cc83901a6034405e882902da00e40c081850eda208c418807304961452069c0d301ae18820b9c1771049034622e803f106a20e40b9876d02ee20941b3836306ca20fc419883b0876034401f883515a620e405e882900aa05b4061883709f60bac1e185890b0e15d42d68615048a08fc413882b105a0704117821a86cf00fc41a80c5067105ce22e803f106a05b406283e306ce0cd419182ef106e20cc03b817287c702f4414837b849616cc418436788ba1dbc01f883502da0d844198033144e034603b80d082e700cc513403f907200fc4108183104a035c1ce8189104601cc0b680bd105201540c78831049616b42c38191107a10e40b9876d06920f0c1c2851b0ae603142128409081620dc513837b006620ca0b9c03f10422b5c41c839d007e20840c4882300e605b405e882900aa060c41280d7031e20c41258519143e064441e836707c620ea095c1730256210201fc839073a02f4414805502da0f9c41d864b104a035c1f4883d03260634418882304960a540398519143e14e4090876d007e0d9e19e8367107e280c419403f817a20a4058803f0a65192e0c385e68a6714cc413450f8322061c28740d195a620da05ec16d017a20940bb8181030e06143b68823107a20c4039882f03ee07cc41f882d104e0344120803110720eb61ae83ac817b192c0b68121104220bc0c78189032207dc4188823107a20fc41680730ee620e4028835d073e02f23b9c1211042064441e843910711dc606a80d10c4320940bb876c8a9b29ec41a43ad873e289a0b9c83b0ede1db40b680c5018605dc4128123104220bc0c481fb040207fc4118829105a209c0398055049606e406a81730baa153422e85c9097a12ea095c183104a20bc095876d0312208c0398191107a05b41d6883f03f608040ff8829105a209c23086208edf20ec092812b03062092326c3a11071192e02c876c8bbf048441245d7905a16d60fb882e8b6706140c7850f8dfe209221bc83b14f620ca060c05f00320324325825d04a620ac414882d00ea06f42d980d101822bc21aac24d073212aa195c3b706750ba60fc862d105905de01c805983f620ba01cc0e110520d5401c883b00b220d41b285df13a200fc4158017005e209c0de85b480b300e441d85d7107a06d44198355105220fc00c80e108c60d0417483a9065615ec50f8a050b1214ec415825b00b220844e283b3107220dc326882d01b213141e24059807220ec2eb85e6807320e421b8355107e0064070805902ee20d41db85df105600e406489c5030e20841f2883c80730d54414883f04aa20b406c84c50bde06f41228833104e00e4112860f0a1e07522dacae308ba14ec29b84fd105e07541008b1e86ab0d5421bc1b51076010441f80e100da0d8c41c817710690d5641f8829108220cc3b7843710760d542f785b4886f21043b78833107e20a421b85b506a220e221bc83f01c200fc1b28839086e20d23b7c83f0982193a2dac5b5104d18c619e8357066a0bbc41945df876e038402c807d04b603244e28187104220f41f2883b06ca274400b8a6a8b6700642318461106a177c42045a384ae20ac03a8251105a097c4208053047603641d084c3156d09ae2b284aa8493130c2d1416f80ea11cc41a8057107e032c05a80b1016602b40b7876d01c2038c41c8825105a0e74262823d044a18c44fd416f88e620d441f80cb00620d3c03285090a1a05bc2a8882d047a089413584c5107105be41c816f073a0e8441a8473108105be0728825019602c403a816f0492210423584710b661bfe09088208b67045c07b86fe82df014409085ad104205bc2d9472b824207d2324c3e903e90bc641781f3104d038e02c80e3019105ce0b982410b59027604e80a7073a0e6c1cf83a1106a20dc41e884100fe2b4c47f82f110590bd617a86488baf016407081b5030e110c4198aeb0e5620d441c82e9073a0cfc41f8019086e0ee4064823b04b6097c41585d710511cae1b28a550f1a1012318c16d02e205bc4108631104518d6231883e8c5705f40bc85b31041)) (q (ReplayFast.packedGroup 6 0x4e441a85b9076a0d94199840102830be41ef4139873a118c578413590820ee409a883c815320b42628771076e0ebc420883703de06fc0e388270a8220aa052c35d00a201dc12183990492289c549802f05de071201ac5b5076a20b419d82ef106600cc17b8837006a20ec1ad84f9098a20fa01ac5b905e220cc5698033106e20fc2da882d098a13e2005ca0d0aee00d4005864480a71dc42e2402180720174300882b0a1215bc00c80c91462097c416884109820e9c23b401b801a00e408b8124801b00a40f488350152208c006839907520e8c13a883c801b06240f4883502de20841f3883b014a20a409c883d0152208c00d8021001a05c40bd8825106205dc22184ef0eda21040298839094e20b454d82d915c1014e22180b3018e272416181410f41003612880a51052079c41881e9106a18d405288290152208c0b7882100a6003401385fd0baa20ac0dc82ab09d217ac413821904460b344fe882c83cf07a441a816f10420294414829503ce0a7c42082470c6a0034052857910510a7e052882903d220d400684650af2094609c883d0152208c0148077106e0ec412841e7827220f405488230052031c0f3807704eb20dc128c4170705079e052882902de2084029800d0a3214e40f3884104b627fc41541e783d220d4006846503cd02960528257105601d40068251105a1dc40b7882100a60974418817b0a3a158c13a8825059e05ec08982be84eb029412b882b00ea0034128882d0ee205bc410805304ba20c40bd851f0afa097c42080c7027220f4054882303d220d41f3883b088609d44e4883708120dd2052c0a9104603f407d8027014a20e414f876d03d220d42da859c814b0294420429f83d20ba441a427587622c6a123c0a9104600a4013807500ee20ac123883684d70fa441a4247876608840a38382815302a415e884102de208400d8021007209541b182bd108205bc41081e9106a0ee42f3413983d220d409ac16f07d22082054c1e9106a05bc41082bd108202a41358829052a026c41840a9905a02a441882bd108205bc41081e901d3026c41a40a981d21dc40138139048e04d4054882a827307a4140883481d31dc415e884104d620a40b7882102ea07a441a800d01d200a4063826104b620c44158295053e09d41238139074610241c18836857b06240b78821022607a441a83ab02de20840ba800d00e609ac41484650af109ae013826b057a1dc4416825103dd0af613582bd02de20840ba807303d220d40068355108220bc0fd883f0eda117c27f435584d6009c36e42bd83d220d401383ab0dba2102135c26b107d04d60f4883502de2084039817501d200341f3883b07d220f4029851d0ac6145c293873f057a04d441282cd02a228fa123c1e9106a05bc410807302ea03a400683e710760fa441e80530a3a158c28b852714ba0a7c12381510e7e0b3451f882484d707a441a826b05030e7441c426b831211740b7882102ea01cc0f48835001a20bc0fd84ff0ed9016602c882883d305bc410811302de2084029800d005207a41cc83b5075e0edc41e8837107221040be807701a6147c2c583e5107609ac19b833d06c220cc41f84bf078909ae0f483b5107a05bc410839902fa20e4069800d075e20dc03b80530a3a167c1db884108ba20fc25f84aa83d300a40f48332817b05dc05e424f94e6000c0f141e982de2084014803906ce20c412780a702e205d4412882302ee03ec07e876d050220a419d81e908d22a44060c0c1108107a60f4882d001a00a419d845d08d2079c420853d098609aa140c25d0501093e1b38831067a05bc410800d0052006c010824f06761db422e8125024229ec4128833107220fc30b803301a602741aa4367867a05bc410800d0052006c0bd833b08ba093c3b68125024229ec4128833107220fc04e803301a607a41aac2eb105a20a42628473144e133431242eb8bda15e2127c17706ca0bac41241e982de2084029800d00520d541288253049e20a4418882b02f601d40f481890a310d560b788210036008401c836285e30d7441f42818042006c01c80c902de2084014817d02e205d441e8825104629dc07d828085db16d4414428181f20cea0f4c539144a07a213ac5290a7206f4122c29503c50306060883e845f20dc22e8ad28313034c41c417388c220fa0b7c039142d03e6236847509b502a614e8220813f2094090876c801b003404f88410486175a04fc00d0476009c0f784b7001a08ec00d8021004e00e4064809f044220ac11e882d015205bc17840a9851212ea04fc0210476006c00680290026009c406809f014b07bc051c46b1115027e01480210036004c406800d0476009c07c80fd104207bc23988350562026e1f484ef1079003611d80290026006c0108027007220a4126824b047e09144208831105a20ac41c800d0c2e038c412876d013e2034155821b0bb209d441384ef097600c441e84eb0872026c07c86fe81371174054809b09b611a441a883f069229e43cc8837070a2b5204fc829047e20b401c802104760034125883100360324122882b004e27a414082ca801b20a41268841076620dc1db883505da0ee441e8839048a20ac11f882d049620c405480a50146027c11d80e9004e086c110822f053a0aac41388230372102c31485290a5a00342d08031084a1db421c81728247) (ReplayFast.packedGroup 6 0x1405780590eda003409088251522002428480a71066000c29c800b00ea01dc4158b17106d002e02c876d000a032c02880a50a31000e002816f104201643b68121104a2a440048509014e20cc0268a2d00b21db40538833000a02bc056800d036e000c016805b05de20d2004c00100b21db40b78821105e048441282d7000a032c0288a0d000e16b4054817503c627fc41181b7105608cc274400780ea01cc2fc400182de208400280590eda0004173882c8003001406580590eda01440b78821106205ec00085190a7216b428480b5001220cc0038829052a15e4127883908ba018c02d8a2f1069001e0b78821106205ec02c876d00a2001406580010b5a14240048833000e00bc0188827037e001405980af015a01643b6800d03de1174016876905de20dc41a85d1107d001e0b78821106205ec02c876d00a2001406580010b5a142400680390e5620940058a90800320c40b78821000a02bc006807500ee001c41588370002209c0e08a87106600242848a0d048a170c4144009800a01643b6800d0072029c548801c8003098c02c81d30406001400d8825152201643b680751056002400080cb136e117441f84c506ba019428485770ade03d42558840803701643b6816f0dfd002e02c876d000a032c1788064800b008441a800500160ed4315883c8017008441a80590eda00140b7882102f620c4029803902ea208c03d805f02fa20f44e580c0800b20e40298021106a002c0028829047e01643b68771003620cc0198353144e17b403b822e803702e4415807d00a6008441a805f00160014414823f00b21db43b8805100720bbc00d851900ee20dc1d780c904b62104050845d0bda0cf44e740a1800a20a40b9815a8037008441a801b0666006c41c8053004220d4005800510521dc41db83af108220dc2618077066e117405085f1106102e641c8053004220d40058005105208fc02c876d0ee2014403a85fd1546146422e859f0a16029c41982ef00360c8c57188371082122426184a8803701643b688390a16029c4198021106a0d8400d40a780660d4c24240a180a6002c0028829047e1dc40068039014215e2029c0590eda05bc0928053107a0e7c41c4053804220d42dc8833107201643b680a7004220d4005800510520e6c1a9883700a62b4a054c00d0072043c0fa40a5801a00e408881f4804320e40058005105208fc02c876d0ee20d241ce86350c850016005826300b21db4002825f108220e4010809b8b3a20d2010c0a5000a097c420800b107209744188257105608ec3b880590eda20fc1ae809b03da209c1918020814b001412f8841001620e426183a104ae20ac03a825d106208ec05c805d0ee201643b6800d00720cf404d8827037e18b441a883f014a20f401a845d022e20840bd85a2814b01643b68051001a05fc1d685ad005e161c05e409b80ea0144018822503760194284850d0a7e1544109821101a609a415d84a50b5900860df800b00b21db400282571056097c42080c70172017400688370912008453a8833009a00b41778835069e117c0f68752800b20e402e800b04c600e441f80190192026c0548835000a04d204dc0590eda20fc0058771001a00e406a883508e60ed41d78841107a20dc0f581170136029206ac45d073201643b6835d001613143b88039000a21041dc83b3107a20dc515857b143e15442c483c70b9610d441281b3059a09b4137882b04460c02069c23d0c1d026e0be88208017002c416405b86921212005c00b107d0076395882480170bb40058019007211842318841106a09541f8400b80b21db400e805b00ba017c4108189105220d41a780d30c460a54418882f03fa209c01880650a12002c04d884081a70074069805f00ba11ec41a805b01362082069c0590eda0174414805f106a0624418824b0502035200ec0d31082006402c876d007204ac00e882908f609340918a35019220ac0c4825300ea14ec4188539027205bc410817b052a1934175413980b21db41ab835f106620ec2dc864d0f2a20f200ec12b01a6210400c80391462007441a81f1104e062409c401d801a0cc441c8177005e00740e2417780b21db441c835d097e121c242412b82560bb209cc0590eda00c4006803914f220dc1d88649107904ae069884100b21db401c824d024628d441581890a762834284812b106a0eac06a412b80b21db431880590eda0194019816f1066049417783610669048e12680590eda0e640c480d5106a0ed41d78839107a20dc25f835d0bd2048c0bc817f037a208c418882b055608640dc882681ab0d3c32140d3803201643b6803904aa20e406480d307320edc1d983b9106a20dc41e8a2b00ee15ec50f8a0514f200c441381f110521e5429d88311056086415582a70bb102f601682ef05ee20cc41b83510789016632780591071028614a81f480b30164006803903ea08fc3b8883f02ee20940b880a1106a0e741a389b8814304e40bb882502e208fc02a883f098a1dc405080bd10760d942f1851d0aa21724418882f0bea07fc42080d5104d028611f883f00ee0284003883705ee0ebc095883b06b20f1c2c48539144a0792095c077025620da09cc177104a00e421a8439107a04e403b8073106e208c1d88417086504e60bb882502e217bc0bb8825087620ec21c883d086a1dc441f88270372)))) (q (q (q (ReplayFast.packedGroup 6 0xda21cdc1a106e90b9e173847c826b133c09a41c7884e071c27a42eb89c20b042908245154e13cc0c682ea825304a42f9862f0ff90e6637787f3069e260209ac4d5084e04d4123438f816a0a32195c32b14ae13c2139c27303520b821c1c44b15ea0bbc5384379861a0fe400c837907060f6a1c3c3f915760de41c1c3cb079a077c0ec802c86f72a343e0845a86f3116c26a83da86eb10a42234367832e19aa1b2cac70076025c04c8369102e005c1954363808e05aa120c01f04810d7e1e484da86b711ec23c83b508a10d564bc83dc839f01340e7432f865e11ea0dbc1b708ad0a9610582a4869710c43d4818b08fd04e64de814b006a04e2152c36f02660a9420841c1884e070219dc90309e503fe07f8021005909fe56f82ca84e309c413f80c88647298c27b431d831212ea18ac2d9037d01de03b8995070e0e343c142c796460b1a188c42d097613da120c24102d10c1627a8b0b09e50be657b831c852f0ae40ce829685ef18e457942f5963a018a131c0c304c50bc606587af08310bb614282ce85d7184c0a5829113d90916213824483d3037c04b400f801e07a203dc00f00f5079e00781e6837f003c0df4175801e05d2095c00f025502be00780ae84f3003c13c400b801e002a174c00f15010b9e007834a8103003c04042e5801e0bd2002c00f00090b3e0078a3884e7003c13942c7801e239215fc00f13550af6007863e8577003c36242ab801e1772153c00f10190a8e00789c6853f003c2034281801e0c1213dc00f0c2d09d60078a7c833f003c0cf426f801e09ea064c00f019100b6007802c84db16ec2d8426b884e2b242d4841c84d3109c2a5426594da1072131c00f018a2a0212cc00f09c201f443142218442227c12c84f284af003c2708acd00fa13d41308a8084a3009c1e9424f9342266c205890c80870264563804307bd0936148810684970fec124c4270889091e21384f0848b2a9c26882c100a213dc2c284190f5e125431342438a0a1102017c00f005d09063f8816a80ef01dc3bf422f88c6215a111c4a3014908661e489bc8247048c40d88db1351048e31b8123101d084e4438a190f51055e07e839082ab13441fe8a8882a7054c0ab81551141054e000815310cd084624e850080f701ec2fd40cf927a047445e40cd819a21e406c8872819b0334067896883eb22044d1838b132507c606c80d7124507b61fc83e083d326ec1ef41e787a20f3c01641e58e821d4415c874280eb213c03a8853071a23ea0f1c0e505b20a320edc4a301d5074e1ec810883970ecc1be41c783160aa41c741c585820aba0e0c9db050501860308000837f13cc47f84f4837b134c26b8478836f006c3064189816a03140d5416f82de19c20bec089142614d20bdcb1510d2054c42f417980222c1a0bbc185007d05d60eb81db005905ce0e4829301f105be0ce868082b7228c4d288d882830e3c145814882732bec1ef40a981521d2c0cb867c826b2b5420c412b818a031c05d880d0595049658689ee82470d1c132410f804e043a07ac0c301e90486163843c82230334320410f80261c0a07ac2c30c0d03a61778140817b165c1024009882e0022025c1070212012c2f24087819a18f404340af820a040c1a540a98332067433640a5945202a407487230e021cc41df80af017a1b8c0ce84410b5e1ca42b6849b014903a624c872881ab0ae44f940d3893a007a068c1cb09a2159a065c4d909a22a9c20a89de81830a140d182e4817b27dc39940b9885e2992057c0a907e61c8a054c0a90e66216438740a989ba1cca053c2c7056502962ed869281470fec086402f83b200ba050c427134d01ce1ec807280cb01942a48848813f03940d9409d80960f644f2810a813709740f7408f86de023c245408184f60b8203fc47101460724149407d89c210ac25b84f080ef20041c487fe80eb213c47840738096204418f40658102152446e822b11c5018e17d833280bf097452f405d8166298202dcaef00b303bc0b3405381ba025a028c4e109e900fe50584f48073059c0218164806b03bc0a5403385f60cda018c19313f100be151845a80430c541ef401d88960c4200dc029002e041a006c07f00ba097c4cf400b80fe0ec454c4003800621dc436822510e100260c684c8800f0dbc1bc8ab0800b098454e40038006259c1148946800708ac1138942800305bc41080590eda177c000800501ca20b41208831048621040b7882101d2000411e882b0486210411f89bf1051000600280af0002000c04e8a90800705bc4108059013d00060b78821001220f413580090002000c4148007000a05bc41080590eda048441280e5105a20bc16b81f3104e2a4406580510536269c41f89bf098a0342004c001000620a4003800502de208402c876d02422094072882d105e02cc01c82d7059607cc4138a91024a032c028844309de06bc42084c3007e20ac153859d089e278441a400780b21db40b78821105e001405980390242209416b82cb01ca2a440ba817d104620f415484ef000e026c4204007800a2a440b7882102fa20f40ba882300b21db401a8a7701f1000e0b788210006209c0dc80090a1228340f1882f0002001406580590eda014409080a9104a16b416b80068013000c41380590eda00c40b78821000a02d40928121104a2a44053805b0a9a20ca001c16f1042) (ReplayFast.packedGroup 6 0xa6c12384d108322b4c1e540c7884e091c2688ac901362ad406380c88343026c55a80e503422a540c2827b03ca091c27681aa83cb061404d84270766072e2fb81aa8343039421384f509ee134412a8419076601ea0a4c4930136109c0a4841d08320604268803f082a091c0a1831c80bb057c02e4149884e052404d824709a22b2406381a11542166a063c0c70312050c19141a1884e05244d387128293124c1d981490975058604d80bc80f72ad4213807b000a26c4564414989360ecc059841509a22b2421389eb01362b4c12f8261018612841b684990c1a05240a181aa8293026c3978493032a0a6c052840d091607942e0856d0dce176c355409b956a109c1228149013623840d381a1057e09943d484f509a22b24537837300520df422281cb02c21c4a0e5c40307260f7a04dc8e104c6031405a80c7084e09140d3826507660ebc574800b088a13dc268809b094d05262138245039609a416284190736031413183b3075e2ba40a488e109ee026e01382d701360f2e1e5872e873709a424e8427048a072c162841906fa00a41cd8148858b13441e882c509e9072e2138ac9083a12141e7849d0395088e111873485c70b8c19244bf87fe0432255c7c508cf04743d3426d84da119a230c4430361113e0d481a108d601f40644273885a09ca07bc0ed0b7e03da220cae51382058a02dc03b00b50d36572805a83c300ac00b81e081ab0354555834c884b067c20ac427048e098427a43cb8ec6173c1e5440d92aa25f21dcc03d020d0e5e1dc80c8842308441cb40db81b6059a203c4dd134e297c279428d851a113a0d9c4a90365027e0c3809e87cb26241f288ec87e30f643e04327847e08ac0388057073a27ec1de8326866f0cdc1f8842511f90fc61a0834711e50cde47c88f706a223ba08cc33d080e05b42b08337005204641f8440791f2046c0768ad7127222e4093880e87cf12a40d7801f05950f8e36f872504ce1a3a18fc3d5063d0f36089875880c3101c030840c8637005458842cd859a0c6c1a783470f8d0c6e49a835d0f89068e00880250635020604081a30191090622584df07c505a626884e504820f541fe84d110b22b8426c8063035e05a40c08aeb07cd09061e683c909a221640d7849b04810ea60088460859b10543e5405b80b605aa0ccc66b059a06643a443a5874a06641d4874c85eb0a5c34f418f89ba221c0c787a8815f02bc1ef40538ebe014c3aa425185ea0cca0c7c18f0881070e12881c2895306140c387a885f70bec19544a788860dcc20d445f88be018a02fc59900be269a244c0b301620b2c08a425384a6166221cc4dd091210e2252c8a10f8e047c4694489818a10b4229416d86720cdc05a816c890f1a8c0ce86ac88cb009c00981e088bf0ed4223445388ca269a0a9c153120e054c42e889688a319cc228867e819f033c47e417582ea08e2136c26d09190f0e114896480c30004030822b11510ec600d80e885ef282417b430780360c1a185c4950632048a155c42b0555002e005845e85fb0ed41db84f684c710bc25b8acc83db06341314161861615fc1fc8abb03da112417e8161072d0d9e1e48135078509ce1428277158a03220e8c45303a100be00a802e82ab05542b340ff860e03fa0dbc3b1036d02b6056827283a30a3c0e842cd859a0d9a017c023005d12164b584f085ff2c7417f41dd834e077223fc1a7159511de21680c888d311a4239c12306d21bc2238c2510391002600487ae88db039c15e432f896e0cba235c2c313690b1616281488623030c06282c5062111964f584ba88c302b4036439987321bc222fc3b309e111461e083bd0ce9113e53485988883221c01f415982b2224c000443d911a2bfa1e2c1ef01360f1221dc595140213ca21cc2cb067510ce0c284f4882304743d2440d80c222920cbc19d032e19620b7c43302dd095e061821b0819090e0ce824280ef1f4412b4075882201dc08f807484e309c4101443783d6080a203c065023e020a0adc15b080e1e5a146c255051910ce0cc81970e9d0e3e063838e8853030c058828c884b23d419f88f8882f102c40a4415927a0d2449c415b82b6049c44743f187e21eb2208c4fb0a5622ca203c9a50f590fc647e835311e90f9e09186f0852b25ec475829512b104a605980c30359048e094812287c707cc538439987320f8a1f2c3e913090f8e3fa89870692260a1f0ca55152e269a1e9ca19110e13d21e5c98512b6118c4c542dd87320b721c3c30d070d0f1e48b891b07d223121adcacf095a0d6a1e2c25f09e50f0e0e384da875b109c56643ab83321a821d4c19707490e9e08c878e80bb017413a4303811a03220c1c901142e03b456b8183117e2074093893e8277065c18140f78232285c07b813a874b19bc0ce867e86cb0d940cb885b0e8d077e55a81de858f0b0416341c789a6071a0f1c25303c5043e014810e860f0f2c183412181860482193c037064d0e8e0dc8a428643005419043658cd2067433c4303833a199216ec97f13060cfc4c341c789b2071c5644257913e11ea10bc2c90f5601420bbc17709e901660d380591015055e26d80f102ad07460f581d083bf109c12b41d1842e074200ec1df0039081e1608050801f041c0168303001d06460c8818f09e90816035836501cd02f614d80bc817f0a1c1038205017e097416e43a1865a)) (q (ReplayFast.packedGroup 6 0x84c4f589a707fe03ac1fd81bb032e00bc0918a6b076e009400b881105d2026403a86f8805f06ec0f28071005e27ac10d8ac309ba27d42498ad10426269c25083ff01d60fec002813915ca08040ff8a3708b60f8421c84d509ae0cdc10f8131023e067c089869a833f067c35383bd011e26a419486b2833f1a2c240808f0d65047e001811f0902067c089808f0e75047e08986c680e307945618ad109ba124c10984f513d60ffc1fd81bb000a111c08f81e3036a126404e823503e600d403e830104ea01c211ac459040502860e782030142288a0f2c1e515a108ce1db8250845b2524115887a841700140c5816b0295076e32e86570cbe076c32d42078f72102c3ff41e587f61c2a005c00b01d5077e4b8834712d9071609180ea83772b441fd849b0e1506de26e82508363294409141ad800a04e2068c0d103531264396419f82261cda024c049144505860d3819e82731c1c38e871709261c6c0d4800d027203ac35e83fb02c106a635e8113027203ac38e871709261c6c1e084dd07a61d720d2c48101d5060e1fb80ea82e70ef4075416182260fd419e84e50306137c240871882730cf40d2413788c61cba096c0e5036103ae075812d0de903ae05286f70de2126c24c80eb0942128c24786f281d704e436b868904ce1ba425e81610dee05cc15b87a9084203ac00f8137001a1984263819b05a503ae00280eb034905ce09c86d7097a1bdc16885690a062b4426386eb07f604da0b0c16109361bc20b0c6f109261bd409c86d70d961a24052820b04ce141c35b413993ee1bda09bc1bb001904b624986f0825313743894121801e18ea07ac00f160500d623883c4801f0b04586800f000a069c0d48035154e13cc0908172806b003c0d389f7058206a420984d109a607144ef8713000a052c013803507ba04dc520813909ee126c096400f93ee003c065c01f0137126c396400f93ee278c20981ad01ba0b040948aa513aa28cc0f289f7161a03d406582f1036e107c0b08147080a003c26984cf09c207144db809b046609c204dc49f0c8e0c3422d400f89e60cec0ef849b0136003c00b830f02ea0ab423440f5858203d418241e593ee1c4a0efc735001a1c1404283bf0ead075e57384f483a3069c2a981d080ab01f423582c1040e2c3402a847683a30b8416f8abd05d9072e1f883a6818f108c06341c7841e16ac2ed41c1830a056c166835d068e119c3c941bf845a145a0ddc3430ba506ae56081f7035500c60188ace8317062c0c687a8835713741ad40f589a6071407a84e1058212ec27b87ab157d069638e870705aa1bb20d0c22704562502042c7050cce021434a419f872a059c0b580ef07e1065e0028afc831308d415940db941e036c0364185887a12920bfc29b035e05bc4954177805a2c240834173830e0e5a0b0c61306aa157c1ee415f87620cca0a4ca0f01c20084036413b84f606fa09ac06d00820f7a08fc42d086626b208cc25504a503ce2548aea81bf065c1d5865481ab10f41ae835108221e42066c8cd0f86047c44e404d809a288a063c3f30b1902f611e81bb151d017602e815f031102b6574837c8097112c025405d83020172055c18708c10286179831e8137075c0e8402f804e00ba03dc47502e5015605880ac801b003424d871e8097137c1c1845a801b1c7c0258727001a1e341f186df09be029434783d30d7e044c06a84990d9e1bec00f8665035e04ec04288c71086037c146400d8e421c9c02587250d7e044c568800d06ee1c22025c4930e3d011602281e9040500362408329023100162138055000a003414183930b350016002804b09c20d9c006c00d0e25015600281df000a015422584e1038e0d7c0844055884e03cc0028249075a0fc402581c7020e042401e83c908d1012e0ef8004801b001403e8ab509c209241ff88e1084a071c03183ad0972012c06480e104ea109c02880550496026c0068213158601ec09a826b08fa17ac0f9823900e101ee0028249075a092c1ff8ab500fa12e402580c900aa2384270842504ea03840e38063001a084c207849d0932086c378812314b201c6030868c80ab0394470404b89520dd2002c00511c1002e34184810d09001655a8427000a012c0d2815d15921074268841500161092025c427000a03cc04d804b02ee092426884a68097001421380f30096109c02a84d108322b4c002800d01e60ee404d829b02120fc41fc82dd0ded0156002809b082a091c0c48109038212ea006c24b0211001655a84270292003402a844504961fbc1ff80a10f520f8400286f101c20c2a02ac09b001a109c3978055030a01ec123807109a210644ed8ad30596097414d85cf0ec501ee02a81850136003455a84b304c20af413d80e1017901c604d8427048e134420c8ac915a618e414d83e480ab003455a842709ea13dc26884b3096a1064564819f13b60dcc014861c801b05240638161084e13d4268841915a6068421384f709ea134420c83b300f608ec04d8ac90302003431c87a90812017414d8055052a1cf202ac76300aa033421a81ab11d22134473839f00e205fc05541ab87d2255c39e4161818e109c27a84d108322b4c3d481490136038414d83990afe1c4a063c1a1084e031c05980b501c2114c0b040c7830a026c55a8427018e001413083b303960b2a063c185018e097421389a70136) (ReplayFast.packedGroup 6 0x1ce0a1813880df03440a4406d800e03ca035c007036501a6007845280cf001423f4065801e0c4202ac05505d5017e3ed83e6808b02dc0f6403b8026055a004c00f001100c61f7844c805f0efc382402b81ee1b2414d81130eb5008e00784290cce0214373819b03d204b44334017810a1d5a00ac06f002a21bc1128874802b06841e1401193820f7a007c017092e003c26e89e2801f00541478611006213640b0829101ae007c2498495001e017c4f184e5035e045c01180450022132c278802b11aa09e2015c1af076a11cc0e983eb00e90046008846d0999008e06b89e309ce007c2728015051e1844280820103fe008c00c83a900060ff4346402393c6139c30484b303fe080406b801f0a020054147861100be0a4400781af092a124c15e806700d600b412680eb06ca008c04e8a9f005600bc4328867068e21a2017c68b02a624d41c489328057000c01583471226219c1148920805721940d08922804703a4385400f892a003c2a34015802a184401883c5087e035c00f84930f92284412b82af007602e413c80c9099a13bc4ed841903ce0bec03381cf08e50056249802b0046005406b801f006201a4266849509660264032806d00d603840758a4b066a18ec39684e703fe00ba036c0e7001e06ba032c0650f560af2034c02301ae007c0188289050e019417d849500d207e410084e702de05fc0d78763026e24a2034c02708e6292c034836b01560a6c0e54069805600543f68a4a80cb13c427a82c90579017e16480c3024a06342c2405b95f60b9201dc14b137a03ec14540118022008c5228202806b27041ef8400802f125c02f89e309ba00c4249803b002e019401a805b04060464265840680cb070c0f084650526115430d405f93c61374273805b01ae00ec24484e5031e005c200843b040201a40ff8495012a1a3403281130d75005e02d803b13c6137406b8017060a12a413f803e802f278c26e84e70062278c26e856707c203ac01d849301ae005c3d4811513ae064402f806d00e60dc40e0406d80b6278c01884dd0ace00ec06b8017022a062c3d489d707c203ac24b8123013a08040ff8ae50882020202fcad113c5005e4f184dd09ca278c02d818f006213742b383e1149e005c1b8849300e601d200bc9e300b6293c01884dd0ace0f84075803b01ae017c10083a903fe2b9403680150026005c11081750f1211040174081823e037a02fc9e3006213742b383e1092611ca02dc9f713c500ee4f184dd13ea035c24b89e309ba00ec2b38081092a038c02f8aeb00b5017e01889e30926137424b849500762b0c2b3808101c6043c06b810b017209e4086820300be0f14190854506d104360f081ff09060cac1b4410b80222b14085860a8103278c01d84dd0ace180c07189e30076125424b8081099a0af44fb803101ae06bc102408181c6278c26e80b9099602042cc40e393c61254056818b0862107201dc9e309ba13944f184dd0172038c01d859916461334040c26f151500ee01889e309ba04341e48161092a02b414184ef01c612d405c8aad0926107c0a080810192125c02483e101ae09e401d416183920f1201dc0eb040600ec575806705f2047c243809c821b035c20040e393c6035c07140ad89ba0bfc05640e386961002018c03110a901be4a0886b044e2512018c06f13c62b04071803104f207dc197406f81c601bc4f140e3892606ac39640d7800e278a06ac3bb01d502be1e4813880e302bc26d404f883204e2012c10d01d6028c0d38161069a0092017c11f01be0272002c27d14362acc0d3854b0326001431d82c3055500a657c8138804b111c1fd833d004a048c0278a50804b0cf451080290361001e56883ff01d600bc0038123000e00bc5688025088610ac21683ff01d60fec5288a5b009f20440ad818501aa0d741a887c2800f0094215842d15a20ffc1d480070232038a003c00715a20ffc56181ff005e00941fd8a55146e1c2a003cad107fe2b0c0ff8ae5005e03ac08f80d7000e058c4bb8953110a01c402781fb03722582038c0710716065c4d7416380e22b440dd83ff01d600bc3458341032e07d2003c0d715a20ffc075802f15ca2b0c0ff811f00e2009421081bb000a04e44c9868b0652001c3598a370d61054e24984cd095a0ca435740d795a206ec1ff80eb005e2b9456181ff023e0094221809d00e2054c0ef80d70d160d1c43d8389032e264206bcac303fe2b94075887f129a265c06b8ac303f6084c4ae833702e20c9a0a9c351067e220c4a88975071a013c0dc81fb12bd047e08f815306a20cfc4418951045625d20a9c1df045a0d1c43f822b1299047e08f8153068225bc4a5822b10f9054e4bb89530456221208fc88112e608ac4a7409d813a24d449e8341125d027604e8931068e24b204ec351067e24e2017cad107fe00bc5728ad107fe01c41fd802513ca288404e85b9088601d60e080ea805f00bc0388ad107fe02741fd89e5004a110c1058162805f2b4401283ff07f601c44f28a210b72110c215842d084206ec0028075016627940a58ac703460c64249809d070203ac09c84dd005e038c56181ff03f60e0c10d811f03b61a2c35483bd02a5047e001870d09021c4203acad1004a110c03883ff07f627942dc867b144200be01780ea80e32b441fd84990e1500be08481c0804b079424c807115a2))) (q (q (ReplayFast.packedGroup 6 0x4ae028869082531244000412795d20002092c051162504860288b08823f2a14000410f80a22c02086c9a7000104263d4800081ef2b4400040f580a217aa077ca49000103b6272800081d3138c00040e389be000206bc3fd0001034602886da819b014436c40cb80a206ba060c0510dc902fe02886e08173014435a40a780a21a8a052c0510d49028e1fd8000813f014404f409d948e000204dc037045614dc27e81d4812f000426f81f703fa126c57a8a37011e0d8419689cc811f01441c7402f80a200ba042c98f021e047c4c681b50ff501f603e866280db0004028806c8013294c004408385aa000203ec6bb00a2000400384dd0db61c240cd81af07a60f32003c0070001008e02886db0e12008c361407b82b2022c087805982f6226200cc019000101464fb8000808b014402c807b00fa043402287bc80fb2664205890a80f7048c08a820680b3016409181151005016640c810d13390146093824f024a0142029cac3000100c603980aa805f05740d7402b80b22842011c3f30e11005e01f807913a611ba004c9cf028100060d48705001217342aa801700020fcc0118435001e1cd4017820f0b6e065421086c913e60adc2c140178b4a002600780090e6a16ec2ad829d0e5a126c34a80a50dfa0a8400b848c80470004011802b006216942ac842315620292018c02b0002050c011842307e616da015c713005600040118143006216bc2b6872d0dce06742ed849b0d2900c61df80af0e5a1b9c186803107b500ae00084350286008c0c183bf080a1daa011c00900021d1414b87388003003c39a809b00021b9c004829d0dfa1a5410686c8802f0adc00b40018002003200bc4a1094601ea004c017035a003436a800901ea1b5400b81ad0196026c01186668013026c36a80170e2602bc0d6829b02422af42908285013a00241678095009d005e00b86d50e0a199c06580a506de00ac397807d01d2000414d876680571c1436a80170cce029404d800f0446023c09885210055005e04b809b002e008e21a8151001e1a5439a86e7010a00bc133819b0046014a00bc0970136054400786950e6a1b9c30c800d04ce1cb438983870106005c0f48764812f00040068001001e00bc06386c880f716f4397407983ae11ba037c4d709a611e41db878680cf02ac22b80b880cb01cc05c405984ae2c1202ac1830485014648789b3081626ba022c81308162062017c00d005e1cd2012c215014d004e03c8302800b03bc5824001800a00040098045004a2b640d6800f014a186434a873504b21cbc03284a30aba1b5416088cb0b0a13dc582825b0bfd0116000854a804b00143334013800a004a000c0050002004e03d87128003004c2108001000a1c1434a86c9035a048436a80250cce0a9405240258226286c15b871303ba27cc07b812b0aad004e00281a880030004142807d058e09cc0284001958a000424c806505da10ac22382d9062a0b6c17e84d1025201bc068839880030a1413e8001012e08dc03380130049000600282850002199c0338059004b01140d681d10582035a000c151000a09f41438055004a04a43978735010a1b24000811301da215c3968379034900960a880050e5e09dc13e8055010a1b24000831b003607bc19583d3022621441178846800b12fc051878d0532015400289f5099e0334084837b018212640778066800b02fc25f80e3000a009424f40e3897e028c3c6829900aa0424066c8b1019a22ac2b088ad027222ba066c115115d02fe25f80a30f1a0a6402a84930a5e042424a80bf11620c640b688ab021e22b202ac055000e1c4a041c73502e61c1202ac10101c6020c0668054825716441f640cd9016069c572889b02c9020e04180cd088d049e40f84170f7d033644380cc823b047449a893d023e1f1a08ec11d025a04e43e5411d8f8a048c49c40cd8202038c09583df09a2136422f8133030a0474066812501d61f1208ec127023a1e9407587a68267040409583df09aa028c0ff845b0e5904ae08080e302562b944058054825704040718a53030a056c09181390955038e1fc89f100a9020e0d380558146040400781ad0e6a199c052807b0d2a015439780650946020c2ae86d48107028c05284a300f606b429081310432023c1ef870506261cb202ac0a300f61b2408984e107a6015203dc0a3013501560d680a30cce015436a81330c32113c235821d0dfa230c4d680e2807722dc2a78808803300ec542844b09be0c4c1848317061a126c56384db0936137c1c18019054e18140f5802d01f6112c078878d158209040fd81f700f60ccc09582fc80f706bc0a480150cb2194c32882970ca900ee24d8a850896137c26d803b06120c5c00c82a70f1a137c184830d06660e0c5708aed00f500ee26f831306120c5c00c840f057600b41ec803b01f6164a01dc44b09be00ea00ac083023e0052040c0810545052630f811f0115051e0ec8436828b061c2374143801e1cd20a0c0af009d03ae19f80ea82730d1c0754137868a03aa096c34901d504961a980ea82470d74075411f869e03aa08cc35901d504561a880ea821f0d04075410d86ae03aa085c3c101d503de1fa80ea81e70ca407540e988120dfa071c4090299035e204814e8173106c09c40b7883a04e2055c41f027102760a28138813310c409c4095885e04e2040c1470271) (ReplayFast.packedGroup 6 0x293405a83710026024c004801b00022bec08b8b05030a0014009801101c6050c077800101aa056c091861e8007002c009801101c603bc0a1800100062b94021849b003b053c08e4003801600141ef801101de0004001849b0039000e00c8003003e0044077830100950066005800507be004407184590091000e005800507be007c009801101c603bc0a180010096006401680030076037c08e401f801600141ef801101de000400ecafb02f2045c03a801101c6002c020829f002200ec3c3401b8036125424980050026004407180ef0002002c1ef849715f6292c0bc801d099a12bc258815f0192039c020803b05cd007600880ef00260144265802d08f606f4015800880371254009801b092e2b1a00dc00500160f7a002c0130022038c076801d0abe00f41ec8017003a004407780130036273c1998a5102820314002401d802203bc00f80b51382007200fc05100160044071801f052203c410f849d01de004c076801b00ce050c15a823108960f640af80170076009401a8032804b004c00880e30286053a00fc01101c603b4077801307b2041c01e801f02be005a00fc013020e00f400ec01101c603b41ec80fd002d004e000801302ca040c00f40138022038c076814300a2004c062815301de0484000800b027e0074037803b003e0f7c0b5804705460cc4027401f8022038c0768051003a004c037803b051e050c08283d902c20cc400b40138022038c0a1801300a2007c09f813d003a0aa403c401f802203bc02880e30286004c06980ed0002059401c816701b60f6400b804508de02c416481891595007600880e301da050c0908001001601c41ec8363053d0046000803f003e00bc00f8083003a2b940088339004a00dc0ac803101e6254444189750456037c11c8497015208240a484a304d900de00f8083003a2b9400883390002015401b8913124a24d4433803b00a500de00f8083003a2b9400883390002014414e813910ca244449181f1006e08ac262803b122e0e8c11f81b9017a05f408889d9123e0e144998627127501560008760806b00745728001006a244c492893510ce014e48c823f0372026c3194035803a2b940008119022a04e4432892d126e2444491803704560f64262803b0116021c11f8916806700745728001127a24e4493891510d2242402b813701d60e7406c893f12620f641b8803b00b202c456b891d147a11bc11f851111ae06fa018c1a50292124c0a740118106007c00580b506e20042012c083003e00940008ae502d60f6407b40258026002c00f83db01ae00d405880b500b5007e0418151010603dc00b83d9000200c41e9807480270004005805100ca007c0398167004a026404a80128003002c02880010066014c07b80a301ae04b419c81c507b2015403280730255015607b80a3025a00040a2806880a703dc05180ca8067020c070800b141e04d2005c05109a2136408f814301da035c1eb800b0002032c0198125027a04c400b400b89a203b41eb80d70286047c26a800f07a601540298ae5003a00ec22d847d00be05ac02e8219024e01ec005821101aa033a02fc4d900a205a416482b080bb13542688055007611f40a180af00b711bc034405589a203b406b84d902a203f4031405389a203b406b811f03890146029814b001e001c0a680510936126402a87150171015600780f707de001c006819d0e2a1b1c35c81c70d0d014e04186d1017e1b04003800f00a2003415c805480a3003408586c701820a5c369404f87b201d201fc0a3089100ee0fd8052806303a4029402f8402014a016c1f700a500760ff8052802f0da40e240018002001c0654001800e005c04e812d0002038c200801d0062017401d802f141e00b201dc15d07bd00c6096818700da11cc237816d139e0144018401d801e027400b803b080204b40b1800101c6292c0bc8a9f15f629ec1ea801d030e027c13a846f015601cc57b807702ea127a00ec09d025a005c01d840107aa2a7c000817914960f64071804f00d6055401f813b02120074046810f055203d402d82388077003c04e80d30236005c200812d0002038c036806b093a10ec0b680dd01ca055c056847315720f6401d805e802b0054001403b88020f6408d806100761a6c17a80a4807710041ec811b021600ec04280a70d3a0ae434c405f80c21ab202ec05d15ca00b602281c4803b055402f8078802f000404e80d70e15000604e80e30896126c000812901ae126400e80cb0242005c1bd8391005a0604098402d80a600742498097028e0a041d0802c802f03c407d83908003126c04e800702aa032c00f8499000204cc003844b01c6100400b8233015e02ac59280fb00fd02de05b80cc81fb12dc1da810c80f3001c03c40b7877e030203cc079021101164e78a7b008a02da07dc0fd01f6136a06ac45101aa042c33b40ad81c6103a028c3b509b2018a00bc051002d0006056800082db06dc0004169831600020b1c0510fb5058602881768097012c000405d80a2017206fc05101bd0576000805102d101ae000805100d50566028819880bf014402f800082af0144527406980d200020aac4a90001054e02882f682a30f8400040a980a202a20a7c05106c90536109800082970554000414980a20e9201fc051007d050e42c80008267123c000413180a22baa096c05115c1)) (q (ReplayFast.packedGroup 4 0x1c240ce82e30d8d000e002800700060032002c007001a03dc1f78001033a0c942d3858f0b021aea001c0b9016e031a000c01101de004c00180c502be000c0088051000200b43c3821680030014009801101c6050c0778001023a002424d814e80130014000801101de038c0a18003023a005c05880c30026002c048801901be00540e6821a800b000c0588005002203bc005813480070044077801d0752004407180ef0016001400183df0012126424e804d0002009400f80210036244409c89128043007c0088003093203bc00e802f004a002400089250272248a00dc01100061264005800507be038c028849d01de00745728013060e0084151802706e202cc10d8025070a000414e801b0a26150c04480bd10c1006e004801100061264005800507be038c028801d00260c1c01082a3004e0a9c01280010036285c07f8081028611bc01d845d0a722c641e3401f800612640128054803b0024001801101c61264009814301de000400e401b8012002c002800307be004424c80ef000202d41b8802502390026005800500060f7c00880e30932014424e802101da03bc00983070036293405d80b5011e0a9c1b880f90141000e002801101de038c005805107be000c52682ef017600241c18317054e03e2004c01101de002c00283df0006) (q (ReplayFast.packedGroup 2 0x674089812f0a4a148c2d7856b0046176c346849d0df100160008710800700040048007001a0404001807d000200140688001052e1b32004c0010d750016003802900e605540874003800603dc1f78007000a0024006819d05c600040ce83250b5e15b42ed849d0d2d002600080d0800b00040688001000e) (ReplayFast.packedGroup 0 0x3c00086bb0002000c00280d1000e03dc1f78001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17788 : (runProg 6 (evenMask 217) (s17788,get4 s17788 0) p17788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h90 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s17788 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6858 u104 104),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u84 Z1013 84),(R (R Z2290 u76 76) u107 107),(R (R (R Z4274 u26 26) u42 42) u90 90)⟩,⟨⟨Z247,(R Z7017 u104 104),Z247,Z247⟩,Z1222,Z2672,(R Z5040 u60 60)⟩,⟨⟨Z440,(R Z7288 u116 116),Z440,Z440⟩,(R Z1735 u50 50),Z3326,(R (R (R Z5369 u26 26) u90 90) u117 117)⟩,⟨⟨(R u71 Z733 71),(R (R Z7749 u28 28) u104 104),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1922 u117 117),Z3672,Z6724⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6884,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1075 u117 117),Z2401,(R Z4342 u91 91)⟩,⟨⟨(R u7 Z310 7),(R Z7077 u104 104),(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2825,Z5240⟩,⟨⟨(R u12 Z551 12),(R Z7429 u104 104),(R u12 Z551 12),(R u12 Z551 12)⟩,Z1763,Z3434,(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z794,(R Z7815 u116 116),Z794,Z794⟩,(R u7 Z1987 7),Z3757,(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6900,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1137 7),(R (R Z2480 u46 46) u64 64),Z4655⟩,⟨⟨(R u71 Z329 71),Z7173,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u127 Z1583 127),Z2885,(R (R (R (R Z5321 u26 26) u50 50) u90 90) u91 91)⟩,⟨⟨Z632,Z7505,Z632,Z632⟩,Z1821,Z3519,(R (R Z5506 u60 60) u91 91)⟩,⟨(R u65 Z843 65),Z2047,Z3809,(R Z6783 u28 28)⟩⟩,⟨⟨⟨Z141,Z6934,Z141,Z141⟩,(R u71 Z1175 71),Z2620,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R u71 Z365 71),(R Z7222 u104 104),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1656 u94 94) u128 128),(R u127 (R u121 Z3055 121) 127),(R (R (R Z5346 u26 26) u50 50) u90 90)⟩,⟨⟨Z689,(R (R Z7625 u104 104) u116 116),Z689,Z689⟩,Z1846,Z3596,(R (R u58 Z6341 58) u116 116)⟩,⟨(R Z915 u90 90),(R (R Z2188 u110 110) u122 122),(R Z3966 u60 60),Z6820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6864 u104 104),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1023,Z2295,(R (R Z4287 u26 26) u90 90)⟩,⟨⟨Z270,Z7038,Z270,Z270⟩,(R u84 Z1227 84),Z2735,(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7305 u116 116),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1746,Z3351,(R (R (R Z5375 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z7767 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1928,Z3691,Z6731⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6888,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1082,Z2431,Z4403⟩,⟨⟨(R u7 Z316 7),Z7107,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1485,(R Z2849 u63 63),(R Z5274 u42 42)⟩,⟨⟨(R u12 Z561 12),(R Z7446 u28 28),(R u12 Z561 12),(R u12 Z561 12)⟩,(R u43 Z1773 43),Z3445,(R (R (R (R Z5404 u26 26) u50 50) u90 90) u117 117)⟩,⟨⟨Z804,(R (R Z7825 u104 104) u116 116),Z804,Z804⟩,(R u7 Z1995 7),Z3761,(R Z6759 u104 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6905,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1145 7),(R (R (R Z2506 u104 104) u110 110) u128 128),Z4699⟩,⟨⟨(R u71 Z333 71),(R Z7192 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u127 Z1595 127),(R (R Z2904 u54 54) u64 64),(R (R (R (R Z5325 u26 26) u60 60) u90 90) u91 91)⟩,⟨⟨Z646,Z7539,Z646,Z646⟩,Z1825,Z3531,Z5633⟩,⟨(R u65 Z851 65),(R u121 Z2115 121),Z3824,Z6789⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z6944 u116 116),(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1203 u20 20),Z2651,(R Z4985 u50 50)⟩,⟨⟨Z387,(R (R Z7252 u28 28) u104 104),Z387,Z387⟩,(R u1 Z1663 1),(R (R Z3120 u122 122) u128 128),(R (R Z5352 u26 26) u90 90)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z7692 u28 28) u104 104),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R Z1867 u104 104) u116 116),Z3617,(R (R u58 Z6653 58) u104 104)⟩,⟨Z943,(R u43 Z2207 43),(R (R Z4192 u26 26) u90 90),Z6832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6868,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1044,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z294,Z7053,Z294,Z294⟩,(R u121 Z1280 121),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z5202 u26 26) u50 50) u90 90)⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z7404,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,Z1754,Z3373,(R (R (R Z5379 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z749 71),Z7797,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1948 u46 46) u54 54),Z3722,Z6740⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6892,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u118 Z1106 118),(R u127 Z2443 127),Z4451⟩,⟨⟨(R u71 Z320 71),(R (R Z7135 u28 28) u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1496 u94 94) u125 125),Z2858,(R (R Z5299 u50 50) u117 117)⟩,⟨⟨Z599,(R Z7466 u116 116),Z599,Z599⟩,Z1803,Z3489,(R (R (R Z5412 u26 26) u90 90) u117 117)⟩,⟨⟨Z808,(R (R Z7844 u104 104) u116 116),Z808,Z808⟩,(R u71 Z2018 71),Z3786,Z6766⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1161 71),(R u121 Z2547 121),(R Z4922 u91 91)⟩,⟨⟨(R u7 Z340 7),Z7196,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2956 121),(R (R (R Z5334 u26 26) u50 50) u90 90)⟩,⟨⟨Z652,(R Z7550 u116 116),Z652,Z652⟩,Z1830,Z3550,(R Z5650 u60 60)⟩,⟨Z859,(R u121 Z2128 121),Z3830,(R Z6804 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6980 u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1209 84),Z2657,(R Z4989 u60 60)⟩,⟨⟨(R u65 Z421 65),Z7266,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1692 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R (R Z5357 u26 26) u50 50) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z7710 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1885,Z3632,Z6715⟩,⟨(R u84 Z997 84),(R u43 Z2247 43),(R Z4248 u60 60),(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6875 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,(R (R Z2342 u110 110) u125 125),(R (R (R Z4308 u26 26) u60 60) u90 90)⟩,⟨⟨Z298,(R Z7066 u116 116),Z298,Z298⟩,(R u84 Z1438 84),(R u126 (R u118 Z2815 118) 126),(R (R Z5216 u50 50) u91 91)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z7418 u104 104),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1759,Z3385,(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R u12 Z771 12),(R Z7803 u104 104),(R u12 Z771 12),(R u12 Z771 12)⟩,Z1977,Z3739,Z6749⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6896 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1123 u94 94),Z2463,Z4535⟩,⟨⟨(R u71 Z325 71),(R Z7156 u116 116),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1554,(R u127 Z2869 127),(R (R (R Z5316 u26 26) u90 90) u91 91)⟩,⟨⟨Z625,(R Z7472 u116 116),Z625,Z625⟩,(R Z1816 u107 107),Z3501,(R (R Z5462 u60 60) u91 91)⟩,⟨(R u1 Z814 1),(R u71 Z2023 71),Z3801,Z6771⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6924,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1169 71),(R u118 Z2605 118),Z4930⟩,⟨⟨(R u7 Z344 7),(R Z7200 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1640,(R u121 Z2963 121),(R (R Z5341 u26 26) u90 90)⟩,⟨⟨Z663,(R Z7594 u28 28),Z663,Z663⟩,Z1835,Z3589,(R u58 Z6173 58)⟩,⟨(R u84 Z894 84),Z2177,Z3866,Z6812⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6996 u28 28) u104 104),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u84 Z1215 84),(R Z2661 u116 116),(R Z5036 u50 50)⟩,⟨⟨(R u65 Z428 65),(R Z7276 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1700 65),Z3318,(R (R (R Z5363 u26 26) u42 42) u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z7734 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1902,Z3645,Z6719⟩,⟨(R u84 Z1002 84),Z2279,(R (R Z4264 u26 26) u90 90),Z6850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6860,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u84 Z1019 84) u116 116),(R (R Z2292 u76 76) u107 107),(R (R (R Z4276 u26 26) u42 42) u90 90)⟩,⟨⟨Z265,(R Z7020 u116 116),Z265,Z265⟩,Z1224,(R (R (R Z2688 u20 20) u50 50) u60 60),(R Z5042 u50 50)⟩,⟨⟨Z473,Z7299,Z473,Z473⟩,Z1740,Z3335,(R (R Z5370 u26 26) u90 90)⟩,⟨⟨(R u71 Z736 71),(R (R Z7752 u28 28) u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1923 u117 117),Z3675,Z6725⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6885,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,(R u43 Z2402 43),(R Z4350 u91 91)⟩,⟨⟨(R u7 Z312 7),(R Z7080 u116 116),(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R Z1471 u30 30) u61 61),Z2826,(R Z5241 u50 50)⟩,⟨⟨(R u12 Z553 12),Z7437,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1764,Z3437,(R (R (R Z5399 u26 26) u90 90) u117 117)⟩,⟨⟨Z798,(R Z7818 u104 104),Z798,Z798⟩,(R u7 Z1990 7),Z3758,Z6755⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6902,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1139 7),Z2487,(R Z4666 u60 60)⟩,⟨⟨(R u71 Z330 71),Z7176,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u127 Z1588 127),Z2888,(R (R (R Z5322 u26 26) u90 90) u91 91)⟩,⟨⟨Z635,(R Z7510 u116 116),Z635,Z635⟩,Z1822,Z3521,(R Z5584 u60 60)⟩,⟨(R u65 Z845 65),Z2052,Z3818,Z6785⟩⟩,⟨⟨⟨(R u12 Z156 12),Z6938,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1182,Z2623,(R (R (R Z4942 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z366 71),Z7227,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1657 u128 128),Z3107,(R (R (R Z5348 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z700 u110 110),Z7634,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1848,Z3611,(R u58 (R Z6409 u28 28) 58)⟩,⟨(R Z938 u20 20),(R u43 Z2194 43),(R (R Z4060 u26 26) u90 90),Z6822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6865,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,Z2310,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨Z271,(R Z7043 u28 28),Z271,Z271⟩,Z1228,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R Z5197 u26 26) u90 90)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7372 u104 104),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1749,Z3353,(R (R (R (R Z5376 u26 26) u42 42) u50 50) u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z7768 u28 28) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1931,Z3696,Z6732⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6889,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1088,(R u127 Z2435 127),(R Z4416 u60 60)⟩,⟨⟨(R u7 Z317 7),(R Z7129 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1487,(R Z2850 u63 63),(R (R Z5275 u42 42) u60 60)⟩,⟨⟨(R u12 Z564 12),(R (R Z7451 u28 28) u116 116),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1788,Z3446,(R (R (R Z5405 u26 26) u50 50) u90 90)⟩,⟨⟨(R Z805 u76 76),(R Z7828 u116 116),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u7 Z1996 7),Z3762,Z6760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6906,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1146 7),(R u121 Z2535 121),(R Z4703 u60 60)⟩,⟨⟨Z334,Z7193,Z334,Z334⟩,(R Z1600 u91 91),(R u118 Z2908 118),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨Z647,(R Z7541 u104 104),Z647,Z647⟩,Z1826,Z3534,(R Z5634 u117 117)⟩,⟨(R u65 Z853 65),(R u121 Z2117 121),Z3825,(R Z6791 u116 116)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6952,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1205 u20 20),Z2652,Z4986⟩,⟨⟨(R u1 Z398 1),(R Z7254 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u1 Z1666 1),(R u127 Z3255 127),(R (R (R Z5353 u26 26) u42 42) u90 90)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7698,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R Z1869 u104 104) u116 116),Z3618,(R (R u58 Z6673 58) u104 104)⟩,⟨(R u84 Z947 84),(R (R u43 (R Z2210 u41 41) 43) u59 59),Z4235,Z6833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6869 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1046,Z2332,(R (R Z4303 u26 26) u90 90)⟩,⟨⟨Z295,Z7060,Z295,Z295⟩,(R (R Z1282 u90 90) u91 91),(R u126 (R u118 Z2809 118) 126),(R (R (R Z5204 u26 26) u90 90) u117 117)⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z7406 u104 104),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,Z1755,Z3375,(R (R (R (R Z5380 u26 26) u42 42) u60 60) u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z7798 u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u118 Z1956 118),Z3733,Z6741⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6893,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u118 Z1109 118),(R Z2449 u107 107),(R Z4464 u60 60)⟩,⟨⟨(R u71 Z321 71),Z7146,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1497 u94 94) u125 125),(R u127 Z2859 127),(R Z5303 u117 117)⟩,⟨⟨Z609,Z7468,Z609,Z609⟩,(R Z1813 u107 107),Z3491,(R (R (R (R Z5413 u26 26) u60 60) u90 90) u117 117)⟩,⟨⟨(R Z809 u76 76),(R (R Z7846 u104 104) u116 116),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u71 Z2019 71),Z3795,Z6767⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1163 71),(R u121 Z2548 121),Z4923⟩,⟨⟨(R u7 Z341 7),(R Z7197 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2957 121),(R (R Z5337 u26 26) u90 90)⟩,⟨⟨Z653,(R (R Z7559 u104 104) u116 116),Z653,Z653⟩,Z1831,Z3572,(R Z5698 u117 117)⟩,⟨Z864,(R Z2131 u107 107),Z3832,Z6806⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6982 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1210,Z2658,Z4995⟩,⟨⟨(R u65 Z422 65),(R Z7267 u104 104),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1694 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z7713 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1893,Z3633,Z6716⟩,⟨(R u84 Z998 84),(R u43 (R u12 Z2249 12) 43),(R (R (R Z4254 u26 26) u90 90) u91 91),(R (R Z6843 u28 28) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6876 u104 104) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1072 u117 117),(R (R Z2344 u110 110) u125 125),(R Z4318 u91 91)⟩,⟨⟨(R u7 Z305 7),(R Z7072 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1443 u76 76) u90 90) u91 91),(R u126 (R u118 Z2816 118) 126),(R Z5219 u91 91)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z7420,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,Z1760,Z3386,(R (R Z5394 u26 26) u90 90)⟩,⟨⟨Z774,(R Z7806 u116 116),Z774,Z774⟩,(R u7 Z1981 7),Z3741,Z6751⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6897,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,Z2472,(R Z4562 u42 42)⟩,⟨⟨(R u71 Z326 71),(R Z7158 u104 104),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1556,(R Z2874 u117 117),(R (R (R (R Z5317 u26 26) u42 42) u90 90) u91 91)⟩,⟨⟨Z626,Z7473,Z626,Z626⟩,(R Z1817 u107 107),Z3505,(R (R (R Z5469 u42 42) u91 91) u117 117)⟩,⟨(R u1 Z817 1),Z2041,Z3803,Z6772⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6925,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1171 71),(R (R Z2610 u116 116) u122 122),Z4932⟩,⟨⟨(R u71 Z361 71),Z7201,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1649,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5342 u26 26) u42 42) u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7596 u28 28),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1836,Z3591,(R u58 (R Z6193 u28 28) 58)⟩,⟨(R u84 Z902 84),(R (R Z2183 u110 110) u122 122),Z3868,(R Z6816 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7009,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1217,(R Z2662 u116 116),Z5037⟩,⟨⟨(R u65 Z430 65),(R Z7278 u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1701 65),Z3319,(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z7738 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1919,Z3649,Z6720⟩,⟨(R u84 Z1004 84),Z2280,(R (R Z4266 u26 26) u90 90),(R Z6851 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6861 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R u84 Z1021 84) u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z4283 u26 26) u90 90)⟩,⟨⟨Z267,(R (R Z7029 u104 104) u116 116),Z267,Z267⟩,(R u84 Z1225 84),(R (R Z2689 u20 20) u50 50),(R Z5044 u50 50)⟩,⟨⟨Z484,Z7300,Z484,Z484⟩,Z1741,Z3337,(R (R (R Z5371 u26 26) u60 60) u90 90)⟩,⟨⟨(R u71 Z739 71),(R Z7753 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1924,Z3677,(R Z6726 u104 104)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6886,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1077,(R Z2425 u63 63),(R Z4359 u91 91)⟩,⟨⟨(R u7 Z314 7),Z7083,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2828,Z5244⟩,⟨⟨(R u12 Z555 12),(R Z7439 u104 104),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1765,Z3439,(R (R Z5400 u26 26) u90 90)⟩,⟨⟨Z799,(R Z7823 u104 104),Z799,Z799⟩,(R u7 Z1992 7),Z3759,Z6756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6903,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1141 7),(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z4675 u50 50)⟩,⟨⟨(R u71 Z331 71),Z7189,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u127 Z1589 127),Z2897,(R (R (R (R Z5323 u26 26) u90 90) u91 91) u117 117)⟩,⟨⟨Z641,Z7515,Z641,Z641⟩,Z1823,Z3522,(R Z5606 u60 60)⟩,⟨(R u65 Z847 65),Z2053,Z3821,Z6786⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6939,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1184,Z2632,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u71 Z368 71),(R Z7243 u104 104),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1658 u94 94) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5349 u26 26) u90 90)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7636,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1853,Z3613,(R (R u58 Z6513 58) u104 104)⟩,⟨(R Z940 u20 20),(R u43 Z2196 43),Z4103,Z6823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6866,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1038,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z4291 u26 26) u50 50) u90 90)⟩,⟨⟨Z287,(R Z7048 u104 104),Z287,Z287⟩,Z1232,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z5198 u26 26) u42 42) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7375 u116 116),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1752,Z3357,(R (R (R Z5377 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z7771 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1937,Z3716,Z6733⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6890,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1100 u30 30) u54 54),(R u127 Z2437 127),Z4422⟩,⟨⟨(R u71 Z318 71),(R Z7130 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1490,(R u127 Z2856 127),(R Z5292 u50 50)⟩,⟨⟨(R u12 Z568 12),Z7461,(R u12 Z568 12),(R u12 Z568 12)⟩,Z1794,Z3449,(R (R (R (R Z5406 u26 26) u50 50) u60 60) u90 90)⟩,⟨⟨(R Z806 u76 76),(R Z7833 u104 104),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u7 Z1997 7),Z3763,(R Z6762 u116 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6907 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),(R u121 Z2541 121),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u7 Z337 7),Z7194,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1606,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z5330 u26 26) u42 42) u90 90)⟩,⟨⟨Z649,(R Z7544 u116 116),Z649,Z649⟩,Z1827,Z3545,Z5635⟩,⟨(R u65 Z854 65),(R u121 Z2119 121),Z3827,Z6794⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6957 u116 116),(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1207 u20 20),Z2655,(R Z4987 u117 117)⟩,⟨⟨(R u65 Z415 65),(R Z7256 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u1 Z1672 1),(R u127 Z3256 127),(R (R Z5355 u26 26) u90 90)⟩,⟨⟨Z705,Z7705,Z705,Z705⟩,Z1871,Z3619,Z6713⟩,⟨(R u84 Z950 84),(R (R u43 (R Z2212 u41 41) 43) u59 59),Z4236,(R Z6834 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6872 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1051,Z2334,(R (R (R Z4306 u26 26) u60 60) u90 90)⟩,⟨⟨Z296,Z7061,Z296,Z296⟩,Z1358,(R u126 (R u118 Z2812 118) 126),(R (R (R Z5206 u26 26) u60 60) u90 90)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z7409 u116 116),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1756,Z3382,(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z758,Z7800,Z758,Z758⟩,(R u118 Z1969 118),Z3735,(R Z6743 u104 104)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6894,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u118 Z1112 118),Z2454,Z4484⟩,⟨⟨(R u71 Z322 71),(R Z7147 u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1498 u94 94) u125 125),(R u127 Z2860 127),(R (R (R Z5314 u26 26) u90 90) u91 91)⟩,⟨⟨Z620,(R Z7469 u104 104),Z620,Z620⟩,Z1814,Z3498,(R (R (R Z5415 u26 26) u60 60) u90 90)⟩,⟨(R Z810 u76 76),(R u71 Z2021 71),Z3799,Z6768⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6912 u104 104),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1165 71),(R Z2556 u117 117),Z4924⟩,⟨⟨(R u7 Z342 7),Z7198,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2961 121),(R (R (R Z5338 u26 26) u60 60) u90 90)⟩,⟨⟨Z654,(R Z7588 u28 28),Z654,Z654⟩,Z1832,Z3574,(R u58 Z6057 58)⟩,⟨(R (R Z887 u20 20) u50 50),Z2164,Z3854,Z6807⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6985,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1212,Z2659,Z5005⟩,⟨⟨(R u65 Z424 65),(R Z7270 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1695 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5360 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z7716 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1897,Z3635,Z6717⟩,⟨(R u84 Z999 84),(R u43 (R u12 Z2251 12) 43),(R (R (R Z4256 u26 26) u90 90) u91 91),(R (R Z6846 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6879 u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1073 u117 117),(R (R Z2345 u110 110) u125 125),(R Z4322 u91 91)⟩,⟨⟨(R u7 Z306 7),Z7074,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1447,(R u126 (R u118 Z2818 118) 126),(R Z5229 u50 50)⟩,⟨⟨(R u12 Z547 12),(R Z7421 u116 116),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1761,Z3388,(R (R (R Z5395 u26 26) u60 60) u90 90)⟩,⟨⟨(R u12 Z777 12),(R Z7809 u104 104),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u7 Z1984 7),Z3754,Z6752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6898,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1132 7),(R (R Z2475 u46 46) u64 64),(R Z4571 u42 42)⟩,⟨⟨(R u71 Z327 71),(R (R Z7165 u104 104) u116 116),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1574,Z2878,(R (R (R Z5319 u26 26) u90 90) u91 91)⟩,⟨⟨Z628,(R (R Z7481 u104 104) u116 116),Z628,Z628⟩,Z1818,Z3506,(R (R (R Z5497 u50 50) u60 60) u91 91)⟩,⟨(R u1 Z823 1),Z2042,Z3806,(R Z6774 u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6927 u104 104),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1172 71),Z2613,(R Z4933 u117 117)⟩,⟨⟨(R u71 Z362 71),Z7203,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1654 u94 94) u128 128),(R u127 (R u121 Z3045 121) 127),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨Z679,(R Z7610 u116 116),Z679,Z679⟩,Z1837,Z3594,(R (R u58 Z6213 58) u104 104)⟩,⟨(R u84 Z903 84),(R (R Z2185 u110 110) u122 122),Z3875,Z6817⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7011 u104 104),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u84 Z1219 84),(R Z2663 u116 116),(R Z5038 u117 117)⟩,⟨⟨(R u65 Z431 65),(R (R Z7285 u104 104) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1703 65),Z3321,(R (R (R Z5367 u26 26) u50 50) u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R Z7739 u28 28) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1920 u117 117),Z3670,Z6722⟩,⟨(R u84 Z1007 84),Z2282,(R (R Z4267 u26 26) u90 90),Z6856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6863,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R u84 Z1022 84) u116 116),(R Z2294 u76 76),(R (R Z4286 u26 26) u90 90)⟩,⟨⟨Z268,Z7037,Z268,Z268⟩,(R u84 Z1226 84),(R (R Z2691 u20 20) u60 60),(R (R (R Z5193 u26 26) u90 90) u91 91)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7302 u104 104),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1743,Z3341,(R (R (R Z5374 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1925,Z3689,(R Z6729 u116 116)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6887,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1079,(R u127 Z2430 127),(R (R Z4364 u60 60) u91 91)⟩,⟨⟨(R u7 Z315 7),Z7084,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1484,(R Z2847 u63 63),(R Z5258 u42 42)⟩,⟨⟨(R u12 Z557 12),(R Z7442 u116 116),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1771,Z3443,(R (R (R Z5401 u26 26) u60 60) u90 90)⟩,⟨⟨Z800,(R Z7824 u104 104),Z800,Z800⟩,(R u7 Z1993 7),Z3760,Z6757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6904,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1143 7),(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z4695 u117 117)⟩,⟨⟨(R u71 Z332 71),Z7191,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u127 Z1594 127),(R (R Z2902 u54 54) u64 64),(R (R (R Z5324 u26 26) u90 90) u91 91)⟩,⟨⟨Z644,(R Z7520 u116 116),Z644,Z644⟩,Z1824,Z3524,(R Z5632 u50 50)⟩,⟨(R u65 Z849 65),Z2055,Z3823,(R Z6788 u104 104)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z6941 u104 104),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1197,(R (R Z2634 u49 49) u59 59),(R (R (R Z4950 u26 26) u60 60) u90 90)⟩,⟨⟨(R Z386 u104 104),(R Z7248 u28 28),(R Z386 u104 104),(R Z386 u104 104)⟩,Z1659,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z5350 u26 26) u60 60) u90 90)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z7641 u116 116),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1859,Z3614,(R u58 (R Z6545 u28 28) 58)⟩,⟨(R Z942 u20 20),(R u43 Z2198 43),(R (R Z4191 u26 26) u90 90),Z6830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6867 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1041,(R (R Z2319 u46 46) u61 61),(R (R (R Z4292 u26 26) u50 50) u90 90)⟩,⟨⟨Z288,(R Z7051 u116 116),Z288,Z288⟩,(R u121 Z1279 121),(R (R Z2743 u54 54) u61 61),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R u12 Z499 12),(R (R Z7390 u104 104) u116 116),(R u12 Z499 12),(R u12 Z499 12)⟩,Z1753,Z3372,(R (R (R (R Z5378 u26 26) u42 42) u90 90) u117 117)⟩,⟨⟨(R u71 Z748 71),(R (R Z7789 u104 104) u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1945 u46 46) u54 54),Z3719,(R Z6738 u28 28)⟩⟩,⟨⟨⟨Z35,(R Z6891 u28 28),Z35,Z35⟩,Z1103,(R u127 Z2441 127),(R Z4430 u42 42)⟩,⟨⟨(R u71 Z319 71),(R (R Z7132 u28 28) u104 104),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1495 u94 94) u125 125),Z2857,(R Z5298 u50 50)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z7463 u104 104),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1797,Z3458,(R (R (R Z5410 u26 26) u60 60) u90 90)⟩,⟨⟨(R Z807 u76 76),(R (R Z7835 u104 104) u116 116),(R Z807 u76 76),(R Z807 u76 76)⟩,(R u71 Z2016 71),Z3764,Z6764⟩⟩,⟨⟨⟨Z88,Z6909,Z88,Z88⟩,(R u71 Z1158 71),(R u121 Z2542 121),(R Z4724 u60 60)⟩,⟨⟨(R u7 Z338 7),Z7195,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1614,(R u121 Z2955 121),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨Z651,(R Z7547 u104 104),Z651,Z651⟩,Z1828,Z3546,(R Z5636 u60 60)⟩,⟨(R u65 Z856 65),(R u121 Z2126 121),Z3829,Z6795⟩⟩,⟨⟨⟨Z194,Z6975,Z194,Z194⟩,(R Z1208 u20 20),Z2656,Z4988⟩,⟨⟨(R u65 Z418 65),Z7265,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1689 65),(R u127 Z3257 127),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z7707 u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1879,Z3620,Z6714⟩,⟨(R Z969 u91 91),Z2242,(R Z4240 u117 117),(R Z6837 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6874 u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1054,Z2336,(R (R (R Z4307 u26 26) u60 60) u90 90)⟩,⟨⟨Z297,(R Z7063 u104 104),Z297,Z297⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u126 (R u118 Z2813 118) 126),(R (R Z5212 u42 42) u91 91)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z7416,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1758,Z3384,(R (R (R Z5391 u26 26) u50 50) u90 90)⟩,⟨⟨(R u12 Z770 12),(R Z7801 u116 116),(R u12 Z770 12),(R u12 Z770 12)⟩,(R (R Z1972 u104 104) u110 110),Z3738,(R Z6746 u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6895,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u118 Z1118 118),Z2459,Z4486⟩,⟨⟨(R u71 Z324 71),(R Z7153 u104 104),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1553,(R u127 Z2868 127),(R (R (R Z5315 u26 26) u90 90) u91 91)⟩,⟨⟨Z621,Z7470,Z621,Z621⟩,(R Z1815 u107 107),Z3500,(R Z5459 u91 91)⟩,⟨Z811,(R u71 Z2022 71),Z3800,Z6770⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6915 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1167 71),(R u118 Z2592 118),Z4926⟩,⟨⟨(R u7 Z343 7),Z7199,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1638,(R u121 Z2962 121),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨Z657,(R Z7590 u28 28),Z657,Z657⟩,Z1834,Z3578,(R (R u58 Z6081 58) u104 104)⟩,⟨(R u84 Z891 84),Z2166,Z3861,Z6811⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6990 u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u84 Z1213 84),(R Z2660 u116 116),Z5009⟩,⟨⟨(R u65 Z427 65),(R Z7273 u104 104),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1698 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R (R Z5361 u26 26) u60 60) u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R Z7725 u104 104) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1899,Z3642,Z6718⟩,⟨(R u84 Z1001 84),(R u12 Z2260 12),(R (R Z4263 u26 26) u90 90),Z6849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6881 u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1074 u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z4330 u42 42) u91 91)⟩,⟨⟨(R u7 Z309 7),Z7075,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1461,(R u118 (R Z2821 u117 117) 118),Z5232⟩,⟨⟨(R u12 Z548 12),Z7427,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1762,Z3390,(R (R (R Z5397 u26 26) u50 50) u90 90)⟩,⟨⟨Z788,(R (R Z7810 u104 104) u116 116),Z788,Z788⟩,(R u7 Z1986 7),Z3756,Z6753⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6899 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1135 7),(R (R Z2477 u46 46) u64 64),Z4631⟩,⟨⟨(R u71 Z328 71),(R Z7168 u116 116),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1578 u63 63),Z2884,(R (R (R Z5320 u26 26) u90 90) u91 91)⟩,⟨⟨Z631,(R Z7484 u116 116),Z631,Z631⟩,Z1819,Z3517,(R (R (R Z5504 u60 60) u91 91) u117 117)⟩,⟨(R u65 Z840 65),Z2044,Z3808,(R Z6777 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6930 u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),Z2619,Z4934⟩,⟨⟨(R u71 Z363 71),Z7204,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1655 u94 94) u128 128),(R u121 Z3046 121),(R (R Z5345 u26 26) u90 90)⟩,⟨⟨Z680,(R Z7616 u116 116),Z680,Z680⟩,Z1838,Z3595,(R u58 Z6305 58)⟩,⟨(R u84 Z906 84),(R (R Z2187 u110 110) u122 122),Z3881,Z6818⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7014 u116 116),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u84 Z1220 84),(R Z2664 u116 116),Z5039⟩,⟨⟨Z436,(R Z7286 u104 104),Z436,Z436⟩,(R u65 Z1704 65),Z3322,(R (R Z5368 u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z7746 u28 28) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1921 u117 117),Z3671,Z6723⟩,⟨(R u84 Z1010 84),Z2285,(R (R Z4271 u26 26) u90 90),Z6857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17788 ok17788)
