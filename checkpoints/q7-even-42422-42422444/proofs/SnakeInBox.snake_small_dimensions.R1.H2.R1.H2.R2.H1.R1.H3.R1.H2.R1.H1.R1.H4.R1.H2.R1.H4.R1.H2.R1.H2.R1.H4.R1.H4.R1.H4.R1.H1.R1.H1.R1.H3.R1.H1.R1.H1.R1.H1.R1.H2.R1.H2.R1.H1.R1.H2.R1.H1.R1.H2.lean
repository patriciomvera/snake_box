import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s11038 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 6376054815) (lf 123151745466440) (lf 9518817198302440800262)) (node (lf 1324114368627269638) (lf 131407076245678) (lf 2416082956) (lf 1324114368627269638)) (node (lf 1098981675520925874) (lf 3162407) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5167939596) (lf 9150539909450900865052) (lf 5167939596) (lf 5167939596))) (node (node (lf 3288604689) (lf 57181383442468) (lf 9150666036628746534988) (lf 3288604689)) (node (lf 1417261) (lf 2056439) (lf 12348882964) (lf 1417261)) (node (lf 34088820228122) (lf 3342697) (lf 34088820228122) (lf 34088820228122)) (node (lf 15034073292) (lf 9150566939844758159404) (lf 15034073292) (lf 15034073292))) (node (node (lf 1286173) (lf 62129454243941) (lf 1117015860944126048) (lf 1286173)) (node (lf 7449485359) (lf 974951) (lf 108864000032838) (lf 7449485359)) (node (lf 4362584096) (lf 98963160465432) (lf 4362584096) (lf 4362584096)) (node (lf 66526426882133) (lf 9150593965840568942644) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 35736342732825) (lf 16175177957) (lf 16845176852) (lf 35736342732825)) (node (lf 11216124826914795126800) (lf 7449862207) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 56630687948871) (lf 123151745466392) (lf 56630687948871) (lf 56630687948871)) (node (lf 66526426767385) (lf 1117024657037197370) (lf 66526426767385) (lf 66526426767385)))) (node (node (node (lf 106507) (lf 6510329888) (lf 136347495612488) (lf 106507)) (node (lf 1515687) (lf 62129789796400) (lf 12348194828) (lf 1515687)) (node (lf 135252682408114) (lf 3162411) (lf 135252682408114) (lf 135252682408114)) (node (lf 6375989319) (lf 9150620974244193681436) (lf 6375989319) (lf 6375989319))) (node (node (lf 29139004497941) (lf 134156258156770) (lf 9150666041026793046100) (lf 29139004497941)) (node (lf 26941055082509) (lf 2056419) (lf 101165808025632) (lf 26941055082509)) (node (lf 12953559197) (lf 3219847) (lf 12953559197) (lf 12953559197)) (node (lf 14698586323) (lf 1116987273641803820) (lf 14698586323) (lf 14698586323))) (node (node (lf 17594132414484) (lf 62129454243913) (lf 9150666049822886068324) (lf 17594132414484)) (node (lf 7449468967) (lf 2023655) (lf 1071965570348154950) (lf 7449468967)) (node (lf 869299194305118384) (lf 136347495383064) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332287348761) (lf 9150666023434607001652) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 53330676293657) (lf 15906676909) (lf 1103512761730449446) (lf 53330676293657)) (node (lf 16174686381) (lf 7382745150) (lf 16174686381) (lf 16174686381)) (node (lf 15436726471) (lf 136347495776280) (lf 15436726471) (lf 15436726471)) (node (lf 52232909840411) (lf 9150503900445091135552) (lf 52232909840411) (lf 52232909840411)))) (node (node (node (lf 42333143965709) (lf 15101272225) (lf 1080989262411497544) (lf 42333143965709)) (node (lf 58827831877675) (lf 132507124990128) (lf 118753161543692) (lf 58827831877675)) (node (lf 12953526453) (lf 3178801) (lf 12953526453) (lf 12953526453)) (node (lf 1958095) (lf 1116987273641410604) (lf 1958095) (lf 1958095))) (node (node (lf 10256524826167014998022) (lf 61029942616103) (lf 1080990361923141718) (lf 10256524826167014998022)) (node (lf 1062952877965025450) (lf 1859763) (lf 972878685722574886) (lf 1062952877965025450)) (node (lf 4362592315) (lf 1117018059967332359) (lf 4362592315) (lf 4362592315)) (node (lf 134154915848402) (lf 1116991671688036404) (lf 134154915848402) (lf 134154915848402))) (node (node (lf 12617752730) (lf 66527500738633) (lf 16844488716) (lf 12617752730)) (node (lf 16040452267) (lf 136905708437688) (lf 16040452267) (lf 16040452267)) (node (lf 4765294659) (lf 5771952152) (lf 4765294659) (lf 4765294659)) (node (lf 66526963769429) (lf 1117009263874179130) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 15033958561) (lf 7584211051) (lf 16442523716) (lf 15033958561)) (node (lf 3959857203) (lf 3318163) (lf 3959857203) (lf 3959857203)) (node (lf 57730333745221) (lf 8412490002516081475612) (lf 57730333745221) (lf 57730333745221)) (node (lf 1126021967331868826) (lf 9150566950839874437184) (lf 1126021967331868826) (lf 1126021967331868826)))) (node (node (node (lf 1695919) (lf 15504023779) (lf 136347495776328) (lf 1695919)) (node (lf 90068884532267569981440010) (lf 679987) (lf 118759604551692) (lf 90068884532267569981440010)) (node (lf 2039993) (lf 3293511) (lf 2039993) (lf 2039993)) (node (lf 16040714439) (lf 9150503889449974857772) (lf 16040714439) (lf 16040714439))) (node (node (lf 85231410240267290920763402) (lf 1108016365720846502) (lf 9150612001129799385178) (lf 85231410240267290920763402)) (node (lf 1433647) (lf 2007253) (lf 972878686393663536) (lf 1433647)) (node (lf 12886466734) (lf 954857684640038936) (lf 12886466734) (lf 12886466734)) (node (lf 4353854988144777773126) (lf 98963160743988) (lf 4353854988144777773126) (lf 4353854988144777773126))) (node (node (lf 4228112411) (lf 60480320979018) (lf 16441966612) (lf 4228112411)) (node (lf 1450033) (lf 2007277) (lf 1450033) (lf 1450033)) (node (lf 55531042086981) (lf 131948912115736) (lf 55531042086981) (lf 55531042086981)) (node (lf 66526426865689) (lf 1117015860944044090) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 55528894275619) (lf 131957436235982) (lf 134704670769240) (lf 55528894275619)) (node (lf 1482805) (lf 3211535) (lf 1482805) (lf 1482805)) (node (lf 13826097355) (lf 864776896133988380) (lf 13826097355) (lf 13826097355)) (node (lf 6510338139) (lf 1116998268758081600) (lf 6510338139) (lf 6510338139))))) (node (node (node (node (lf 188423) (lf 14967062734) (lf 125351037157448) (lf 188423)) (node (lf 1433767) (lf 1974385) (lf 91262015406092) (lf 1433767)) (node (lf 134152768102578) (lf 3227943) (lf 134152768102578) (lf 134152768102578)) (node (lf 15839371466) (lf 1116978477548617756) (lf 15839371466) (lf 15839371466))) (node (node (lf 1543675923) (lf 55531914428452) (lf 1008922871206690900) (lf 1543675923)) (node (lf 26941055131685) (lf 2023651) (lf 12348882966) (lf 26941055131685)) (node (lf 32438948806682) (lf 3285391) (lf 32438948806682) (lf 32438948806682)) (node (lf 16107962574) (lf 9150593961442522431532) (lf 16107962574) (lf 16107962574))) (node (node (lf 18143888236565) (lf 66527500755045) (lf 9150666047623862812768) (lf 18143888236565)) (node (lf 3154468903) (lf 974935) (lf 118759604682840) (lf 3154468903)) (node (lf 4362469408) (lf 1080962874132037656) (lf 4362469408) (lf 4362469408)) (node (lf 48934106603545) (lf 9150611980239078457396) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 53328528777241) (lf 16175177933) (lf 134701583253540) (lf 53328528777241)) (node (lf 11216124835161333678096) (lf 7919747166) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 98531217785703672605851654) (lf 136347495612440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644776148) (lf 105558888218688) (lf 16644776148) (lf 16644776148)))) (node (node (node (lf 221195) (lf 6510280736) (lf 1117012562409111624) (lf 221195)) (node (lf 1515697) (lf 7584202800) (lf 104457765552140) (lf 1515697)) (node (lf 135252279705766) (lf 3195179) (lf 135252279705766) (lf 135252279705766)) (node (lf 7449731143) (lf 1116978477548781596) (lf 7449731143) (lf 7449731143))) (node (node (lf 46731190542357) (lf 16376496357) (lf 1117015860944044118) (lf 46731190542357)) (node (lf 24741830492172) (lf 2056403) (lf 855771897110446112) (lf 24741830492172)) (node (lf 12685058221) (lf 1116991671687872523) (lf 12685058221) (lf 12685058221)) (node (lf 48384216547396) (lf 9150666019036560490540) (lf 48384216547396) (lf 48384216547396))) (node (node (lf 15944663597068) (lf 66527500755017) (lf 1117019159479009382) (lf 15944663597068)) (node (lf 12819243183) (lf 2039929) (lf 12819243183) (lf 12819243183)) (node (lf 869299194305118368) (lf 105558888153112) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66526426882121) (lf 1116998268757737530) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 123708011454621) (lf 15906480301) (lf 1103478677137915946) (lf 123708011454621)) (node (lf 132504104607917) (lf 3195139) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933166964805) (lf 1117024657037197336) (lf 48933166964805) (lf 48933166964805)) (node (lf 51683154083914) (lf 9150539929242110165056) (lf 51683154083914) (lf 51683154083914)))) (node (node (node (lf 42334217805837) (lf 123709958062240) (lf 1117018059967332424) (lf 42334217805837)) (node (lf 58827831894059) (lf 974947) (lf 122052099080204) (lf 58827831894059)) (node (lf 1515701) (lf 3211569) (lf 1515701) (lf 1515701)) (node (lf 13893198023) (lf 9150449846254446313516) (lf 13893198023) (lf 13893198023))) (node (node (lf 18143619768341) (lf 57731273252903) (lf 1117019159478976598) (lf 18143619768341)) (node (lf 129754184655018) (lf 1728691) (lf 972878685991010346) (lf 129754184655018)) (node (lf 4362592303) (lf 85767678558232) (lf 4362592303) (lf 4362592303)) (node (lf 16376307922) (lf 9150503893848021368884) (lf 16376307922) (lf 16376307922))) (node (node (lf 12617777309) (lf 66528037642313) (lf 16441966604) (lf 12617777309)) (node (lf 12819226791) (lf 2056411) (lf 12819226791) (lf 12819226791)) (node (lf 5033730115) (lf 123151745351704) (lf 5033730115) (lf 5033730115)) (node (lf 53332287332377) (lf 123151745466426) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 2617548835) (lf 7584211047) (lf 1103500669249847366) (lf 2617548835)) (node (lf 3557187619) (lf 3178765) (lf 3557187619) (lf 3557187619)) (node (lf 468422744657674308) (lf 9150359765465805717532) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 1126021967331803290) (lf 9150593972437638709312) (lf 1126021967331803290) (lf 1126021967331803290)))) (node (node (node (lf 1687726) (lf 1876069) (lf 1117024657037197384) (lf 1687726)) (node (lf 11678351531) (lf 64877763379250) (lf 12348882956) (lf 11678351531)) (node (lf 34638576050203) (lf 3342663) (lf 34638576050203) (lf 34638576050203)) (node (lf 16174932173) (lf 8265096202707324796972) (lf 16174932173) (lf 16174932173))) (node (node (lf 85232590831888008332066826) (lf 1071983720075411622) (lf 9150621008329054142554) (lf 85232590831888008332066826)) (node (lf 3288719403) (lf 2007221) (lf 101166881767472) (lf 3288719403)) (node (lf 1581121) (lf 1008900880973791256) (lf 1581121) (lf 1581121)) (node (lf 1777753) (lf 1080962874132316212) (lf 1777753) (lf 1777753))) (node (node (lf 6375596059) (lf 60480320978986) (lf 134701985955860) (lf 6375596059)) (node (lf 62126769446957) (lf 2007229) (lf 62126769446957) (lf 62126769446957)) (node (lf 1630279) (lf 136347495497752) (lf 1630279) (lf 1630279)) (node (lf 66526963769417) (lf 1117018059967332410) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 55528894341157) (lf 131957436235950) (lf 1103512765085892696) (lf 55528894341157)) (node (lf 3557179428) (lf 3260687) (lf 3557179428) (lf 3557179428)) (node (lf 42336231399437) (lf 9150449837458353291292) (lf 42336231399437) (lf 42336231399437)) (node (lf 6510338135) (lf 9150666030031676768320) (lf 6510338135) (lf 6510338135))))) (node (node (node (node (lf 319495) (lf 6510329944) (lf 126450683002952) (lf 319495)) (node (lf 1892519) (lf 62129856913457) (lf 93461307097100) (lf 1892519)) (node (lf 104465954128038) (lf 3309863) (lf 104465954128038) (lf 104465954128038)) (node (lf 1695823) (lf 9150566931048665137180) (lf 1695823) (lf 1695823))) (node (node (lf 1812111379) (lf 57181383196708) (lf 1117009263874195540) (lf 1812111379)) (node (lf 26941055131661) (lf 2023635) (lf 972878684917268506) (lf 26941055131661)) (node (lf 12953559221) (lf 3252619) (lf 12953559221) (lf 12953559221)) (node (lf 5839167571) (lf 9150611975841031946284) (lf 5839167571) (lf 5839167571))) (node (node (lf 15944730714125) (lf 57731273498697) (lf 8855473108646722584676) (lf 15944730714125)) (node (lf 4228243499) (lf 7986798679) (lf 1071975470918910040) (lf 4228243499)) (node (lf 106115691389089) (lf 1116991671687872536) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332287348809) (lf 9150620987438333214772) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 35736342732817) (lf 16175177901) (lf 134701985955876) (lf 35736342732817)) (node (lf 12953460911) (lf 7919747134) (lf 12953460911) (lf 12953460911)) (node (lf 98531217821732469624815622) (lf 1117015860944044056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16644833497) (lf 1008911876090298432) (lf 16644833497) (lf 16644833497)))) (node (node (node (lf 352267) (lf 15101321433) (lf 1117015860944044104) (lf 352267)) (node (lf 12349472934) (lf 7584153648) (lf 4563566604) (lf 12349472934)) (node (lf 135252682408102) (lf 3260715) (lf 135252682408102) (lf 135252682408102)) (node (lf 1695943) (lf 9150666010240467468316) (lf 1695943) (lf 1695943))) (node (node (lf 46732801155093) (lf 1892455) (lf 1035953265466703958) (lf 46732801155093)) (node (lf 26391299260428) (lf 2056371) (lf 118759604551716) (lf 26391299260428)) (node (lf 12684992669) (lf 136347495383047) (lf 12684992669) (lf 12684992669)) (node (lf 48384216547348) (lf 1116991671687921716) (lf 48384216547348) (lf 48384216547348))) (node (node (lf 17594132365324) (lf 66528037642341) (lf 9150666050922397696102) (lf 17594132365324)) (node (lf 11745452199) (lf 8121139304) (lf 11745452199) (lf 11745452199)) (node (lf 869299194036617376) (lf 1116998268757737496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 48934106505241) (lf 136347495497786) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 12886220956) (lf 1957999) (lf 16443179076) (lf 12886220956)) (node (lf 16174817457) (lf 3260675) (lf 16174817457) (lf 16174817457)) (node (lf 57729259987013) (lf 7527046286976412385308) (lf 57729259987013) (lf 57729259987013)) (node (lf 51683154083866) (lf 1008911876090413120) (lf 51683154083866) (lf 51683154083866)))) (node (node (node (lf 9887652997286160605194) (lf 7181475939) (lf 1080990361923141704) (lf 9887652997286160605194)) (node (lf 90067113590792198824411146) (lf 974899) (lf 6979485708) (lf 90067113590792198824411146)) (node (lf 1581241) (lf 3244337) (lf 1581241) (lf 1581241)) (node (lf 14966972619) (lf 1116987273641525292) (lf 14966972619) (lf 14966972619))) (node (node (lf 1269787) (lf 4353927054535982596166) (lf 136347495776342) (lf 1269787)) (node (lf 129754989961386) (lf 2040053) (lf 101166479114282) (lf 129754989961386)) (node (lf 4362592287) (lf 1116978477548142616) (lf 4362592287) (lf 4362592287)) (node (lf 16376332501) (lf 9150539922645040398388) (lf 16376332501) (lf 16376332501))) (node (node (lf 2214846491) (lf 13282196226605860044900) (lf 134701583253516) (lf 2214846491)) (node (lf 16040452263) (lf 2056429) (lf 16040452263) (lf 16040452263)) (node (lf 55530505183301) (lf 125351037042712) (lf 55530505183301) (lf 55530505183301)) (node (lf 66526426865737) (lf 136347495612474) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 2885984291) (lf 7449960551) (lf 134703462809670) (lf 2885984291)) (node (lf 3557187603) (lf 3195149) (lf 3557187603) (lf 3557187603)) (node (lf 1663051) (lf 9150395794262824747036) (lf 1663051) (lf 1663051)) (node (lf 1126020317460381850) (lf 9150611986836148224064) (lf 1126020317460381850) (lf 1126020317460381850)))) (node (node (node (lf 2214731789) (lf 57731139018789) (lf 1117004865827684428) (lf 2214731789)) (node (lf 11678351531) (lf 2023669) (lf 130854232637452) (lf 11678351531)) (node (lf 34088820293674) (lf 3318163) (lf 34088820293674) (lf 34088820293674)) (node (lf 16175079631) (lf 9150539918246993887276) (lf 16175079631) (lf 16175079631))) (node (node (lf 85232590957989897410068490) (lf 1108012517094375590) (lf 1117012562409242714) (lf 85232590957989897410068490)) (node (lf 3288719399) (lf 991351) (lf 1071957878195994672) (lf 3288719399)) (node (lf 35738356162593) (lf 1116987273641295896) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287348821) (lf 1116991671688151092) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1318945) (lf 60480320782378) (lf 16442228756) (lf 1318945)) (node (lf 62126769446929) (lf 1941693) (lf 62126769446929) (lf 62126769446929)) (node (lf 56630687899719) (lf 116554004594712) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287234073) (lf 1117019159478976570) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1324083581831888902) (lf 131957436039342) (lf 1476558860) (lf 1324083581831888902)) (node (lf 3557179412) (lf 3162391) (lf 3557179412) (lf 3557179412)) (node (lf 5167988804) (lf 1116978477548503068) (lf 5167988804) (lf 5167988804)) (node (lf 6376087639) (lf 116554004594760) (lf 6376087639) (lf 6376087639))))) (node (node (node (node (lf 581639) (lf 53332622901280) (lf 131948912230472) (lf 581639)) (node (lf 1450151) (lf 7584202856) (lf 96760244633612) (lf 1450151)) (node (lf 1107989974287270054) (lf 3326247) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5302214727) (lf 9150593952646429409308) (lf 5302214727) (lf 5302214727))) (node (node (lf 29139004465171) (lf 16376439010) (lf 9150593983432754987092) (lf 29139004465171)) (node (lf 24741897609229) (lf 2023603) (lf 972878685319921696) (lf 24741897609229)) (node (lf 12953559213) (lf 3187075) (lf 12953559213) (lf 12953559213)) (node (lf 6107619411) (lf 9150620983040286703660) (lf 6107619411) (lf 6107619411))) (node (node (lf 18143888187405) (lf 66528037642343) (lf 9150621013826612281444) (lf 18143888187405)) (node (lf 4228243495) (lf 2040055) (lf 130854232637544) (lf 4228243495)) (node (lf 106115691323553) (lf 5771837464) (lf 106115691323553) (lf 106115691323553)) (node (lf 66526963769431) (lf 1116991671688314932) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 53330676293661) (lf 15906676941) (lf 1103490771497566246) (lf 53330676293661)) (node (lf 12953460909) (lf 7919616062) (lf 12953460909) (lf 12953460909)) (node (lf 1687751) (lf 1080990361923141656) (lf 1687751) (lf 1687751)) (node (lf 1794139) (lf 1116998268757803072) (lf 1794139) (lf 1794139)))) (node (node (node (lf 614411) (lf 123710025179297) (lf 1035953265466703944) (lf 614411)) (node (lf 1400875) (lf 16175194289) (lf 108856348934156) (lf 1400875)) (node (lf 135252682358950) (lf 3309867) (lf 135252682358950) (lf 135252682358950)) (node (lf 1827023) (lf 9150395803058917769260) (lf 1827023) (lf 1827023))) (node (node (lf 46732801187861) (lf 61029942616135) (lf 1117018059967332438) (lf 46732801187861)) (node (lf 103365905588394) (lf 1859795) (lf 12348882980) (lf 103365905588394)) (node (lf 1564735) (lf 136347495383051) (lf 1564735) (lf 1564735)) (node (lf 46734747664404) (lf 9150449850652492824628) (lf 46734747664404) (lf 46734747664404))) (node (node (lf 103364831715482) (lf 62129454227529) (lf 1117024657037197418) (lf 103364831715482)) (node (lf 12819226795) (lf 8121139288) (lf 12819226795) (lf 12819226795)) (node (lf 869298094524989600) (lf 116553870278680) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66526426882073) (lf 1117004865827602490) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 15033704604) (lf 62129856929895) (lf 16443179112) (lf 15033704604)) (node (lf 1466419) (lf 3293443) (lf 1466419) (lf 1466419)) (node (lf 57730333745223) (lf 7822194192156302082076) (lf 57730333745223) (lf 57730333745223)) (node (lf 1126021967331868874) (lf 1116998268757917760) (lf 1126021967331868874) (lf 1126021967331868874)))) (node (node (node (lf 81605370723245044590002182) (lf 7181492323) (lf 1117019159478976584) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 811059) (lf 130849265844236) (lf 90068884478223274941366282)) (node (lf 16711688377) (lf 3350935) (lf 16711688377) (lf 16711688377)) (node (lf 14966972615) (lf 918828887755554860) (lf 14966972615) (lf 14966972615))) (node (node (lf 50031738724379) (lf 1108016365720846534) (lf 1117024657037197398) (lf 50031738724379)) (node (lf 129754989985965) (lf 2007269) (lf 1071957877793341482) (lf 129754989985965)) (node (lf 12953575599) (lf 918828887084204056) (lf 12953575599) (lf 12953575599)) (node (lf 48934106488855) (lf 1008905279020646452) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 2214846487) (lf 13282160193960349040712) (lf 134701985955852) (lf 2214846487)) (node (lf 16040583343) (lf 2056381) (lf 16040583343) (lf 16040583343)) (node (lf 55531042054213) (lf 126450682888216) (lf 55531042054213) (lf 55531042054213)) (node (lf 48933972287513) (lf 1117012562409111610) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 2886000675) (lf 132507192058031) (lf 1103512763877933126) (lf 2886000675)) (node (lf 1482931) (lf 3162383) (lf 1482931) (lf 1482931)) (node (lf 58829979623499) (lf 1116978477548388380) (lf 58829979623499) (lf 58829979623499)) (node (lf 1826911) (lf 9150620994035402981440) (lf 1826911) (lf 1826911)))) (node (node (node (lf 3288473613) (lf 57181383442500) (lf 9150593979034708475980) (lf 3288473613)) (node (lf 1425579) (lf 2007267) (lf 118759604551700) (lf 1425579)) (node (lf 34088820293658) (lf 3309929) (lf 34088820293658) (lf 34088820293658)) (node (lf 16175079629) (lf 1116987273641639980) (lf 16175079629) (lf 16175079629))) (node (node (lf 1278107) (lf 1108016365720617126) (lf 9150666044325327929434) (lf 1278107)) (node (lf 4228259887) (lf 8121147479) (lf 118759604551748) (lf 4228259887)) (node (lf 4362584112) (lf 98961818288152) (lf 4362584112) (lf 4362584112)) (node (lf 48934106603593) (lf 9150566944242804670516) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 35736342749213) (lf 58830449360938) (lf 16442523668) (lf 35736342749213)) (node (lf 11215908654132681342992) (lf 137455329968316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 56630687883331) (lf 1117009263874179096) (lf 56630687883331) (lf 56630687883331)) (node (lf 66526963769369) (lf 136347495776314) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 10847144907794593103878) (lf 1080995317645164718) (lf 87963077869580) (lf 10847144907794593103878)) (node (lf 3557064724) (lf 3277083) (lf 3557064724) (lf 3557064724)) (node (lf 42336164282380) (lf 9150503880653881835548) (lf 42336164282380) (lf 42336164282380)) (node (lf 6376054863) (lf 1117009263874179144) (lf 6376054863) (lf 6376054863))))))
set_option maxRecDepth 524288 in
private def p11038 : Prog := (q (q (ReplayFast.packedGroup 6 0xe8c0e9833c8223077c0ec839a8203023c17a4055824a0444080403b82a608aa012c02500aa00ea0e5c20d03950a8e15882a30215024e0938502800b024c002435d8a36050a1a8c0f1005203f2086c4b9095a126408684b083ab04c417241c18592021428e41bf837e07040ea835d03c20ff20eac1d903aa0d42160c2bd058114f6164823c813f09dc04f453b895e126c05384b48a73028c17a411f8262047a29bc4ad093202a425c4535812213b2075c0eb016d10960eb838e85830b0c16043c7826205020d0c1a105210d4e1ec81fb07a9071e0e38352869f0fac09883d083af0eb404883c6834306440d041cb831e0682083c2b3020d0476098811c838704c427c41c18382072c0e7834e837f10940df81d703861022212c42506be07341ff41bf86b606fc1b1452f858614ba160c2c1086514ce122844c8a630eac03d83c8851309c4144452f83fa0eea208c21704b5034e06b80d304750a262088289014614aa296c1f705cd013e01a804e86170c2c12d42a782ee008a131c263054d0a6614c81ec8a57085412d452980f603ea293c0db0511100601680fc877709c4171419581b609c41454179832a05e21b0c261044d0d0e10b826f04b5076e1dd83ed0685071e0ef81c703b60d421a9c353039e0784200435386a6072c1b04207838a081a292c1fb038a0812223c1fb088d148e1648085043208e2290c2bf03960b3a28fc1fd088d147611e823902cf06640b3426784ce135a149c27104b20a4c17241bd837a097a0dac2190369146e05480fe8a270b04139851283d7069c0f54519857e0b3228bc267036507e60fe81f90855145614e829f046d0bb617683188a2707ec171451181da0522282c119078d0dc6136850480470564011817f014e0dc20d7c02f00b7016c0d741eb83fa07aa287c2c303fa0b9a286c1150209142e02e814085330a6407d450981d202da283c271050d1416042823a8a07039c05b450180ce081a27fc13107b513f6098832889f70a5c07e44f984e61382190c02f01f9016e14c80fc807b016c01e40bf84860c82006c021017d002e005800d09d906b601681ac888f0b0c171416582a2059202cc0a300b10dc60ac831c86df07f4267424d849e0924129844684830904127824d082d0c7e209831f081d0db61b6837102b20dba13dc1a903e108fe096823e84f309e400c827a89ef036c0a144f5855e025a279c26109ad030e033820a80ef030c03b44f18152038211fc26505bd08ee11f82a304750b1e14c82950371089603d82248233046416344e9825a014a064c073019201fa01ec1e90079139e01a817503e5137610a821e89af08640d944cb84e2138a252c02b0359105603d83028823085411041ad834a070c0d643e381e2047a184c1270611011624f84a5008a1262192c09102390c86128824d08290c7e123824b0486104218ec21504450c5e06d813e8627033c00d409580ea029c04a42ad8176037c15680948623062c1178162861b004c0c0430b85260b8a065c0cb029d0c26073814e858f0b1c26e42fd84e20b92055c07b01550bce0d48096820703b414840f781ee040a0a5c06b0295097e0fd820480970af41674047805e012a011c21504bd0056001801d002a008c17e82f2802b011c00a418384d6060a182c2b905bd032e06584ee832f065c0b342f581e20472153c2b505bd02ce05e8231050a135c03f40af81660b74057407d801a028c03a807c821b02f4071c01f0152038a082c105054e0432019c081060a058a002c005006501f605d807c81c7002417a40c580120c4201cc0c5007102fe05f80e285ff0f8c265402380ae008a01dc00b007500f6005803c82cb001c0b24163800e058a00ac00900290206002808085df0c5c19042ed863a0c7a000c2ef000108ae17680008453001427341038576040a0f8c2d303e107ce16981f283eb0b4c0fa41ef85a607ba113c2b7045506d615b822683670adc11441b1857206d208dc2b90361025e15c81b280fb0c2404b4059817e008409e80de8073003402c811b00fa00e2156c31306150266107806e80fb026418682fe806701f404884e880630c9415682a10112043a011c023006600c217cc0d503220be2188c0a9003e0c4203fc00500fd0bee068809e802f0bec00b44cf834e133a277c18f0035139e061807c85f3021414040e3827a038a175c001002e0be4175430f863a0c3a18dc317063502560068094864704c409f430d86460c32066c0cd013d139627284e689ab03c407e43098612135406f44ed81e2048a194c2c303f60b9a192c2ad05420422181c0f101f50bde192830281c30bdc070432780d6053a03bc00500ed0c16182831d063101de03b807e85eb005406f82f506270ca418942fd864e0bf2275c32305fd13a618080de89cf0b5c16a80b685f30ca417c44e58196051c09c42f185e20c12271c21504b101f603b807c8623037c17bc01706220c9c17b44e185820b9226fc2bd05990b4606b813882030aec0804117858e0ad408b82d0820303dc08044dd856a0b4226dc0670281026e067809a89b3033404e41ab834a06aa26bc0e106030c0426ac3270621064e0c981668347063c0d144d3831a059a268c12d05bd133e0bb81ea899b05dc12e43ed857e0f960e782ce851b036c14643e387c6071c0e583e487c70f8c0ed83ec89970fbc1f981c507cd) (q (ReplayFast.packedGroup 6 0xe00181150119000e08a8309026e04ec26c80870396003424d84a9096a01bc25d84a3095e02ec0018057018900fe0318147003a01ac08b8115007e08440d881bf029214dc25f8045033e03441b640638172018c08b8115020a01c404180870236006c03981bf0322040c0a44063822e018c08a814d03c6021c063809680df06140b4827f0982062c26340638422007608b811503ca052c00e80410252018c0378149010a014c08a813b028e0432037c041022a04ec07684b9093212b406880e3013602ec2594063822a02e42888148803b045c0a581e5022a04ec24c814f026e01bc253801d021608b404284b100c6028407384b9017a0202031c115013a12cc25684c3014e012c031410b83ca052c037814901da042a0a7c1150296079405c814901da082a085c10b031a053a105c06f02990496092850e83670abc0d941d3811e0d0a065c1190582032c04c82e303ee0a1c0e9843307ba112c0fe82430875074e12483cd07361062065c395074e0924065419989e603b40e981910502020c04640e58432148c042853d03320834072827c806700cc12c41d98416076410241a186e600a419e414f81da0682031c3a3067a018c1b9410b85ba053a06fc2b30215020604080de809f013c1f14019803204e2125c39f002610720eec41904ea105a0e3c44103f610d20a5c14b038e07720c7c18f0425077612581dd038a0d8a125c365039a10aa06ac09901a903ae06b80eb09a9091e02584de84670afc11940d584f2131201dc2c301a9003e007803a803f099418240098012007a119c04b0599077e1358304822700d429a404b83be044c129824700960fb420241df8226094c123804b06ad044e0898233049a092c0ef424d8466044c02583ed0861044e025823306ce092c1ac40f7822603da121c0910a6a139c12e404b836a012a0c4c11501ce0622119c361009708cc02582cb0486092c0db4243881e1484216423384a2090c02582bd080a0f941ab423185ba0a42114c1970475072e0ce801a80970b2c02581bb037e072c08d4037834e07f401b422181b60c8a02cc06b00b20ce2107c303079901361ae804c83db106c1ac81df87da101a0e7c4d5076102d609680b483970abc0e041b788260d541f68402834701840a1419b806a023c276415180f601f205ac26b0169052e0a8814a831b066c00d418982520c9a0c1c2690665059e09680b082cb04b413580b682c70f8412783cc82130dac1f0810907f505460e3840d03920d6a0a5c1c706c610240ee842a825704b40a58381070604ac1ba81ad0669052e096814b012e06a41bf838507060dbc1c5414b8296067c0968377024e0dec1c1838d02620b0c17e838a829704b4093837b070e0ddc27e838282930034261402b82920b240158029076905261af8335005e0d1209ec0f10801042603083c681d7010c1e340d782620f8a06ac1a703fa06e2012c04300490346132812701d5007e00f84f0819f099419940cb84e60a1a064c0c90a09016609480cb00b100de01b81ec81930ee415f82cf039e0d0205fc11500b102e6042850c816704c428740af84d2049c07380b0815b12dc24e80a50979026604c844d04ea113a04cc27104e6112a03fc013015901f619d822080ef049c13282ac801b0034126807704a2092c2224077849a112410d824d0a6501d61c68029079101ce16e814880e30a94159810880b304a40a5403382ea060a006c31f017e090420d400585da001424b8059031a006c2408071092a0a1405c80af006611fc118807300fe02cc17b80a3062a121400680cf0915001602c818d003602bc06c803308fe035406880d709061214245813d090201f4002807480b300cc23f848f0192026424b81910036035406880d709061214245807705ee0c5402c84808133123c24a82850131032624a8233045e120c17c849680e301c424140af804200cc23f4099891a054412b4033806601c60448488806702640198167091d00ce019849100e2124c246809909061254119816d02a206240b1831905e201dc17d8484806702642418495091a05c40c880af091e054406484850626034424584ef0926062401940c989061254057848f046612340b8847d04520c1c18d81b702c902be0b38099892a120c24b848d034602bc2488171013102be24b81a3092a120c1188481015e032418382ef0422095416581e48347125414282ec8133120405781de80e31144107809900e204a40e581a304c60792176c4870116122212bc22f091a02bc0b6831105da095a040c3010101049627f83f482230444092446788ce08c4119847688cf11a4117846689570184255404980c20122049c269012507860f0804a89a3024429543fd84d613421cdc21704de0e66048825a815f120410e848c813f03a413280af013e0a421cbc4f50a2d0de61278286804f03d401380fc86970ad415c81e286770a5c07d433980d6084a19bc2d905210b261c0802d06e9043e164810e86670ae426841b384d206ca158c0f301f90ab615c826185a60b7a083c26909ad031e1528106806708cc0638032845706340b4420d810a023203ac07501460ab203ec487090201f424241df8462032418382ef04ad07660fd81d900d2019c19941d98696018c1bc41d384c2040a0e8c39900960e5c08c8399039e0cda088c1110676074419c4125873a) (ReplayFast.packedGroup 6 0xeba0cdc2470759066612383b4831b091c1fc4189848e0e720bbc247075505c612383a282d3091c1c94157848e0ea20aac2470885053612383de8297091c1e74147848e0e420a2c24707c104ee12383d0826f091c1964129848e0dea092c24706ed0476123839e820b091c1c740d5848e0dd205fc247070501ce123838080ab091c03980550312110421a81c7040a072406a4055848e0e2c1ef8055020901ce12380f701920ea4039800300f60662039c24706c2113c05f812f09f201ca05fc125017e0472092c247086a11041b0844f0a2601ce0638072823b091c1c583df01ee04160b480c881cf091400a40cf8026017600a81550301013e12383df089e0c5c0a083a900ba04b402740cd848e0eac13883a8814b02940a440c18352015a058c2f300ad009601280ce813307bc02b408d84f6015a026c0c101c1009616a812901ce02c40668099011a051401840038006018c1fa402180c20132001c003020a015a00bc5250029000e21783db0586000c1fa813105ce08040ff800307ea04c416180f707860cc40a0813f05ca0084060801709d60f8c07b83c303ce009426a41078a720c0a082c13b03ce0492081c247085102de02b82d3016d03b608c80df848e0fba002c00504c1032e002823e816f00141fe40af800a0b7a051c32301460472052c2710191021e124801480d704c403740578232091c00a806b00ae10e4043843e80d701ac052812d04ca1422054c14d002902961d083d701ee0efc02b8102811f01ec02d407782aa005202bc43d00ae0d8421f405780ae041c03983d700ee070c1f8405787420f5c1b0843f00ae10f2045c24f002901ae035824702320352044c157002901ae0358014810f10f4127850680d704640f0806b010e00a426a83d6810f03dc08c81e1077d01ae08c81e10709012e1038014800b01ac0438005056e0a7c14e82b500960224006404b810e00540258005053e0a74238816b08ea08ac044c0890471021e00a804b08da05c4237406b800a021a025c34b09a611e4002847b08e61454117818c800b091c02582db056a0ae416c82bb016e001408282fb00d5001616c804b05b602dc15b82b50196116422d845d000a087405483a4810f012c19b406b8096029422b845301461152025c0870116134c14e829f047a0adc15a846f001a012c039828f08cd016612380d4808b0f8413883de807f04c408040158232091c0768015026e00fc0cd8394807f01641be812d00b20df402283e7079a00fc056405982d20f32022c3cd00aa0ec4022837d00b200a40e740578736052a022c419008a015c035814680ef041c05781d300e501ae02a83b1079a01ac20c807701320e5203bc0f101be0c92022c177072a01dc022812b011d01161e6840b006e01120bbc0f7079a05dc1d88415026d01de0768077072a005409b819b80f6083a00ac21b01f2005203bc0ed00ee04b4047c41904ca03a404f80b100e60774047841080ef0df41e680f106420ffc075807707cd066618183de83230f6c03d83ac831b04640b24185848e04641f5417784360052005c00b05d5005e00580168003002c00040e1801603820b4c4d500520352052c0a5014e02a423540a588c602942324167871a09c41c5414b836a01ca06ac0d500c60d3206ac14b02ce0cf409880f701aa03c4192836882cf03dc06a8167026203dc05c80d482cf03ac19a400b848e046407b832b00160cba0b2c24700e5005600a83b0824f06841c74125885e049421c406d85ba0b5c199812700d9053e07b814880a7082402e8052817b02f40a0414d82aa016e19d8222805b00b402d404387c6010c26a414b869208cc1a34101827e036408080b080b3046402c835a8293076c1e4410982120e3200ac1370232052400a80598096016200ac361079a052c1be8057002a135c03981c309f2037c1f34015879a03c407c8269072a106400a803f0649052e26a802906b505261b08057048e10640a3c271081a111c0224137823206da08bc3b7046604641e04115822a012c28c83d2822b04641ec410d82620fea085c24b0705041619e838f005a0e72081c0f10a5210e2026c0290099035606a804b0a320cfa076c0f70761039613a80c881c70e440988392806709c401940df825e02fa06ac119068902d61c1815d06f9014609680510169034608c842700960b3415f84228197118422f82de8067085401940c7822a0392028c19b00a100ae098802a818b13a40968269056e0b7c2728030817b0b84104407380e60f7205dc177052501be09f82f501b2023c037409b8a1613a2039c0730606018c1fb813105ea02ec051809b074d02ee031832307ed026e03183f70262026c05cc12d015b0f1c02e804e813b0c8c06c816481370e2403180eb07ed026608a830881070b04172408189f6096a039c0f7078901c607b80c880df09940b3406381ee005202cc2cd057e011202bc11903d9011608c8247081100fe1f38131079900ae138829305d207a406b4015848e0454001803f002a011408b809703c606fc02c802b093d011608b811503ca052c0cc8117022a039406a403f8006021c042809309b204540498117048e0d8413c8099015a0e3c06583aa803b091c04c4015854a037a001c1150006021415181c08007018c00e8117022a00fc184800301da0034254849b0136128429d80150945))) (q (q (ReplayFast.packedGroup 6 0x20c0a8811d002e05c2048c06301ee05cc0d0408381ee018c06a81a10186067c08b40818346016203cc027001e000c03c817702a2053a03cc0270a0e013a029c0690005009e0078003011605bc0b6802701ee07ea013c19f01ee018c07181d90431003e0018063001e039c045809f0211002e03e80790106009c005400f80a60594007804f013e141c0a24073800214b4046400f80c603dc002800f00e30324094400f8262003c095815b00a60594000807100b201b4255400f81ee003c002407180c6034c09c405382ba02d40f4820d00c603ac076405183ca0302023c0170216060201fc1ed002e055201ec1cf01a2016a017c1cb002e0702016c2fd009d008e0ff83028003018c000401d82ca0074270400180460004029402b825600fa007c26b020100060388051004600b40388001005a03dc0d44001809e00ac138802f01fe01cc0988133026e0c840d780270562020414b825902a6003c00084eb061e025414a8047007a0b8a041c0dd00ca050a039c2e5052a0c82015c04f024a059c09880d700560a4c174803502ea041a038c13b01ee0614016807301d60662028c02d0252088c076402d81ee013c048807100a200b40e7814b03a201ae0968057826202b2016c06b00ae000c038815900b200b4002820880d702440388199027606240fc80b880af01ac048807100a2020c0e7814b03a200ac06b80350366015a041c271010604c414982e501760ba40ba829503ee082c08f40838106051a048c18503ba03dc09e81a0810709a4113407180e201440e3806b03ba013c1388091099a096c12e830b052e05d40fb820b024501c6027819500d5014607b80a300e201440024071809e028c0358083017a031410a8070818b028c0358271073102f6090804e8107013c01180e3019a020c051818901ee04140788267023a000c0d282c3042a0a6a051c1dd004601ac051814701b6011414540a3818a000c03580898066013a035c02300a7053c0118103027a0512011c0f702f2008c035811700a6066a035c179004602f4035808901e20c0c08880a30311044618180f1029a06ac0518110829b028c08e40bd804604ec0de811480d70224108802302f204ec0fc806b0179008e0bc80f7004606640a68189027601ac10f414d804603dc0cc836100060224047402382f2022407b814d033604c4011819f039d008e0028361004607dc0c84223894a01620bcc0f7034206140a6c211011303dc04481a1030a05e4076408981ee0534044813b033201ac0c4813b06c2084a0b8c19f02e106f60de81e8829b022411180f7031201cc0a68198844703dc00280890276087e0758072835b04ac080408986c20222033c067022904f609e805882f306b402c406780ce049206cc03503ee023202bc0d902f2015a10dc0f70009015602a814083af01ec0b8410783ee041a072c04f020a075c072852a8433000c08b84150229084e20a800282430e6c0b24023800a04141b082130006066c02781d7054e008c09081750415064608282e7052a0644027421382e6018c0d04211805a0162107c0ed03da0c5c08e418f831e084a106c0f703c1063e0c781e6821b143c08e409b828a043404d81d2841700d408340898112000a104c189020a04f40a34207899e013a0bec52f009d046e08d817d01a10646001821504460c940c84203863a013a08dc05b039e041418680d48183030408d41fb809e07fc18e40e782ca039c00141f580ee087a0f9c1cf02a207420f8c1fb038a1402052c0a50209031e1b0819f0006033c0e740a5814a031a04cc0c1013105ce098819a802b05cc00a416f82de00520b6c16d002905ae0b58014839b073400a415d82ba00520e2c1c50029079e0f3820280af07c402b410783e6015a06cc1f500ad024e1698056800b024c0a480630342066c098820704da09940838057000a04fc06c8230820f018c08381a0840f018c0d0819b02620b9416181e081270a0c0498003014a0de400a41c9822e078402c81c904bd075626b81648127024c0d080c50353035402c8061078e066a083c1310a1e0782063c201009e06a40cd804f03aa068410080c7020d07560ea8131052a0c920d4c0a5082205920c6c26702c9055e00a8397049e000a0a6c02100b1003600e8279001a132201fc03f0249041e295800281bf04ac00f40d1839e01ec0e840bd81a2061426d807280d31374027405389fa0782012c265004a037c096805300d2045c27e819a80d30094096826501be014c01f8115088e02f4034805880a7076c0fd805281bf04b40f080df007e07a2064c35100b101560308058809f03dc02a804f031a06a406480eb0299013e0278157029a01540c68131027e03dc08380c880e3099c001404f80e201540c6814d026201bc0274003848e000a022c247008906461238190840b091c1a94127848e049a0b3c24702cd0436123810c8217091c08540e3848e038a05ac24701690806123842483ff091c2984109848e04220b1c24702c504ae123812a80eb091c03a41f9848e0d3a0ebc24703ad07be12381f883db091c21b41e9848e0f520f1c2470855078612383bc83bb091c1e541db848e0fca0e9c24707f5073e12383b28397091c20e41c7848e0fa20e1c24708410706123841e837f091c1bf41b7848e0e1a0dac247071906c612383728353091c1c541a1848e) (ReplayFast.packedGroup 6 0x22c0038015002e078c0aa850f01ee003c0eb8116802f0054001800d043a004400580f7002e06040f4811d03c2029c17a400b81ee0044001800d0116001c0058005002e00fc03781e8802b000c00680e70116001c00f8015013e00fa00fc011000e002c0db81e3058603dc173811701d6081200dc003003301dc1014011801600440038131002e045200ac00300ee002402340138012000c0e780d10605003e04980ca801b001c0048003008600ba003c001000e003c0978091001a00c406f80150192004a00ac007001a03a4000800f025e00c40ce801f01ce08c413b801a80270024001804f042a07d40a5400d801e0244001806301c600240058131001a052a007c0f70006000400781e1000a143c027820101ca14ac0b2826d010a08ec11481930131003e0098007001e00240018015039601dc0058003011e01bc08e40158002004c005802b006a035a009c00100f207a2007c0f7000e002c009800f00aa0492009c0d5000a031c082400f800e002c00480eb002609940d6400d80ee023a003c0f7001a001c0058003020a0524045828c800f00340058009001e001c0e882210385001e0018023000601dc0058059000e022c146811d039a0052007c0090006051c0a5816300ee0892006c009000e000c002800d00b2003c0f4814b02c6073403b8014801f0014035800a801b002c016800b0012000c075814b02c6010a005c06300b2000c00481c701da001c03b81cd002a000c031800b0116039c04f81d28017000c031816903ba03dc20a81a080130024007800b002200340294011826207a2006c00b001e003409881f10229002e006800b03de001c03180ed05fe069c16181b8801f002407b800f0016003401381410022019c05980be801f00340048063022e03540d081f103c1002e006802500c60024006800b022a08140ee81e900ce012a005c063001a003c098800a801f018c004800d001e0b0c07680bf09b6078a007c00f00e500460a0803900cd003600880190019004610d80108033067c0048021004e00b40be80eb03d10036008800101ee0014006819f0012000c04c804f02ea138c02280c902cd00360008019001a0302013c06301da04a401b81dc801b0064006818e8043018c0844019803207dc0088007000206ec02c80f703be0014095802909aa03f416381e88033024c01880630032079a006c19f00c6001c0cb802105420aa401882d1046e0032010c011000201b40ef401181ee00240318001000e016400881b1020a05a408e8127039a03f402482c700760362008c01100b20024001807b033e054407f808b00e900460318059001203540d08105018e0082004c011004e00cc07b80088067004410d40278022009607b81c88023018c013801101f20004001804f007a0094019809a807b000c0038001007a07a408a81c50076014201ec131007a1054086403d80a20002013c03d004e0004109804f033e05dc0ab8506807b009c0a3819f0022000c0a28163008a149a013c0270006067c01e4027813a0046003806301da009c02c81cd0021009e03181dd01e2000c2948168802300ec05b400b81da076c17f825e800f0134008802700c6001c001800b01da071c02082070125010603180010082037c0e9808b008701dc034400b8086001c013812d00ae002a026c007004e04b4135804d055602ba026c097000100460138007000207dc021806300160104001804d03fa024c04c80df02ea00440e984cb009d00460988010809b04b4031805701d9010e0f4804302ba0592021c0270006010c0a5804f00ee027c0b184dc8087000c013809f007b02240a240278006002c013807b00fa05b402d402b85860b9c0fb81fd0119009e031800b0002038c0a3811d00230b0c17381f703fa0234007c03507c5002e00580f7000a0412005c0f703c2000c0cd815b02ba0594027837109a100260cf80a4800f03dc0048063000a001c09480c903b9001e0048005001609940158009000a0324004800b001e000c0a5800103d20284003851f0161001e14181e9004e04d4099818b000e004402e40078506001c0708080804f0b0c003813f02820b9402f806503160132005c009004e03dc002802d019205140f482c300160114172400b800604bc09981350016021402c802901fa03bc087403980860502016c0bf036a049416181310059009e031812903ba032410d4009801e000c0318001004e002401c803d01da04a40e981c701ee06840a8807b016201fc142851e807b03dc01e80538262049201ec0590043018427b8021029100e603180e3004d002e0038165048205840af800a8013009c0078063000600e40b48133026a03dc03181b103a205a41418105015201dc04081d1000e060408d8187001100e6013800f0006000401e80bf037e03dc06a807b016203ec04781eb03fa0dbc07a80f302f60a6401c80aa807b003c0018053010603dc01e4083801e000c07b816d03e5014e0678002804f003c009c02700c6000c000805301da04a40e382c30a1e004c17381f700ee02640ba817e80a7000402a8079017d009e031816900aa06c2007c0030002003c01380530106013c04a807903d9025604582888107047416180cd05c9014e0138053000201e628780b080a7018c07680bf09b6067c0f14027804e01e40b5805280f301e4013800f0006)) (q (ReplayFast.packedGroup 3 0x9a40058145008a0a1c04381d48017001c001836104d204c426b801c8013000400180070126060a003c0f70006018c00380ed0016071c00681d30012013c1338165058a05741378217046900361b080028017000c1b0804f000e018c0b481d3000203b416181a107760dbc0fb808d02260772003c001000e02c2004c003010e0632003c003000e07a416181fd05c60d84022400780c6000c09880b306c2083a001c0110012000c00383290395001e006801a8007007c00680070006045407b8303022d000e0068003001603dc00c80090026052a006c00d01ce000c0458009001e070c07b809f01a1003e001800d0022) (ReplayFast.packedGroup 1 0x11901ee000c0008397000e0014031800b03ba01c4031800b01da013c0e3836f0011002e001800706c2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11038 : (runProg 5 (evenMask 217) (s11038,get4 s11038 0) p11038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h68 h76 h79 h84 h91 h93 h100 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u72 := (R u104 (R u71 (R u68 Z367 68) 71) 104)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z189 u67 67) 68) u72 72) u76 76) u100 100)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u75 := (R (R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79) u107 107)
  have good : Claims4 f s11038 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u63 Z2420 63),(R (R Z5673 u100 100) u107 107),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z2877 u117 117) u127 127),(R (R (R Z6887 u70 70) u74 74) u82 82),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1337 u74 74),Z3498,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5019,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z2582 u54 54) u58 58) u178 178),Z5750,(R u7 Z342 7)⟩,⟨Z1076,(R u121 Z2954 121),(R (R (R Z7135 u28 28) u74 74) u116 116),Z1076⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z3800,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z5290,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩⟩,⟨⟨Z652,Z2667,(R Z5848 u117 117),Z652⟩,⟨(R u7 Z1139 7),(R u63 (R u57 Z3029 57) 63),(R (R Z7752 u28 28) u116 116),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z4795 u76 76) u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2245,Z5401,Z2245,Z2245⟩⟩,⟨⟨Z770,(R u126 Z2809 126),(R (R Z6164 u74 74) u116 116),Z770⟩,⟨(R Z1205 u20 20),(R u63 Z3231 63),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1782,(R (R Z4869 u76 76) u107 107),Z1782,Z1782⟩,⟨Z2262,(R Z5584 u93 93),Z2262,Z2262⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z5678 u100 100) u107 107),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z6891 u28 28) u70 70) u74 74),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u91 (R Z1390 u75 75) 91),Z3517,(R u91 (R Z1390 u75 75) 91),(R u91 (R Z1390 u75 75) 91)⟩,⟨(R u7 Z1995 7),Z5049,(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩,⟨⟨Z452,(R (R Z2611 u82 82) u98 98),Z5786,Z452⟩,⟨Z1088,(R u121 Z2958 121),(R (R Z7451 u28 28) u116 116),Z1088⟩,⟨(R u126 Z1542 126),Z3868,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2115 121),(R Z5308 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z2672,Z5860,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u7 Z1148 7),(R u121 (R u91 Z3059 91) 121),(R Z7832 u116 116),(R u7 Z1148 7)⟩,⟨(R Z1654 u128 128),(R (R Z4824 u76 76) u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2249,Z5415,Z2249,Z2249⟩⟩,⟨⟨Z777,(R u126 Z2816 126),Z6446,Z777⟩,⟨(R u84 Z1221 84),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R Z4899 u76 76) u117 117),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨Z2310,Z5606,Z2310,Z2310⟩⟩⟩,⟨⟨⟨Z262,(R u104 Z2498 104),(R Z5695 u100 100),Z262⟩,⟨Z1032,(R (R Z2926 u116 116) u128 128),(R (R Z6897 u70 70) u74 74),Z1032⟩,⟨(R u91 Z1421 91),Z3545,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5233 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩⟩,⟨⟨(R Z514 u27 27),Z2620,(R Z5808 u107 107),(R Z514 u27 27)⟩,⟨(R Z1124 u82 82),(R u121 Z2962 121),(R Z7593 u28 28),(R Z1124 u82 82)⟩,⟨(R u63 Z1557 63),Z4685,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z5361 u100 100),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩⟩,⟨⟨(R (R (R Z703 u70 70) u74 74) u110 110),Z2680,(R (R Z6032 u70 70) u74 74),(R (R (R Z703 u70 70) u74 74) u110 110)⟩,⟨(R u71 Z1171 71),(R (R Z3119 u116 116) u128 128),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2254,(R Z5549 u93 93),Z2254,Z2254⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R u63 Z2827 63),(R (R Z6622 u98 98) u116 116),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u57 Z1242 57),Z3326,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1832,Z4931,Z1832,Z1832⟩,⟨(R Z2344 u110 110),Z5630,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩⟩,⟨⟨⟨(R u71 Z332 71),(R u121 Z2535 121),(R (R Z5703 u100 100) u117 117),(R u71 Z332 71)⟩,⟨Z1049,(R u57 Z2947 57),(R (R Z6997 u28 28) u70 70),Z1049⟩,⟨(R u91 (R u84 Z1429 84) 91),Z3649,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u71 Z2022 71),Z5266,(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩,⟨⟨Z620,(R Z2661 u116 116),Z5826,Z620⟩,⟨Z1129,(R u126 (R u121 Z2997 121) 126),(R Z7693 u28 28),Z1129⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z4774 u76 76),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2210 u171 171),(R (R Z5386 u107 107) u117 117),(R Z2210 u171 171),(R Z2210 u171 171)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6114 u74 74) u82 82),(R u7 Z719 7)⟩,⟨Z1182,(R u126 Z3204 126),Z1182,Z1182⟩,⟨Z1729,(R (R Z4846 u76 76) u100 100),Z1729,Z1729⟩,⟨Z2258,(R Z5570 u93 93),Z2258,Z2258⟩⟩,⟨⟨Z873,(R (R Z2872 u117 117) u127 127),(R Z6694 u116 116),Z873⟩,⟨Z1288,Z3384,Z1288,Z1288⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z4982 u107 107),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u63 Z2404 63),(R Z5648 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R Z5674 u100 100) u107 107),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 (R u84 Z948 84) 91),Z2878,(R (R Z6888 u70 70) u74 74),(R u91 (R u84 Z948 84) 91)⟩,⟨(R (R Z1338 u74 74) u82 82),Z3501,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u110 110),(R Z5027 u107 107),(R (R (R Z1975 u70 70) u98 98) u110 110),(R (R (R Z1975 u70 70) u98 98) u110 110)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5754 u107 107),(R u1 Z389 1)⟩,⟨Z1077,(R u121 Z2955 121),(R (R (R Z7255 u28 28) u75 75) u116 116),Z1077⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z3823,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z5296,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩⟩,⟨⟨Z653,Z2668,Z5850,Z653⟩,⟨(R u7 Z1141 7),(R u63 (R u57 Z3030 57) 63),(R (R Z7764 u28 28) u116 116),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z4796 u76 76),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2246,Z5406,Z2246,Z2246⟩⟩,⟨⟨Z771,(R u126 Z2812 126),(R Z6354 u82 82),Z771⟩,⟨(R Z1207 u20 20),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1788,(R (R Z4874 u76 76) u107 107),Z1788,Z1788⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5589 u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z5685 u100 100),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z6892 u70 70) u74 74),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R u91 (R Z1391 u75 75) 91),Z3519,(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨(R u7 Z1996 7),(R Z5052 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩,⟨⟨Z453,(R (R (R Z2612 u82 82) u98 98) u116 116),(R Z5800 u107 107),Z453⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u121 Z2959 121),(R Z7459 u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u126 Z1544 126),Z4307,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5310,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z2674,(R Z5864 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u71 Z1163 71),Z3071,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1655 u128 128),(R (R Z4829 u76 76) u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2250,(R Z5519 u93 93),Z2250,Z2250⟩⟩,⟨⟨Z800,(R u126 Z2818 126),Z6450,Z800⟩,⟨Z1223,Z3319,Z1223,Z1223⟩,⟨Z1820,(R Z4901 u76 76),Z1820,Z1820⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5615,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z2503 u110 110) u128 128),(R Z5696 u100 100),Z267⟩,⟨Z1038,(R u57 Z2939 57),(R (R Z6898 u70 70) u74 74),Z1038⟩,⟨(R u91 (R u84 Z1422 84) 91),Z3546,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u71 Z2016 71),Z5245,(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨Z547,Z2623,(R Z5809 u107 107),Z547⟩,⟨(R (R Z1125 u70 70) u82 82),(R u121 Z2963 121),(R Z7648 u28 28),(R (R Z1125 u70 70) u82 82)⟩,⟨(R u63 Z1562 63),(R (R Z4742 u76 76) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u110 110),Z5371,(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R (R Z2187 u74 74) u98 98) u110 110)⟩⟩,⟨⟨(R (R (R Z704 u70 70) u74 74) u110 110),Z2683,(R (R Z6046 u70 70) u82 82),(R (R (R Z704 u70 70) u74 74) u110 110)⟩,⟨(R u71 Z1172 71),(R u126 (R u121 Z3156 121) 126),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u1 Z1666 1),(R (R Z4842 u76 76) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2255,(R (R Z5552 u93 93) u107 107),Z2255,Z2255⟩⟩,⟨⟨(R u1 Z814 1),(R u63 Z2830 63),Z6638,(R u1 Z814 1)⟩,⟨(R u57 Z1244 57),Z3372,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z1839 u40 40) u164 164),Z4935,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨(R Z2345 u110 110),Z5636,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u79 79),Z2560,(R Z5705 u100 100),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u79 79)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z6999 u28 28) u70 70) u116 116),(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨Z1461,Z3651,Z1461,Z1461⟩,⟨(R u104 Z2059 104),Z5270,(R u104 Z2059 104),(R u104 Z2059 104)⟩⟩,⟨⟨Z621,(R Z2662 u116 116),Z5830,Z621⟩,⟨(R u7 Z1132 7),(R u126 (R u121 Z2998 121) 126),(R (R Z7695 u28 28) u116 116),(R u7 Z1132 7)⟩,⟨Z1606,(R Z4777 u76 76),Z1606,Z1606⟩,⟨Z2242,(R Z5387 u107 107),Z2242,Z2242⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6126 u74 74),(R u7 Z720 7)⟩,⟨Z1197,(R u126 Z3206 126),Z1197,Z1197⟩,⟨Z1765,(R (R Z4847 u76 76) u100 100),Z1765,Z1765⟩,⟨Z2259,(R Z5575 u93 93),Z2259,Z2259⟩⟩,⟨⟨Z882,(R (R Z2873 u117 117) u127 127),Z6698,Z882⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3386,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1931,Z4989,Z1931,Z1931⟩,⟨(R u63 Z2407 63),Z5650,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z5675 u100 100) u107 107),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 (R u84 Z952 84) 91),Z2885,(R (R Z6889 u70 70) u74 74),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u91 (R Z1388 u75 75) 91),Z3505,(R u91 (R Z1388 u75 75) 91),(R u91 (R Z1388 u75 75) 91)⟩,⟨Z1977,Z5034,Z1977,Z1977⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5759 u107 107),(R u1 Z392 1)⟩,⟨Z1079,(R u121 Z2956 121),(R Z7358 u28 28),Z1079⟩,⟨(R u126 Z1539 126),Z3854,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2086 57),Z5301,(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨Z657,Z2669,Z5854,Z657⟩,⟨(R u7 Z1143 7),(R u57 Z3032 57),(R Z7765 u28 28),(R u7 Z1143 7)⟩,⟨Z1638,(R Z4797 u76 76),Z1638,Z1638⟩,⟨Z2247,Z5410,Z2247,Z2247⟩⟩,⟨⟨Z772,(R u126 Z2813 126),(R Z6358 u82 82),Z772⟩,⟨(R u84 Z1213 84),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1789,(R Z4887 u76 76),Z1789,Z1789⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5591 u100 100),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u104 Z2485 104),(R Z5691 u100 100),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R Z6893 u70 70) u74 74) u98 98),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R u91 (R Z1392 u75 75) 91),Z3522,(R u91 (R Z1392 u75 75) 91),(R u91 (R Z1392 u75 75) 91)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5054,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩⟩,⟨⟨Z456,Z2613,(R Z5802 u107 107),Z456⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R u121 Z2960 121),(R (R Z7527 u28 28) u82 82),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u126 Z1546 126),(R Z4413 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5338 u93 93),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z2677,Z5866,(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1657 u128 128),(R Z4836 u76 76),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2251,(R (R Z5530 u93 93) u100 100),Z2251,Z2251⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z2825,(R (R Z6538 u28 28) u98 98),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u84 Z1226 84),Z3323,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1821,Z4926,Z1821,Z1821⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5618 u107 107),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),(R u57 Z2512 57),(R Z5699 u100 100),(R Z268 u2 2)⟩,⟨Z1044,(R u57 Z2941 57),(R (R (R Z6899 u70 70) u74 74) u116 116),Z1044⟩,⟨(R u91 (R u84 Z1425 84) 91),Z3547,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u71 Z2018 71),(R Z5256 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨Z599,(R Z2634 u179 179),(R (R Z5812 u107 107) u117 117),Z599⟩,⟨(R (R Z1127 u70 70) u82 82),(R u126 (R u121 Z2992 121) 126),(R (R Z7650 u28 28) u116 116),(R (R Z1127 u70 70) u82 82)⟩,⟨(R u63 Z1563 63),(R Z4749 u76 76),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),Z5380,(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩⟩,⟨⟨(R u7 Z707 7),(R Z2688 u20 20),(R Z6054 u70 70),(R u7 Z707 7)⟩,⟨(R u71 Z1174 71),(R u126 Z3197 126),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1724,(R (R Z4843 u76 76) u100 100),Z1724,Z1724⟩,⟨Z2256,(R (R Z5557 u93 93) u107 107),Z2256,Z2256⟩⟩,⟨⟨(R u1 Z817 1),(R u63 Z2836 63),(R Z6646 u116 116),(R u1 Z817 1)⟩,⟨(R u57 Z1245 57),Z3373,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1871,Z4950,Z1871,Z1871⟩,⟨(R Z2346 u110 110),Z5641,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),Z2576,(R Z5723 u107 107),(R u7 Z336 7)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R u121 Z2949 121),(R (R Z7000 u28 28) u70 70),(R (R (R Z1072 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z3756,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2064 104),Z5275,(R u104 Z2064 104),(R u104 Z2064 104)⟩⟩,⟨⟨Z625,(R Z2663 u116 116),(R Z5833 u117 117),Z625⟩,⟨(R u7 Z1135 7),(R u63 (R u57 Z3019 57) 63),(R Z7696 u28 28),(R u7 Z1135 7)⟩,⟨Z1614,(R Z4782 u76 76),Z1614,Z1614⟩,⟨Z2243,(R Z5388 u107 107),Z2243,Z2243⟩⟩,⟨⟨Z758,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z6138 u74 74) u98 98),Z758⟩,⟨Z1202,(R u126 Z3208 126),Z1202,Z1202⟩,⟨Z1773,(R (R Z4859 u76 76) u107 107),Z1773,Z1773⟩,⟨Z2260,(R Z5579 u93 93),Z2260,Z2260⟩⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z2875 u117 117) u127 127),(R (R (R Z6884 u70 70) u74 74) u75 75),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3422,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z5000 u100 100),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u63 Z2413 63),(R (R Z5663 u100 100) u107 107),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z5677 u100 100) u107 107),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z6890 u70 70) u74 74),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u91 Z1389 91),Z3506,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u7 Z1990 7),Z5040,(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩,⟨⟨Z446,(R (R (R Z2610 u82 82) u98 98) u116 116),Z5772,Z446⟩,⟨Z1082,(R u121 Z2957 121),(R Z7449 u28 28),Z1082⟩,⟨(R u126 Z1541 126),Z3866,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2095 57),Z5305,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨Z663,Z2671,Z5855,Z663⟩,⟨(R u7 Z1146 7),(R u121 (R u91 Z3048 91) 121),(R (R Z7768 u28 28) u116 116),(R u7 Z1146 7)⟩,⟨Z1640,(R (R (R Z4817 u76 76) u93 93) u107 107),Z1640,Z1640⟩,⟨Z2248,(R Z5413 u117 117),Z2248,Z2248⟩⟩,⟨⟨Z774,(R u126 Z2815 126),Z6422,Z774⟩,⟨(R u84 Z1219 84),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u107 107),(R Z4895 u76 76),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u107 107),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u107 107)⟩,⟨Z2295,(R Z5596 u100 100),Z2295,Z2295⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z2487,(R Z5693 u100 100),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R u104 Z2914 104),(R (R Z6894 u70 70) u74 74),Z1023⟩,⟨(R u91 (R Z1393 u75 75) 91),Z3524,(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5206,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩⟩,⟨⟨Z459,Z2619,(R Z5805 u107 107),Z459⟩,⟨(R (R Z1123 u70 70) u82 82),(R u121 Z2961 121),(R (R (R Z7529 u28 28) u82 82) u116 116),(R (R Z1123 u70 70) u82 82)⟩,⟨Z1553,(R Z4415 u93 93),Z1553,Z1553⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5350,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),Z2678,(R Z5869 u117 117),(R (R Z701 u74 74) u110 110)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1658 u128 128),(R (R Z4839 u76 76) u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2252,(R Z5540 u93 93),Z2252,Z2252⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z2826,(R (R Z6562 u28 28) u116 116),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1235,Z3325,Z1235,Z1235⟩,⟨Z1826,Z4927,Z1826,Z1826⟩,⟨(R Z2342 u110 110),(R Z5623 u107 107),(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R u57 Z2518 57),(R Z5700 u100 100),(R u7 Z317 7)⟩,⟨Z1046,(R u57 Z2946 57),(R (R Z6900 u70 70) u74 74),Z1046⟩,⟨(R u91 Z1427 91),Z3613,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u71 Z2021 71),(R Z5259 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩,⟨⟨Z609,(R Z2660 u116 116),(R Z5814 u107 107),Z609⟩,⟨(R (R Z1128 u70 70) u82 82),(R u126 (R u121 Z2996 121) 126),(R Z7651 u28 28),(R (R Z1128 u70 70) u82 82)⟩,⟨(R u91 Z1584 91),(R Z4773 u76 76),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2198,(R Z5383 u107 107),Z2198,Z2198⟩⟩,⟨⟨(R u7 Z710 7),(R Z2689 u20 20),(R Z6058 u70 70),(R u7 Z710 7)⟩,⟨(R u71 Z1175 71),(R u126 Z3199 126),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1726,(R (R Z4844 u76 76) u100 100),Z1726,Z1726⟩,⟨Z2257,(R Z5564 u93 93),Z2257,Z2257⟩⟩,⟨⟨(R u1 Z823 1),Z2858,Z6650,(R u1 Z823 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z3382,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1879,(R Z4977 u93 93),Z1879,Z1879⟩,⟨Z2401,Z5645,Z2401,Z2401⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z2581 u54 54) u58 58) u178 178),Z5736,(R u7 Z337 7)⟩,⟨(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),(R u121 Z2951 121),(R (R Z7133 u28 28) u74 74),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z3799,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2070 104),(R Z5283 u107 107),(R u104 Z2070 104),(R u104 Z2070 104)⟩⟩,⟨⟨(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R Z2664 u116 116),Z5835,(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R u7 Z1137 7),(R u57 Z3021 57),(R (R Z7744 u28 28) u98 98),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z4790 u76 76) u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2244,Z5395,Z2244,Z2244⟩⟩,⟨⟨Z761,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6162 u74 74) u116 116),Z761⟩,⟨(R Z1203 u20 20),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1779,(R Z4866 u76 76),Z1779,Z1779⟩,⟨Z2261,(R (R Z5582 u93 93) u117 117),Z2261,Z2261⟩⟩,⟨⟨(R Z940 u20 20),(R Z2876 u127 127),(R (R Z6886 u70 70) u74 74),(R Z940 u20 20)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3446,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5010,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u63 Z2418 63),(R Z5670 u100 100),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11038 ok11038)
