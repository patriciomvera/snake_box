import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38112 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391851) (lf 1130511270421233712) (lf 155653)) (node (lf 15503646887) (lf 1008922874964869204) (lf 1071941381092212762) (lf 15503646887)) (node (lf 58829174300739) (lf 1116992771199549494) (lf 58829174300739) (lf 58829174300739)) (node (lf 15638257893) (lf 125358687682646) (lf 15638257893) (lf 15638257893))) (node (node (lf 1206988891270258692) (lf 1105948) (lf 5682227753418909384712) (lf 1206988891270258692)) (node (lf 16040452267) (lf 112155286781980) (lf 8560226106682844512324) (lf 16040452267)) (node (lf 123709085556937) (lf 954873077803057210) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 1130494775062216712) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283269) (lf 1117004866834595916) (lf 8560081958509419560968) (lf 117110136283269)) (node (lf 2039989) (lf 1032220) (lf 2039989) (lf 2039989)) (node (lf 66526426865737) (lf 8486421113790339317824) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 1103492969312894996) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 819754098428919860) (lf 6272568606372032331796) (lf 14966579355)) (node (lf 112713432342723) (lf 7379562419573154644020) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212113) (lf 126457259802696) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 1103503965234642976) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3473785) (lf 1103496270666399806) (lf 1204363)) (node (lf 1351817) (lf 1026943870544150624) (lf 936836689329520672) (lf 1351817)) (node (lf 44535388921869) (lf 112162400469046) (lf 44535388921869) (lf 44535388921869)) (node (lf 876645) (lf 125358956118106) (lf 876645) (lf 876645))) (node (node (lf 1433739) (lf 12080734260) (lf 7674512142180183867400) (lf 1433739)) (node (lf 1466419) (lf 1116998268757737500) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 963886874261880890) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161192) (lf 1130525561388253192) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118208171548823) (lf 1008926172627337306) (lf 999873890375893000) (lf 118208171548823)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 963875881829974080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 1103478675795738646) (lf 3227927) (lf 3227927))) (node (node (lf 864779649745617040) (lf 864791194214334518) (lf 6494019607249497178132) (lf 864779649745617040)) (node (lf 8412670172896167502018) (lf 9150485879449511854132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 1008918473831350348) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 1103492970386636836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 98966248153140) (lf 1103512763743715396) (lf 4630683653)) (node (lf 783720904639398026) (lf 900814488306286620) (lf 8560145025396877279270) (lf 783720904639398026)) (node (lf 990906280989769868) (lf 981884782781349942) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407076245678) (lf 1117015860944126048) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879587985) (lf 105562444922938) (lf 6493947543058389352456) (lf 11879587985)) (node (lf 169328347856932) (lf 112158642372636) (lf 169328347856932) (lf 169328347856932)) (node (lf 1531272257522515988) (lf 1117012562409111610) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1810621) (lf 1103475376589717516) (lf 1810621) (lf 1810621))) (node (node (lf 10805780629) (lf 1117019160485757030) (lf 8191020978444014092300) (lf 10805780629)) (node (lf 35738356162593) (lf 9150548925446248644652) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701903) (lf 9150620994035402981440) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244321) (lf 1103473178505953306) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 136349643374650) (lf 720658409657204758) (lf 15235063971)) (node (lf 1646665) (lf 9150548929844295155764) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 8412679184486756958292) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342667) (lf 1130507971215212582) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 1245319) (lf 1130531063778312272) (lf 1122313)) (node (lf 103915460059277) (lf 1116991671687872540) (lf 909823887658270768) (lf 103915460059277)) (node (lf 16040730831) (lf 100064014712886) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 1032298) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 981890281211904064) (lf 7453223270889304653832) (lf 14161207443)) (node (lf 12819292327) (lf 119855223881756) (lf 12819292327) (lf 12819292327)) (node (lf 6376054807) (lf 8456585274) (lf 6376054807) (lf 6376054807)) (node (lf 3260675) (lf 1130534357749841932) (lf 3260675) (lf 3260675))) (node (node (lf 119857170497674) (lf 119856968712220) (lf 7453250294686092181516) (lf 119857170497674)) (node (lf 5033730115) (lf 7822239241346715402292) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 9150539933640156676168) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309867) (lf 1103472079396962336) (lf 3309867) (lf 3309867))) (node (node (lf 15369347237) (lf 981894680130830408) (lf 7010483408616565243930) (lf 15369347237)) (node (lf 57729796874249) (lf 126455917625396) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 1026937271729553492) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 1130500274902138922) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 1130517867491098672) (lf 548883)) (node (lf 1368229) (lf 1117009266021957716) (lf 7674593220167616217120) (lf 1368229)) (node (lf 12175328513094859710530) (lf 7822284278442500816950) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 16712016101) (lf 126458199326806) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552835717) (lf 819749699241558060) (lf 6493884492663606050824) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 475164) (lf 999910174259609674) (lf 8781505959783715651750)) (node (lf 1008921229322191048) (lf 13422362682) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800631) (lf 1130500272620437512) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230218758660702340) (lf 981901276328181844) (lf 8191210127429340741640) (lf 7822230218758660702340)) (node (lf 16711688345) (lf 819749694074175532) (lf 16711688345) (lf 16711688345)) (node (lf 12691900407449987498068) (lf 918839885556187200) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3293453) (lf 1130525562193559572) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104918) (lf 918833290231250996) (lf 6051225691885624573972) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 8265006135112823734324) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 13422805064) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 1103512761327796256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1103503967247908926) (lf 1597587)) (node (lf 1908913) (lf 1117015863091724384) (lf 7010528450110397169700) (lf 1908913)) (node (lf 44535388872717) (lf 954863183674900534) (lf 44535388872717) (lf 44535388872717)) (node (lf 827437) (lf 14630600794) (lf 827437) (lf 827437))) (node (node (lf 1695879) (lf 864791193341919286) (lf 5682272789415183171592) (lf 1695879)) (node (lf 3557187603) (lf 981894675969933340) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 1117009263874179130) (lf 14295916739) (lf 14295916739)) (node (lf 16712130793) (lf 1130534357481406472) (lf 16712130793) (lf 16712130793))) (node (node (lf 6715326495144419672198) (lf 119855828156506) (lf 5534689831825006821388) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 9150485875051465343020) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 119859653066816) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 1130514567211335702) (lf 3162395) (lf 3162395))) (node (node (lf 8265006124671624741008) (lf 1035927980054724662) (lf 792714904183635988) (lf 8265006124671624741008)) (node (lf 8412670172895966150788) (lf 112162266251316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 125358016593996) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 134701180977188) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 10201686074) (lf 134703731114058) (lf 11074084997)) (node (lf 1417261) (lf 11543085084) (lf 999890383050309670) (lf 1417261)) (node (lf 5436465227) (lf 123157516910646) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1117015861346893920) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 119856096297018) (lf 693629115311538184) (lf 1204243)) (node (lf 99517816152213) (lf 1026937269984591900) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 1117015860944044090) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640382) (lf 1103486371706159116) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269787) (lf 9329164394) (lf 6272586616372495335436) (lf 1269787)) (node (lf 12953575613) (lf 123156845821996) (lf 12953575613) (lf 12953575613)) (node (lf 69825364418639) (lf 105561572851776) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 1103486372645683226) (lf 3227941) (lf 3227941))) (node (node (lf 8338730055520019054755) (lf 954868684320047168) (lf 792716003695263766) (lf 8338730055520019054755)) (node (lf 4899512329) (lf 119858847760436) (lf 4899512329) (lf 4899512329)) (node (lf 1099005867796758692) (lf 8265123246295321624660) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342673) (lf 1130514568285077542) (lf 3342673) (lf 3342673)))) (node (node (node (lf 17717329929) (lf 98965106622492) (lf 134705744511064) (lf 17717329929)) (node (lf 103915460010125) (lf 900819985864507420) (lf 882809986475393086) (lf 103915460010125)) (node (lf 1071978771065200842) (lf 900825483422728250) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056371) (lf 1130480481410842632) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465171) (lf 1116998269764829248) (lf 6494001586253917896712) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 15033171996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 7527172407557188288576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326211) (lf 1103469879568367636) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 10201415708) (lf 792710506137124876) (lf 15944730714125)) (node (lf 14161584323) (lf 100067638165556) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 963880278534307912) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244337) (lf 1130496975696117792) (lf 3244337) (lf 3244337))) (node (node (lf 125906229502117) (lf 13423018056) (lf 6272640667264605274138) (lf 125906229502117)) (node (lf 114912455598217) (lf 1116991672091082804) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108013067185963174) (lf 1117009263874359380) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3318163) (lf 1103496269324222506) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1103509463866605616) (lf 1138821)) (node (lf 11879637129) (lf 14362542166) (lf 7674701306558673305632) (lf 11879637129)) (node (lf 120410282221763) (lf 8486367065097252634678) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960547) (lf 136353804124246) (lf 7449960547) (lf 7449960547))) (node (node (lf 918828891648401546) (lf 11543863340) (lf 8559919828922833928200) (lf 918828891648401546)) (node (lf 167130062790700) (lf 954868679756480540) (lf 1044949469739286608) (lf 167130062790700)) (node (lf 1008921229322158224) (lf 981896874993221690) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130775) (lf 1130511267736879112) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832446984211) (lf 116557293273172) (lf 7674728314962298044424) (lf 47832446984211)) (node (lf 32439015923739) (lf 864785690750566444) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 8412670166292385923136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 1130534358286712852) (lf 3260687) (lf 3260687))) (node (node (lf 158336117121052) (lf 1008905282778824756) (lf 693635712381304852) (lf 158336117121052)) (node (lf 112713432342661) (lf 9150449850652492824628) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564941984) (lf 9150539935839179931724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277119) (lf 1103475378200330276) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3408255) (lf 1103512763341062206) (lf 872488965)) (node (lf 1400875) (lf 126454038610022) (lf 8560081973902582349860) (lf 1400875)) (node (lf 114912724082829) (lf 8043744286519220420662) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 1117012562812010586) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 981884783385329718) (lf 7010438362724686807048) (lf 7600842271574581133446)) (node (lf 12282405043) (lf 1117002666804314140) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 14362001466) (lf 14430134419) (lf 14430134419)) (node (lf 2105595) (lf 1103466580496564236) (lf 2105595) (lf 2105595))) (node (node (lf 7896026205551422750854) (lf 1117015861950873696) (lf 6124985642184786214924) (lf 7896026205551422750854)) (node (lf 1432213954964701238) (lf 112161729380396) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15101305037) (lf 1008911876761583680) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 1130525562327777302) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 105563317338170) (lf 882786896731209748) (lf 2885984291)) (node (lf 6912925769) (lf 8265096207105371308084) (lf 6912925769) (lf 6912925769)) (node (lf 6778806309) (lf 126457528238156) (lf 6778806309) (lf 6778806309)) (node (lf 3293511) (lf 1130531060825522212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 116558434197588) (lf 1103509465611436106) (lf 13221601413)) (node (lf 24741897609229) (lf 864790088797028380) (lf 8781650069469870669862) (lf 24741897609229)) (node (lf 647243) (lf 125356540198966) (lf 647243) (lf 647243)) (node (lf 1666396739890462770) (lf 136354743648356) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 1138746) (lf 7453205256490795139080) (lf 1812127763)) (node (lf 1499191) (lf 981902372551442460) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1117018059967332410) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 1130514566540247052) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738707987) (lf 136348502573176) (lf 7010483400919983849484) (lf 50031738707987)) (node (lf 12953559217) (lf 126455380754476) (lf 12953559217) (lf 12953559217)) (node (lf 12913288357382577635406) (lf 7896125307828606435400) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3227943) (lf 1103492969715548186) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275589) (lf 1035933477612863552) (lf 882787996242837526) (lf 55528894275589)) (node (lf 7047159881) (lf 8486511179185817124916) (lf 7047159881) (lf 7047159881)) (node (lf 7449944167) (lf 8412724220483030745172) (lf 7449944167) (lf 7449944167)) (node (lf 3490133) (lf 137999850078246) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13490135177) (lf 109960223064092) (lf 1103509466953613406) (lf 13490135177)) (node (lf 846771849111306380) (lf 1026920777309929500) (lf 936853182003937342) (lf 846771849111306380)) (node (lf 12396644407632502292552) (lf 981890277923356730) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9224480056518695862450) (lf 1130485978969063432) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 1008916276754251848) (lf 8781397851398063046664) (lf 46732801187861)) (node (lf 12953510041) (lf 15301640220) (lf 12953510041) (lf 12953510041)) (node (lf 53332287348821) (lf 8265042170506912530496) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 1103473178103300116) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 900814493675225132) (lf 8560145011103226118156) (lf 1279038238836817932)) (node (lf 1017928978064244931) (lf 900818886352912436) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 53332690018337) (lf 8265123239698251857992) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 1130507970812559392) (lf 3375413) (lf 3375413))) (node (node (lf 161631833481250) (lf 963882480644571212) (lf 765696604954247194) (lf 161631833481250)) (node (lf 114362699776136) (lf 954863182198292534) (lf 114362699776136) (lf 114362699776136)) (node (lf 66527500755045) (lf 8412697199984778100822) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 1130525563669954602) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1103489673596534846) (lf 1138823)) (node (lf 15637733513) (lf 119856968843354) (lf 882793493800976416) (lf 15637733513)) (node (lf 981896882577490058) (lf 864791192469504054) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7181262891) (lf 1008926170412744794) (lf 7181262891) (lf 7181262891))) (node (node (lf 1302673) (lf 819754097288069172) (lf 6051198663690790535176) (lf 1302673)) (node (lf 12953460909) (lf 1026926274868150300) (lf 8781695136252470034526) (lf 12953460909)) (node (lf 6107603027) (lf 112157300195386) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 1130517864806744072) (lf 16577650871) (lf 16577650871))) (node (node (lf 1252047979033059346) (lf 1035945571099918422) (lf 909801897425715208) (lf 1252047979033059346)) (node (lf 1414162721943142426) (lf 11543199788) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 954868682575216704) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 1130493676490096662) (lf 3195157) (lf 3195157))) (node (node (lf 123705863954585) (lf 12080840756) (lf 6272631656766815633428) (lf 123705863954585)) (node (lf 125908377247941) (lf 8043681235024925491252) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 9150548943038434689100) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 1103486373316771876) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 10201653276) (lf 134703328460868) (lf 1409392645)) (node (lf 1342130966965354539) (lf 16644243576) (lf 1044925280483475492) (lf 1342130966965354539)) (node (lf 121510062301325) (lf 8486484158687564480566) (lf 121510062301325) (lf 121510062301325)) (node (lf 1648386740300103758) (lf 1026943868799320160) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 14026940557) (lf 12214919222) (lf 675614716802023432) (lf 14026940557)) (node (lf 12282388627) (lf 1026932871938015260) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1026940568519524410) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 1103472078054785036) (lf 2105565) (lf 2105565))) (node (node (lf 88520954929289) (lf 1117018060974129252) (lf 7231790286609372577804) (lf 88520954929289)) (node (lf 105565935485086) (lf 116559775957036) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690034767) (lf 125357211287616) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490077) (lf 1103469879971020826) (lf 3490077) (lf 3490077))) (node (node (lf 6644097059) (lf 123155503644730) (lf 1044916484390453268) (lf 6644097059)) (node (lf 1468229558850879554) (lf 9150539922645040398388) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 6778560549) (lf 136353133035596) (lf 6778560549) (lf 6778560549)) (node (lf 3195211) (lf 1130496976098770982) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7231862348606289805445) (lf 119856969113690) (lf 138002668650576) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 981883680853491740) (lf 855777393594843178) (lf 97318390292645)) (node (lf 909391) (lf 126456051843126) (lf 909391) (lf 909391)) (node (lf 2007251) (lf 136354877866086) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 918839886160166976) (lf 8560009900915381501960) (lf 12013707411)) (node (lf 65425170161687) (lf 117656200593436) (lf 65425170161687) (lf 65425170161687)) (node (lf 65427317923927) (lf 1117019159478976570) (lf 65427317923927) (lf 65427317923927)) (node (lf 3195139) (lf 137998105247756) (lf 3195139) (lf 3195139))) (node (node (lf 1270064576834265106) (lf 105563317338140) (lf 8560027917512914272268) (lf 1270064576834265106)) (node (lf 17248559265) (lf 11543756844) (lf 17248559265) (lf 17248559265)) (node (lf 123710025162959) (lf 7896161336625625464904) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162411) (lf 1130525562596212762) (lf 3162411) (lf 3162411))) (node (node (lf 15369281699) (lf 105563317846080) (lf 999881586957287446) (lf 15369281699)) (node (lf 57730333745221) (lf 1026919678201331764) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 9150593983432754987092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342681) (lf 1130531060959739942) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1400971) (lf 117656804573212) (lf 1103512766159634536) (lf 1400971)) (node (lf 12819243183) (lf 1116992771199516700) (lf 1071961172301512766) (lf 12819243183)) (node (lf 1513262256791060552) (lf 105560230330426) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007221) (lf 1130491476527284232) (lf 2007221) (lf 2007221))) (node (node (lf 117108257235091) (lf 109960223506504) (lf 7231916385199915925512) (lf 117108257235091)) (node (lf 16711606425) (lf 126452293746716) (lf 16711606425) (lf 16711606425)) (node (lf 66526963769431) (lf 7822338327135587500096) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 1130500273425743892) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 1026915283241828396) (lf 999876089399148556) (lf 12819112095)) (node (lf 55531042054213) (lf 1008905279020417076) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 1008916276150272072) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522869) (lf 1130514567882424352) (lf 3522869) (lf 3522869))) (node (node (lf 12282290339) (lf 1117004867975446604) (lf 855768597501820954) (lf 12282290339)) (node (lf 1044949476249731208) (lf 1026920777309962294) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059760200) (lf 8412724221582542372950) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3457383) (lf 1130534359763107882) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 1103492971191943216) (lf 286725)) (node (lf 127005875298467) (lf 1026937273474383956) (lf 8781695098869074690074) (lf 127005875298467)) (node (lf 58829979639883) (lf 100064014319670) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016103) (lf 9150611998930776129622) (lf 16712016103) (lf 16712016103))) (node (node (lf 1207006483456303108) (lf 136348502523932) (lf 5903588682303826657288) (lf 1207006483456303108)) (node (lf 12819226791) (lf 116553870163996) (lf 999906875724726340) (lf 12819226791)) (node (lf 114912724066449) (lf 963880277192015930) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 1103475376321282056) (lf 8121147447) (lf 8121147447))) (node (node (lf 810731505810817156) (lf 1117004867103031372) (lf 7231979435594699227144) (lf 810731505810817156)) (node (lf 16711590041) (lf 136347898544156) (lf 16711590041) (lf 16711590041)) (node (lf 66526963769417) (lf 918839884214009920) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 1130514567077117972) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 98966247522356) (lf 7010438369321756573716) (lf 12819095703)) (node (lf 117111478853827) (lf 7527136372163099492404) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490641) (lf 13422641224) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 1130525562998865952) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1130517868430622782) (lf 1335435)) (node (lf 1908901) (lf 1035951069798908000) (lf 8560226086891635212320) (lf 1908901)) (node (lf 5167996997) (lf 918834387998048310) (lf 5167996997) (lf 5167996997)) (node (lf 876621) (lf 1026940570264436826) (lf 876621) (lf 876621))) (node (node (lf 1695883) (lf 1116991672695062580) (lf 666607517547266056) (lf 1695883)) (node (lf 3691421747) (lf 105561572507676) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 981901273039798330) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161176) (lf 1103509461182251016) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118209782161559) (lf 14630871130) (lf 1044909887320686600) (lf 118209782161559)) (node (lf 35738356244535) (lf 8486403088396713525292) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675162) (lf 8265123235300205346880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 1130500273559961622) (lf 3277079) (lf 3277079))) (node (node (lf 1008894837821472912) (lf 900819991233364022) (lf 7010528441314304147476) (lf 1008894837821472912)) (node (lf 7822338331541218279556) (lf 7896125296833490157620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789635) (lf 123158993305676) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 1130514568150859812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 98966248185908) (lf 1130534361507938372) (lf 4630814725)) (node (lf 95669055742090) (lf 963864884028997660) (lf 8781505954281794551846) (lf 95669055742090)) (node (lf 990904631520952460) (lf 8412724203990356328502) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040706222) (lf 123153758896224) (lf 16040706222) (lf 16040706222))) (node (node (lf 14027071633) (lf 109960491499578) (lf 7010456377123196321800) (lf 14027071633)) (node (lf 169328347856916) (lf 963886874261880860) (lf 169328347856916) (lf 169328347856916)) (node (lf 1531270608053633044) (lf 119855223881786) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153058959936684220) (lf 1130496974353940492) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10268876937) (lf 1138794) (lf 8559955859918876213260) (lf 10268876937)) (node (lf 175926223028272) (lf 963864886713696300) (lf 175926223028272) (lf 175926223028272)) (node (lf 52232909938767) (lf 1035933475868033088) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 1130494776270176282) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 10201579578) (lf 8191075027137100775446) (lf 11476983971)) (node (lf 5436416069) (lf 8265123228703135580212) (lf 5436416069) (lf 5436416069)) (node (lf 1099005867797004484) (lf 117661971955796) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178833) (lf 1103489671985922086) (lf 3178833) (lf 3178833)))) (node (node (node (lf 17716813828) (lf 136349643497592) (lf 1103512764549021776) (lf 17716813828)) (node (lf 103915728511141) (lf 98964502642716) (lf 936845485422542896) (lf 103915728511141)) (node (lf 14966972619) (lf 136351656640566) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 136347898544234) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1026926277217255488) (lf 7674584199774221926408) (lf 14161240211)) (node (lf 12819292311) (lf 1026943867054456860) (lf 12819292311) (lf 12819292311)) (node (lf 7986667543) (lf 16643981370) (lf 7986667543) (lf 7986667543)) (node (lf 3285391) (lf 1103464382010146836) (lf 3285391) (lf 3285391))) (node (node (lf 981871590588432522) (lf 123155503644700) (lf 765688908372852748) (lf 981871590588432522)) (node (lf 614467) (lf 8043600170231632674868) (lf 614467) (lf 614467)) (node (lf 8265145767599913156766) (lf 954873080621727816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326251) (lf 1130493677161185312) (lf 3326251) (lf 3326251))) (node (node (lf 15369412773) (lf 1008916277895102536) (lf 720660608680460314) (lf 15369412773)) (node (lf 57730333745161) (lf 12080463924) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365787996386) (lf 126458065109076) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3539291) (lf 1130507971483648042) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 134701986283568) (lf 548899)) (node (lf 11208532105) (lf 116558434123860) (lf 747685504979615776) (lf 11208532105)) (node (lf 12175328519692063703115) (lf 7896071254737473241142) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15638241481) (lf 1035945570495938646) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 864785695515344940) (lf 7231754255613330292744) (lf 774698310208405636)) (node (lf 1450033) (lf 8456192028) (lf 1044946171204403274) (lf 1450033)) (node (lf 8265082710607389065360) (lf 109959619084346) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798679) (lf 1103486371437723656) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087049461892) (lf 1008922873824018516) (lf 8560145008904202862600) (lf 954862087049461892)) (node (lf 2039961) (lf 819749697295401004) (lf 2039961) (lf 2039961)) (node (lf 12691900403601495457864) (lf 7896161332227578953792) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3162383) (lf 1103509461987557396) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 954862087250280500) (lf 6272586620770541846548) (lf 1318945)) (node (lf 125908377182403) (lf 8412580087702768582708) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345375905) (lf 7896161338824648720460) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 1130534359092019232) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1130525565012131902) (lf 1597603)) (node (lf 15637815433) (lf 123155503890528) (lf 8560054952304818077732) (lf 15637815433)) (node (lf 5436448781) (lf 116560447045686) (lf 5436448781) (lf 5436448781)) (node (lf 630829) (lf 119855224012890) (lf 630829) (lf 630829))) (node (node (lf 1433759) (lf 900819990092513334) (lf 5903633718300100444168) (lf 1433759)) (node (lf 3959873587) (lf 1008916274136809500) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 116556688949306) (lf 14295916691) (lf 14295916691)) (node (lf 17249018089) (lf 1103463281961631756) (lf 17249018089) (lf 17249018089))) (node (node (lf 7895918115861830975622) (lf 119856096591962) (lf 5682263784414951669772) (lf 7895918115861830975622)) (node (lf 1432179870104240182) (lf 8043699245025388494892) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 14832853205) (lf 9150566950839874437184) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 1103496267982045206) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453030032) (lf 100065759543350) (lf 7453340371076686266388) (lf 1008911880453030032)) (node (lf 8412670172896167501956) (lf 9150503893848021368884) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1035953273856082082) (lf 9150611993433217990732) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 1103503965503078436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 105563317919808) (lf 138002265997386) (lf 13221568645)) (node (lf 26941055131685) (lf 1116987273641295900) (lf 1044926379995103270) (lf 26941055131685)) (node (lf 663631) (lf 9150593966940080570422) (lf 663631) (lf 663631)) (node (lf 974899) (lf 126459138850916) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 125353654517818) (lf 8559982879317617229832) (lf 1543675923)) (node (lf 12685058197) (lf 14227767324) (lf 12685058197) (lf 12685058197)) (node (lf 1098999269653364932) (lf 123153758814266) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884563509310) (lf 1130507969470382092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 32437539397651) (lf 16644104312) (lf 7010456379322219577356) (lf 32437539397651)) (node (lf 12953575601) (lf 9150593961442522431532) (lf 12953575601) (lf 12953575601)) (node (lf 12913153249393756520526) (lf 136352327729216) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309861) (lf 1130507970409906202) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 981890282084319296) (lf 855766398478565398) (lf 1351717)) (node (lf 5973352521) (lf 9150566944242804670516) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 119860995244116) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 1103496269055787046) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10268778629) (lf 100064618266652) (lf 138004279394392) (lf 10268778629)) (node (lf 846773498580123812) (lf 954863182198259740) (lf 8191237178713918963774) (lf 846773498580123812)) (node (lf 1712209) (lf 918839882200645690) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 1103463281693196296) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509587) (lf 105562176995392) (lf 7231871349203642138632) (lf 46731190509587)) (node (lf 1499317) (lf 123153758814236) (lf 1499317) (lf 1499317)) (node (lf 135254360342678) (lf 7822320312737077985344) (lf 135254360342678) (lf 135254360342678)) (node (lf 3350935) (lf 1130491477332590612) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1245212) (lf 8560081960708442816524) (lf 18143888187405)) (node (lf 15235326147) (lf 9150404814656219037748) (lf 15235326147) (lf 15235326147)) (node (lf 1004422578034032798) (lf 117661166649416) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260721) (lf 1103478676466827296) (lf 3260721) (lf 3260721))) (node (node (lf 125905692565637) (lf 1117002668952191048) (lf 747682206444732442) (lf 125905692565637)) (node (lf 128106595131529) (lf 864791188308705334) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108016365787996326) (lf 136353669906516) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342687) (lf 1130517867088445482) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1130531061630828592) (lf 1204357)) (node (lf 15637815463) (lf 1117010365533585494) (lf 855771896036704288) (lf 15637815463)) (node (lf 8043708269824413548682) (lf 864791191127326774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960523) (lf 14362329174) (lf 7449960523) (lf 7449960523))) (node (node (lf 2211918) (lf 1116987274916986924) (lf 5534689829625983565832) (lf 2211918)) (node (lf 20401618993) (lf 963875879145439260) (lf 1071971067906162768) (lf 20401618993)) (node (lf 1008921229187940496) (lf 1008918473160097850) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130743) (lf 1103492968507588616) (lf 16712130743) (lf 16712130743))) (node (node (lf 152835740327954) (lf 981902375571374166) (lf 882780299661443080) (lf 152835740327954)) (node (lf 1414164371814629418) (lf 918828887084318764) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275530) (lf 954868681233039424) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 1130488178931875862) (lf 3293455) (lf 3293455))) (node (node (lf 1297089473536073756) (lf 1026919681288339508) (lf 6272613642368306118676) (lf 1297089473536073756)) (node (lf 125908377215173) (lf 864790092957876276) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005126304) (lf 954875279644983372) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309887) (lf 1130496975964553252) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1130534361105285182) (lf 1409359877)) (node (lf 58827831877675) (lf 15436284006) (lf 855774095059959844) (lf 58827831877675)) (node (lf 112713566560397) (lf 8412679167994082541622) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 1026943867457142880) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 7231799291609604079624) (lf 9731940489)) (node (lf 12148170915) (lf 954875276826345500) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1117010363385823290) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 1130488178260787212) (lf 2056413) (lf 2056413))) (node (node (lf 88520954929301) (lf 123154363039840) (lf 6272559594774731063308) (lf 88520954929301)) (node (lf 864796144030826654) (lf 9150503889449974857772) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 123158187999296) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 1103509462121775126) (lf 3375389) (lf 3375389))) (node (node (lf 6644080675) (lf 109961363914810) (lf 909808494495481876) (lf 6644080675)) (node (lf 6912925763) (lf 8412670159695316156468) (lf 6912925763) (lf 6912925763)) (node (lf 7047258181) (lf 1035940072937799756) (lf 7047258181) (lf 7047258181)) (node (lf 3342663) (lf 1103512761596231716) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 116558434230356) (lf 1130531063375659082) (lf 11074183301)) (node (lf 3020251173) (lf 900818886352863260) (lf 7010555475006696325162) (lf 3020251173)) (node (lf 6375989323) (lf 9150611981338590085174) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 15301853284) (lf 2023669) (lf 2023669))) (node (node (lf 3422740499) (lf 136348502523962) (lf 7674566185375712411656) (lf 3422740499)) (node (lf 34638307680279) (lf 1008923970718318620) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098999269653250196) (lf 125352782102586) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303889002688) (lf 1103496267310956556) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1270046982634954770) (lf 98966247473180) (lf 720652912099065868) (lf 1270046982634954770)) (node (lf 12953559201) (lf 11543593004) (lf 12953559201) (lf 12953559201)) (node (lf 123710025195735) (lf 8265060189303468556360) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 1130514567479771162) (lf 3260711) (lf 3260711))) (node (node (lf 10773132750418740527108) (lf 105563317682240) (lf 909809594007109654) (lf 10773132750418740527108)) (node (lf 5973286921) (lf 123157382692916) (lf 5973286921) (lf 5973286921)) (node (lf 61029942616103) (lf 8486511196778003169364) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 1103503965637296166) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7379382255801213173892) (lf 112159246352412) (lf 1130531064717836382) (lf 7379382255801213173892)) (node (lf 846773498580074636) (lf 1035927976698888220) (lf 8191291221909447508030) (lf 846773498580074636)) (node (lf 1513254010252525640) (lf 1008911876090232890) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2040053) (lf 1103466580228128776) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122309) (lf 13422878792) (lf 6494019600652427411464) (lf 46732801122309)) (node (lf 16711688375) (lf 1117018059967332380) (lf 16711688375) (lf 16711688375)) (node (lf 48934106603593) (lf 109964048269376) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 1130494775867523092) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305586188) (lf 954857689203769388) (lf 8781505939988143390732) (lf 1279039888305586188)) (node (lf 1613893) (lf 918833285130829876) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 981894678385999944) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 1103489671583268896) (lf 3391797) (lf 3391797))) (node (node (lf 161635054706722) (lf 1008918476918358092) (lf 792718202718519322) (lf 161635054706722)) (node (lf 1044949476249731208) (lf 963870381587251254) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 57731273498697) (lf 119861129461846) (lf 57731273498697) (lf 57731273498697)) (node (lf 3514795) (lf 1103509463463952426) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1130511271360757822) (lf 1204359)) (node (lf 1450149) (lf 14630977626) (lf 8560172043696106668064) (lf 1450149)) (node (lf 981897982089117834) (lf 109963377180726) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076801067) (lf 123159932829786) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433745) (lf 864790093561856052) (lf 7010429355525432049672) (lf 1433745)) (node (lf 11879686289) (lf 1035933474257109020) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 13690830906) (lf 5704933443) (lf 5704933443)) (node (lf 1117028512710705334) (lf 134699301928968) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 100615582834835) (lf 14362402902) (lf 8560199052099731406856) (lf 100615582834835)) (node (lf 12953559213) (lf 94566456180780) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 8265105220901695832128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 1103473178237517846) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454623) (lf 1116991673835913268) (lf 738671708655091732) (lf 123708011454623)) (node (lf 117111747289221) (lf 8265042163909842763828) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 119860458373196) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 1130507971080994852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 10201686044) (lf 138001863344196) (lf 2483134469)) (node (lf 1342130966965346338) (lf 1245310) (lf 1071946878650351652) (lf 1342130966965346338)) (node (lf 121509793800333) (lf 981884781439172662) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648386740300070990) (lf 126458870415456) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10805715081) (lf 1116992772206690358) (lf 8191029983444245594120) (lf 10805715081)) (node (lf 819754100241744018) (lf 112157300195356) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48933972369429) (lf 1035947767908483130) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105533) (lf 1130493675819008012) (lf 2105533) (lf 2105533))) (node (node (lf 10805780631) (lf 125353386295396) (lf 7453151215494289850380) (lf 10805780631)) (node (lf 864796144030826654) (lf 9150539918246993887276) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701915) (lf 9150611986836148224064) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 1130491477735243802) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 125354526933050) (lf 1071938082557329428) (lf 11208532131)) (node (lf 1468229559387750466) (lf 954862085505450036) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 13134550210374361710628) (lf 13691240524) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244363) (lf 1103478676869480486) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 123155503964256) (lf 1103503968455868496) (lf 1122439)) (node (lf 97318390292621) (lf 1008905279020367900) (lf 882798991359115306) (lf 97318390292621)) (node (lf 7449862223) (lf 1035927978309894198) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 15436071014) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 954868683179196480) (lf 6272631650169745866760) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1008926169741606940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 126452293746746) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 1130525561656688652) (lf 3219847) (lf 3219847))) (node (node (lf 86871821664394) (lf 109961363914780) (lf 747674509863337996) (lf 86871821664394)) (node (lf 9445602264933595480224) (lf 819754092120686644) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025162911) (lf 8265096218100487585864) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195179) (lf 1130531060154433562) (lf 3195179) (lf 3195179))) (node (node (lf 125905692565667) (lf 918844285347528776) (lf 1044917583902081046) (lf 125905692565667)) (node (lf 48933166948361) (lf 125356405981236) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608643239) (lf 1026937270387376212) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 1103512761730449446) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1663115) (lf 119856096296988) (lf 1130534363923857512) (lf 1663115)) (node (lf 16040468655) (lf 100064014286876) (lf 8560289153779092930622) (lf 16040468655)) (node (lf 114912858317001) (lf 12885426234) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 1103472077786349576) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 963882479503720524) (lf 7453277314084833198088) (lf 117110136283283)) (node (lf 1581237) (lf 868380) (lf 1581237) (lf 1581237)) (node (lf 66526426882121) (lf 7896125303430559924288) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 1103486372243030036) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 11543969836) (lf 1044912086343942156) (lf 14966595743)) (node (lf 55531042086981) (lf 1026919677798334516) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 8486529204579442917448) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 1103496268653133856) (lf 3359031) (lf 3359031))) (node (node (lf 15503515811) (lf 112160387612748) (lf 8191210137324945391642) (lf 15503515811)) (node (lf 1663051) (lf 1035927976698921014) (lf 1663051) (lf 1663051)) (node (lf 1621361843598311496) (lf 1008923971389489238) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3178857) (lf 1103486374122078256) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 1130514568956166192) (lf 548869)) (node (lf 8486322024707295297670) (lf 1035944472729141332) (lf 7674584212968361459744) (lf 8486322024707295297670)) (node (lf 58829979607107) (lf 7379562420672666271798) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638257865) (lf 1026938371241181270) (lf 15638257865) (lf 15638257865))) (node (node (lf 1207006484530044932) (lf 136348770959388) (lf 6051162634893771505672) (lf 1207006484530044932)) (node (lf 16040452263) (lf 119852807700508) (lf 1044942872669519940) (lf 16040452263)) (node (lf 123709085556881) (lf 981894675969933370) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800679) (lf 1130496974085505032) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 112159246762060) (lf 7674701293364533772296) (lf 954846693886673028)) (node (lf 1581209) (lf 98967589650476) (lf 1581209) (lf 1581209)) (node (lf 103972048137830297584173128) (lf 112163071557696) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3244301) (lf 1130517865612050452) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 864790094702706740) (lf 675621313871790100) (lf 14966579351)) (node (lf 125907571876035) (lf 7822284277342989189172) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025113761) (lf 109959619362888) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 1103509462792863776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3539321) (lf 134702925807678) (lf 1597579)) (node (lf 15637717129) (lf 123155503726688) (lf 1044923081460219936) (lf 15637717129)) (node (lf 42336231399437) (lf 8043735279319965663286) (lf 42336231399437) (lf 42336231399437)) (node (lf 876589) (lf 126458467762266) (lf 876589) (lf 876589))) (node (node (lf 1302663) (lf 98965107228724) (lf 8191020976244990836744) (lf 1302663)) (node (lf 3959857203) (lf 954873077803057180) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 1026937269984591930) (lf 14430150867) (lf 14430150867)) (node (lf 206716307046488) (lf 1130531058946473992) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 118209782145171) (lf 1117012563415990362) (lf 1071931485487562760) (lf 118209782145171)) (node (lf 69823350956091) (lf 900814490588217388) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956933029609626) (lf 8412697187890150195264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 1103486372377247766) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453079192) (lf 981884784526180406) (lf 765693306419363860) (lf 1008911880453079192)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 9150593979034708475980) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 1103496268921569316) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 100065759780918) (lf 1103496271471706186) (lf 9463472261)) (node (lf 94569476931722) (lf 981879282806915100) (lf 882796792335859750) (lf 94569476931722)) (node (lf 990906280989720716) (lf 8486511180285328752694) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131407076245678) (lf 136354475212896) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14027202705) (lf 112159514787898) (lf 7231817306008113594376) (lf 14027202705)) (node (lf 1387137825643986964) (lf 981901273039798300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 123152416636986) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 69826438225983) (lf 1103478675124649996) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805780617) (lf 136348770959466) (lf 8781316788803793485836) (lf 10805780617)) (node (lf 175926223028256) (lf 119858310889516) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825364451415) (lf 12885770304) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326241) (lf 1130496975293464602) (lf 3326241) (lf 3326241))) (node (node (lf 12013887651) (lf 900825488791502912) (lf 738672808166719510) (lf 12013887651)) (node (lf 5973286981) (lf 8412697181293080428596) (lf 5973286981) (lf 5973286981)) (node (lf 1099005867797004452) (lf 9150548947436481200212) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211601) (lf 1130511269750145062) (lf 3211601) (lf 3211601)))) (node (node (node (lf 145140366778372) (lf 10201653374) (lf 1130534362313244752) (lf 145140366778372)) (node (lf 97318390243469) (lf 100059450884124) (lf 999895880608448560) (lf 97318390243469)) (node (lf 16040714443) (lf 12214845494) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 16644030584) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 1035933476740448320) (lf 738665111585325064) (lf 7748434236364146507923)) (node (lf 12282290327) (lf 1035951066443415580) (lf 12282290327) (lf 12282290327)) (node (lf 135254830145746) (lf 1032250) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293443) (lf 1130485979774369812) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 125354526933020) (lf 8560054939110678544396) (lf 18143888236565)) (node (lf 6644392003) (lf 8264961099116549947444) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926708973726) (lf 8043744296414825070664) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178801) (lf 1103473178908606496) (lf 3178801) (lf 3178801))) (node (node (lf 15369281669) (lf 1026930676404617288) (lf 6272631660065350516762) (lf 15369281669)) (node (lf 99135754527527676485861384) (lf 136351522422836) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266394278) (lf 9150621005030519259220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162463) (lf 1130511270018580522) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1161964990027153412) (lf 3342703) (lf 138000521166896) (lf 1161964990027153412)) (node (lf 15637733541) (lf 1008923974476496982) (lf 765699903489130528) (lf 15637733541)) (node (lf 12175328519692063694914) (lf 8043645207327418089526) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712016073) (lf 14362165334) (lf 16712016073) (lf 16712016073))) (node (node (lf 918813498284261508) (lf 1026915282369413164) (lf 7453115184498247565320) (lf 918813498284261508)) (node (lf 167130062790700) (lf 900825483422728220) (lf 1071967769371279434) (lf 167130062790700)) (node (lf 941365585509941392) (lf 954875276826345530) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798647) (lf 1130507969201946632) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087250813060) (lf 14228185172) (lf 8781505937789120135176) (lf 954862087250813060)) (node (lf 1116998272919437464) (lf 100067101294636) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1794139) (lf 8043735284817523802176) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 1130531059751780372) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 963869286505037876) (lf 6493947549655459119124) (lf 53330676293661)) (node (lf 117111747322053) (lf 864790091615698996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 8265096220299510841420) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211583) (lf 1103473179177041956) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 1103509464806129726) (lf 7158066364012550996100)) (node (lf 1908873) (lf 15302066276) (lf 7010555471708161441828) (lf 1908873)) (node (lf 114912724082885) (lf 9150539923744552026166) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639368545190641708) (lf 136354072559706) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 1695903) (lf 918834388602028086) (lf 6124994647185017716744) (lf 1695903)) (node (lf 3959840803) (lf 1026930672914726940) (lf 3959840803) (lf 3959840803)) (node (lf 14698602707) (lf 981902372551442490) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284712) (lf 1130484879725854732) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7896026202252887867526) (lf 1035951068658057312) (lf 5903624713299868942348) (lf 7896026202252887867526)) (node (lf 1432213955031851066) (lf 8265060173910305767468) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 14832853197) (lf 981890280339488832) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 1130517865746268182) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 12215058486) (lf 855765298966937620) (lf 1335331)) (node (lf 5839118409) (lf 918833288486420532) (lf 5839118409) (lf 5839118409)) (node (lf 1876069) (lf 1026932873683042380) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 1130525563267301412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 105563317952576) (lf 1103503968053215306) (lf 10000375941)) (node (lf 26941055131661) (lf 819754091852234780) (lf 1071947978161979430) (lf 26941055131661)) (node (lf 6376005711) (lf 1008906380545622070) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 15301689444) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 9060565050) (lf 6051252706886319079432) (lf 1812111379)) (node (lf 12148056213) (lf 1117009263874179100) (lf 12148056213) (lf 12148056213)) (node (lf 1098999269653364884) (lf 125351439925306) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884026638398) (lf 1103489670241091596) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 50029725442067) (lf 16644137080) (lf 693631314334793740) (lf 50029725442067)) (node (lf 12953575585) (lf 125355869110316) (lf 12953575585) (lf 12953575585)) (node (lf 12913288357932669026382) (lf 12885934144) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162407) (lf 1103489671180615706) (lf 3162407) (lf 3162407))) (node (node (lf 55528894275619) (lf 1008911879848591424) (lf 8191210135125922136086) (lf 55528894275619)) (node (lf 7047094345) (lf 981883683269722164) (lf 7047094345) (lf 7047094345)) (node (lf 61029942616163) (lf 9150566961834990714964) (lf 61029942616163) (lf 61029942616163)) (node (lf 3391829) (lf 1130517866820010022) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13490004101) (lf 100064886702108) (lf 134706147213400) (lf 13490004101)) (node (lf 792728653582860428) (lf 981884780365135900) (lf 909831584239665214) (lf 792728653582860428)) (node (lf 53331750412361) (lf 954868679756480570) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 1130484879457419272) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122323) (lf 105562445430848) (lf 7674593206973476683784) (lf 46732801122323)) (node (lf 12282405017) (lf 1035953265466703900) (lf 12282405017) (lf 12282405017)) (node (lf 135254830145686) (lf 7896107289032050409536) (lf 135254830145686) (lf 135254830145686)) (node (lf 3449251) (lf 1103472078591655956) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635348) (lf 136349643374620) (lf 7453340366678639755276) (lf 1279039888305635348)) (node (lf 14161633475) (lf 819754096684089396) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 9150548940839411433544) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 1130500274231050272) (lf 3309873) (lf 3309873))) (node (node (lf 8412526040113556504708) (lf 109961364357192) (lf 6494019610548032061466) (lf 8412526040113556504708)) (node (lf 128107132035209) (lf 900819985864540214) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108016365720846502) (lf 14228111444) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408225) (lf 134701583630378) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1103512762401538096) (lf 1335429)) (node (lf 1368201) (lf 117657945751638) (lf 8191210140623480274976) (lf 1368201)) (node (lf 927853687049044106) (lf 105565330604086) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960491) (lf 1117010363788755030) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187979) (lf 94567060717612) (lf 5682263782215928414216) (lf 1187979)) (node (lf 167130062790700) (lf 981890277923356700) (lf 1044957166320730200) (lf 167130062790700)) (node (lf 1728595) (lf 1026932871938015290) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1130514566271811592) (lf 16577781975) (lf 16577781975))) (node (node (lf 152837887811602) (lf 1008923973335646294) (lf 8560172030501967134728) (lf 152837887811602)) (node (lf 1414164371814629402) (lf 981879282807029804) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275482) (lf 116561118134336) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 1103469879702585366) (lf 3326223) (lf 3326223))) (node (node (lf 158336117375009) (lf 1035926880543096884) (lf 7010483405318030360596) (lf 158336117375009)) (node (lf 117111478853765) (lf 7822320306140008218676) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564843680) (lf 8265105227498765598796) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 1103478676735262756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 1103492972534120516) (lf 2483101701)) (node (lf 1342104577746755618) (lf 1245290) (lf 936838888352776228) (lf 1342104577746755618)) (node (lf 121510062301381) (lf 117659958689846) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438291535) (lf 125359358771296) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 1008906381149601846) (lf 7453160220494521352200) (lf 10805715085)) (node (lf 12148170899) (lf 963882476215304220) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 117656200593466) (lf 14698569875) (lf 14698569875)) (node (lf 2056381) (lf 1103469879031496716) (lf 2056381) (lf 2056381))) (node (node (lf 84122774184073) (lf 15301927012) (lf 6493920523659648335884) (lf 84122774184073)) (node (lf 105565935550638) (lf 918828890439909420) (lf 105565935550638) (lf 105565935550638)) (node (lf 1826911) (lf 9150593972437638709312) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 1130531059885998102) (lf 3391773) (lf 3391773))) (node (node (lf 2886000675) (lf 112160387203130) (lf 936830092259754004) (lf 2886000675)) (node (lf 6912925775) (lf 8486457135990288580660) (lf 6912925775) (lf 6912925775)) (node (lf 7047258149) (lf 13691076684) (lf 7047258149) (lf 7047258149)) (node (lf 3457353) (lf 1130534359360454692) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 117657945825366) (lf 1130534361910591562) (lf 13221666949)) (node (lf 26941055082509) (lf 918833285130780700) (lf 792726998811541546) (lf 26941055082509)) (node (lf 7449731147) (lf 1026920779055136822) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 1117018060370149476) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 136348770959418) (lf 720650713075810312) (lf 10134659219)) (node (lf 34638307581975) (lf 1026938369496236060) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 126450951569466) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1130517865075179532) (lf 3162371) (lf 3162371))) (node (node (lf 1270064574820999186) (lf 100065759117340) (lf 7010501415318493364236) (lf 1270064574820999186)) (node (lf 12953460897) (lf 94566456573996) (lf 12953460897) (lf 12953460897)) (node (lf 123710025195727) (lf 918844282260521032) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 1130517866014703642) (lf 3309863) (lf 3309863))) (node (node (lf 10773348923200854310916) (lf 12886147136) (lf 936831191771381782) (lf 10773348923200854310916)) (node (lf 7047028745) (lf 9150593965840568942644) (lf 7047028745) (lf 7047028745)) (node (lf 7047274535) (lf 1008922871877861460) (lf 7047274535) (lf 7047274535)) (node (lf 3178841) (lf 1130525563401519142) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1155211) (lf 116557292929052) (lf 1103512765488545886) (lf 1155211)) (node (lf 11879702699) (lf 100062672109596) (lf 999903577189843006) (lf 11879702699)) (node (lf 1513262256791076940) (lf 1026926274868150330) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2007269) (lf 1130488177992351752) (lf 2007269) (lf 2007269))) (node (node (lf 10182981046450943836164) (lf 13422911560) (lf 765686709349597192) (lf 10182981046450943836164)) (node (lf 1499289) (lf 125352782102556) (lf 1499289) (lf 1499289)) (node (lf 66526426882133) (lf 9150485886046581620800) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 1130496974890811412) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 963864888458526764) (lf 909804096448970764) (lf 10805829787)) (node (lf 46734143692867) (lf 954862082686664756) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332287299617) (lf 1008916274808094792) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 1130511269347491872) (lf 3424565) (lf 3424565))) (node (node (lf 161635054829607) (lf 1026932875427872844) (lf 7231979445490303877146) (lf 161635054829607)) (node (lf 127556839309448) (lf 981884780365168694) (lf 127556839309448) (lf 127556839309448)) (node (lf 66527500755017) (lf 9150566962934502342742) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539297) (lf 1130531061228175402) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1103492972131467326) (lf 1335431)) (node (lf 11879620745) (lf 1117012564556841050) (lf 909815091565248544) (lf 11879620745)) (node (lf 1679437) (lf 900819989488533558) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 9150593986731289870426) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 963869285364187188) (lf 7231790284410349322248) (lf 1695889)) (node (lf 106114751766673) (lf 105560230330396) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 1117004865827602490) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 137997836812296) (lf 2039929) (lf 2039929))) (node (node (lf 118207768879251) (lf 1117010364392734806) (lf 936823495189987336) (lf 118207768879251)) (node (lf 12685058221) (lf 864785693569187884) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 963875880487796800) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 1130494776001740822) (lf 3162391) (lf 3162391))) (node (node (lf 123705863905425) (lf 98966248079412) (lf 6272640663966070390804) (lf 123705863905425)) (node (lf 125907840311429) (lf 8412616116499787612212) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 981896877409255500) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 1103489671851704356) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 94568201642028) (lf 1130525565414785092) (lf 4630618117)) (node (lf 96218878664867) (lf 94561892663324) (lf 765703202024013862) (lf 96218878664867)) (node (lf 990906280989769924) (lf 119858981978166) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040902862) (lf 9150621011627589025888) (lf 16040902862) (lf 16040902862))) (node (node (lf 11879456905) (lf 100064618856502) (lf 8559964864919107715080) (lf 11879456905)) (node (lf 1482805) (lf 13690830876) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 119853881704506) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 1103473177566429196) (lf 2007261) (lf 2007261))) (node (node (lf 10268893321) (lf 125353654730852) (lf 7674512144379207122956) (lf 10268893321)) (node (lf 105015575691422) (lf 963864885371519020) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690001999) (lf 1026926276613275712) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178785) (lf 1103472078994309146) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 10201415738) (lf 6272586621870053474326) (lf 11476967587)) (node (lf 1468229559387799624) (lf 8412679166894570913844) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 128108474425541) (lf 1117004866230616140) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260747) (lf 1130500274633703462) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 126454038847590) (lf 1130525566220091472) (lf 1237127)) (node (lf 103915460059301) (lf 1026919677798285340) (lf 1044928579018358826) (lf 103915460059301)) (node (lf 14027448523) (lf 12214681654) (lf 14027448523) (lf 14027448523)) (node (lf 2056439) (lf 1117019159881777254) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 954868683447631936) (lf 6493992579054663139336) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 14630469660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401623) (lf 868410) (lf 5973401623) (lf 5973401623)) (node (lf 3227907) (lf 1103509461450686476) (lf 3227907) (lf 3227907))) (node (node (lf 981871590588432522) (lf 116558433779740) (lf 6494019602851450667020) (lf 981871590588432522)) (node (lf 1597507) (lf 7084369478396991160372) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 8412670170690432434248) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 1103512760925143066) (lf 3244331) (lf 3244331))) (node (node (lf 12148121765) (lf 954873082366558280) (lf 1071939182068957206) (lf 12148121765)) (node (lf 57729259970569) (lf 9150611980239078457396) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777063) (lf 125358553464916) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 1130534359494672422) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155085) (lf 125353386082332) (lf 5460866824533992112136) (lf 1155085)) (node (lf 11745452199) (lf 105557411708956) (lf 8781695118660283990078) (lf 11745452199)) (node (lf 123709085573325) (lf 1116998268757737530) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 1130493675550572552) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 13691314252) (lf 7674638242969750470664) (lf 117108257235077)) (node (lf 12953493657) (lf 136347495776284) (lf 12953493657) (lf 12953493657)) (node (lf 53332287332425) (lf 8265060184905422045248) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 1130507970007253012) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 1116987275789402156) (lf 5682272796012252938260) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 12080070708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738332016672) (lf 125357748158536) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408183) (lf 1130517866417356832) (lf 3408183) (lf 3408183))) (node (node (lf 12282355879) (lf 963886878691082324) (lf 909811793030365210) (lf 12282355879)) (node (lf 50032947060803) (lf 100062672142390) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835916005) (lf 123159664394326) (lf 136904835916005) (lf 136904835916005)) (node (lf 3228009) (lf 1130507971886301232) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 286739) (lf 3244399) (lf 1103496269726875696) (lf 286739)) (node (lf 11879637157) (lf 14228324436) (lf 738678305724858400) (lf 11879637157)) (node (lf 12175256455500821782594) (lf 7527136373262611120182) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 136904835899593) (lf 1035945569153761366) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552868493) (lf 9060728860) (lf 6272523563778688778248) (lf 112711552868493)) (node (lf 16040583343) (lf 125351036928028) (lf 1071964470836396100) (lf 16040583343)) (node (lf 123709085524113) (lf 1026930672914726970) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800663) (lf 1103478674856214536) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087250813074) (lf 963886877550231636) (lf 855758701897170952) (lf 954862087250813074)) (node (lf 2040001) (lf 9150395803058917769260) (lf 2040001) (lf 2040001)) (node (lf 12691792317210438565960) (lf 9150503900445091135552) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260685) (lf 134700107235348) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 900818891721736244) (lf 5903651739295679725588) (lf 14966841503)) (node (lf 117111747289283) (lf 8043645206227906461748) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345490593) (lf 136352864600136) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440955) (lf 1130531060557086752) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3187075) (lf 138001460691006) (lf 1335443)) (node (lf 1450121) (lf 15033630816) (lf 1071944679627096096) (lf 1450121)) (node (lf 5167996941) (lf 8412670160794827784246) (lf 5167996941) (lf 5167996941)) (node (lf 827469) (lf 1035947769519194202) (lf 827469) (lf 827469))) (node (node (lf 1433735) (lf 864791193073483830) (lf 8559955857719852957704) (lf 1433735)) (node (lf 3557187619) (lf 963880277192015900) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 14227767354) (lf 14698586323) (lf 14698586323)) (node (lf 17249018103) (lf 1103512759717183496) (lf 17249018103) (lf 17249018103))) (node (node (lf 118209782210711) (lf 1117012563684425818) (lf 8560289124092278980616) (lf 118209782210711)) (node (lf 69823350956087) (lf 109962706092076) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224362949183415074970) (lf 981890278997311552) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 1130507970141470742) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453079184) (lf 1008906382290452534) (lf 7010555462912068419604) (lf 1008911880453079184)) (node (lf 8412670170696942895236) (lf 8412634130898297126964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 1008918475173527628) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 1130517866685792292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 100065759813686) (lf 1130517869235929162) (lf 10000343173)) (node (lf 95668988559498) (lf 94565113888796) (lf 936839987864404006) (lf 95668988559498)) (node (lf 1695823) (lf 1008906379203444790) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 15033417824) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7674638256168252833928) (lf 117656804573242) (lf 7674539163777948139528) (lf 7674638256168252833928)) (node (lf 169328347742228) (lf 1008922871206674460) (lf 169328347742228) (lf 169328347742228)) (node (lf 117112149942421) (lf 15033172026) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640414) (lf 1130500272888872972) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 720660063086346376) (lf 9060728938) (lf 675616915825278988) (lf 720660063086346376)) (node (lf 175926222913568) (lf 1008900881645305900) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825364451407) (lf 1116998268758081600) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 1130500273828397082) (lf 3195173) (lf 3195173))) (node (node (lf 15235113123) (lf 918839887301017664) (lf 747680007421476886) (lf 15235113123)) (node (lf 7047028805) (lf 8486484157588052852788) (lf 7047028805) (lf 7047028805)) (node (lf 1099004218327990436) (lf 963886876946251860) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244369) (lf 1103492970520854566) (lf 3244369) (lf 3244369)))) (node (node (node (lf 145140366778372) (lf 10201686142) (lf 134705073340504) (lf 145140366778372)) (node (lf 103915728511117) (lf 864791188308672540) (lf 1044931877553242160) (lf 103915728511117)) (node (lf 16040845519) (lf 1116992771602710582) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 1103458883646619656) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 105562445267008) (lf 8560027915313891016712) (lf 1220629)) (node (lf 105015642742935) (lf 123152416636956) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060220809366) (lf 136347898544186) (lf 122060220809366) (lf 122060220809366)) (node (lf 3318163) (lf 1130488178797658132) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 126454038577180) (lf 7010555458514021908492) (lf 18143888236557)) (node (lf 13624713411) (lf 819754095341912116) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708908190) (lf 8265105225299742343240) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211569) (lf 1130494776672829472) (lf 3211569) (lf 3211569))) (node (node (lf 99517413499013) (lf 109961364193352) (lf 738675007189975066) (lf 99517413499013)) (node (lf 128107132035269) (lf 12080627764) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071984270166999206) (lf 14227947604) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3277151) (lf 1130514568553513002) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1130525564072607792) (lf 1106053)) (node (lf 1450151) (lf 1026938372986011734) (lf 792721501253402656) (lf 1450151)) (node (lf 120410416455883) (lf 8412580088802280210486) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129425608) (lf 1117010363385987158) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046280383705464964) (lf 94567328989228) (lf 630578720528236552) (lf 7527046280383705464964)) (node (lf 20401496108) (lf 918839882200645660) (lf 999913472794493008) (lf 20401496108)) (node (lf 1008921229322190992) (lf 963882476215304250) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130791) (lf 1103489669972656136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 7453367386077380771848) (lf 1237015)) (node (lf 34638576050203) (lf 819749698637578284) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 8265096213702441074752) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 1103512760522489876) (lf 3244303) (lf 3244303))) (node (node (lf 158333969637404) (lf 981883685014552628) (lf 7010456383720266088468) (lf 158333969637404)) (node (lf 125907840344261) (lf 105565196386356) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714698912) (lf 116561923440716) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244351) (lf 1130494776941264932) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1130531062570352702) (lf 1089541)) (node (lf 1044931881714614408) (lf 125354527146084) (lf 792723700276658212) (lf 1044931881714614408)) (node (lf 121510062301387) (lf 954863185017077814) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 14630764634) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 963870384875814966) (lf 6493929528659879837704) (lf 1695919)) (node (lf 3959840787) (lf 13422362652) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 117654858416186) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 1130485979237498892) (lf 2056411) (lf 2056411))) (node (node (lf 7896026205551489900678) (lf 15033491552) (lf 6051198665889813790732) (lf 7896026205551489900678)) (node (lf 1432213955031851062) (lf 918828889097732140) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 15101305045) (lf 8412724209487914467392) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 134700241453078) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 100065759707190) (lf 8191210134026410508308) (lf 2617548835)) (node (lf 6912860233) (lf 8043735278220454035508) (lf 6912860233) (lf 6912860233)) (node (lf 57731139264549) (lf 1035940071595622476) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260743) (lf 1103509463061299236) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 109961364430920) (lf 1130525565817438282) (lf 11074117765)) (node (lf 3288703019) (lf 98959939239964) (lf 8560289140584953397286) (lf 3288703019)) (node (lf 7449747535) (lf 1026920777712959542) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 125352782151780) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 9329000506) (lf 7231844327605877866504) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 116556688949276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 15301640250) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018081) (lf 1103492968776024076) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738724379) (lf 1106046) (lf 6272613637970259607564) (lf 50031738724379)) (node (lf 106115691323553) (lf 9150611975841031946284) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913288357932668993614) (lf 1116998269160849472) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211559) (lf 1130511268944838682) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 1026926278358106176) (lf 8560145016600784257046) (lf 55528894341157)) (node (lf 5436416009) (lf 8412724202890844700724) (lf 5436416009) (lf 5436416009)) (node (lf 57731273482279) (lf 981901275455766612) (lf 57731273482279) (lf 57731273482279)) (node (lf 3424597) (lf 134701315194918) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13490069641) (lf 105562444922908) (lf 138004682096728) (lf 13490069641)) (node (lf 846773498580123788) (lf 1008906378532012060) (lf 8560199081786545356862) (lf 846773498580123788)) (node (lf 53331750395977) (lf 963875879145439290) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 1103464381204840456) (lf 1728691) (lf 1728691))) (node (node (lf 46731190509573) (lf 963880280480464968) (lf 747672310840082440) (lf 46731190509573)) (node (lf 1581239) (lf 125351439925276) (lf 1581239) (lf 1581239)) (node (lf 1108007568553951382) (lf 8043681241621995257920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3514795) (lf 1130493676355878932) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635340) (lf 10201579548) (lf 855760900920426508) (lf 1279039888305635340)) (node (lf 15235375299) (lf 864790088797077556) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 963880279876485192) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326257) (lf 1103486373048336416) (lf 3326257) (lf 3326257))) (node (node (lf 1368103) (lf 954875281389813836) (lf 7010528444612839030810) (lf 1368103)) (node (lf 127557309112516) (lf 918834384642457654) (lf 127557309112516) (lf 127557309112516)) (node (lf 1908841) (lf 1117009264277127252) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 138000118513706) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1130534360165761072) (lf 1597573)) (node (lf 1908903) (lf 1008926173499752538) (lf 8560145022098342395936) (lf 1908903)) (node (lf 981897982156300426) (lf 9150449851752004452406) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7181459499) (lf 8412724223781565628506) (lf 7181459499) (lf 7181459499))) (node (node (lf 1187975) (lf 94567329153068) (lf 5903624711100845686792) (lf 1187975)) (node (lf 11879702701) (lf 1008911876090232860) (lf 1071978764487606360) (lf 11879702701)) (node (lf 5839167571) (lf 1035940071326974010) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 1103496267042521096) (lf 16577781943) (lf 16577781943))) (node (node (lf 152837888065559) (lf 1026938371845161046) (lf 8781532959386884407304) (lf 152837888065559)) (node (lf 1414164371814563866) (lf 94565114003500) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224209946) (lf 9150539929242110165056) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178773) (lf 1130491477466808342) (lf 3178773) (lf 3178773))) (node (node (lf 106113677910169) (lf 98966247915572) (lf 720657310145576980) (lf 106113677910169)) (node (lf 125907571875973) (lf 7896107282434980642868) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214430625952) (lf 117661435084876) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375425) (lf 1130500274499485732) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 1130517868833275972) (lf 4630585349)) (node (lf 1342130966025822242) (lf 10201579626) (lf 999889283538681892) (lf 1342130966025822242)) (node (lf 114912724033677) (lf 963870384271835190) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648378493627318350) (lf 9150612004428334268512) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 11879456909) (lf 1026920779659116598) (lf 7674521149379438624776) (lf 11879456909)) (node (lf 12282388643) (lf 1008918473160097820) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 1008926169741606970) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105589) (lf 1130491476795719692) (lf 2105589) (lf 2105589))) (node (node (lf 10268893333) (lf 15301959780) (lf 7010429357724455305228) (lf 10268893333)) (node (lf 105565935550622) (lf 954857686116761644) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690034775) (lf 1026926275271098432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 1130534358420930582) (lf 3440925) (lf 3440925))) (node (node (lf 3422871587) (lf 116558433779770) (lf 999880487445659668) (lf 3422871587)) (node (lf 1468220762757857346) (lf 116560312827956) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 57731139018789) (lf 112158642618444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 1103475378334548006) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 119856969080922) (lf 134704133767248) (lf 13221798021)) (node (lf 3288703013) (lf 954862082686615580) (lf 8560081977201117233194) (lf 3288703013)) (node (lf 778319) (lf 1035927976967716918) (lf 778319) (lf 778319)) (node (lf 2007267) (lf 15435907174) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 900825487650652224) (lf 8191075019440519381000) (lf 10403094675)) (node (lf 65425170161703) (lf 14362001436) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376071255) (lf 15435874362) (lf 6376071255) (lf 6376071255)) (node (lf 3187075) (lf 134699570364428) (lf 3187075) (lf 3187075))) (node (node (lf 1270064576834273307) (lf 10201022492) (lf 738667310608580620) (lf 1270064576834273307)) (node (lf 17248559281) (lf 136350985551916) (lf 17248559281) (lf 17248559281)) (node (lf 123710025195679) (lf 112163608428616) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326247) (lf 137999044771866) (lf 3326247) (lf 3326247))) (node (node (lf 11611185315) (lf 1116998270905679936) (lf 8191291199919214952470) (lf 11611185315)) (node (lf 57729796874309) (lf 8486529193584326639668) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 123159530176596) (lf 7449927719) (lf 7449927719)) (node (lf 3277145) (lf 1103509463195516966) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1269899) (lf 116557561364508) (lf 1130534363252768862) (lf 1269899)) (node (lf 11879702695) (lf 12214255644) (lf 1044939574134636606) (lf 11879702695)) (node (lf 1513262256791076936) (lf 1035933474257109050) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007253) (lf 1103469878763061256) (lf 2007253) (lf 2007253))) (node (node (lf 10182981059645553156114) (lf 1117002667811340360) (lf 7010555456314998652936) (lf 10182981059645553156114)) (node (lf 2039991) (lf 15435874332) (lf 2039991) (lf 2039991)) (node (lf 53332287348809) (lf 900825487046672448) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 1103478675661520916) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 1008900884732313644) (lf 936825694213242892) (lf 10805829783)) (node (lf 46734412161093) (lf 981883680853540916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 9150593976835685220424) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506485) (lf 1103492970118201376) (lf 3506485) (lf 3506485))) (node (node (lf 1324114369164140578) (lf 13691453516) (lf 7453340374375221149722) (lf 1324114369164140578)) (node (lf 127557309112456) (lf 1008906378532044854) (lf 127557309112456) (lf 127557309112456)) (node (lf 66527500738633) (lf 981902374967394390) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 1103512761998884906) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1130514569895690302) (lf 1597575)) (node (lf 15637815461) (lf 119856969007194) (lf 8560199065293870940192) (lf 15637815461)) (node (lf 5436448843) (lf 8412634131997808754742) (lf 5436448843) (lf 5436448843)) (node (lf 13355938164155175485482) (lf 1008926171754922074) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302667) (lf 12080701492) (lf 7453151213295266594824) (lf 1302667)) (node (lf 864788446912544912) (lf 12885426204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 112158642372666) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264484952) (lf 1103503963624030216) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 100615985504407) (lf 117656804900950) (lf 8560226073697495678984) (lf 100615985504407)) (node (lf 105565801316524) (lf 105564659515436) (lf 105565801316524) (lf 105565801316524)) (node (lf 122610245001371) (lf 117660629778496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 1130496975025029142) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454617) (lf 100065759150134) (lf 747678907909849108) (lf 123708011454617)) (node (lf 125908377182341) (lf 109963242962996) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913024035) (lf 8412724216084984234060) (lf 6913024035) (lf 6913024035)) (node (lf 3522881) (lf 1130511269615927332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 94568201674796) (lf 1103509465208782916) (lf 2483200005)) (node (lf 783720904639398026) (lf 864785690750451740) (lf 855775194571587622) (lf 783720904639398026)) (node (lf 936861435992506508) (lf 9150566945342316298294) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040902830) (lf 15033253984) (lf 16040902830) (lf 16040902830))) (node (node (lf 14026940553) (lf 100064887291958) (lf 5903651732698609958920) (lf 14026940553)) (node (lf 29140480991253) (lf 1117004865827602460) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522516036) (lf 14630469690) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007229) (lf 1130494775330652172) (lf 2007229) (lf 2007229))) (node (node (lf 88520954912905) (lf 15436177510) (lf 666609716570521612) (lf 88520954912905)) (node (lf 1581121) (lf 117659287601196) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 126456722931776) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211553) (lf 1130493676758532122) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 1245242) (lf 693636811892932630) (lf 12013838499)) (node (lf 1468229559387799618) (lf 117659824472116) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 128108474425509) (lf 8265105231896812109908) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293515) (lf 1103486373450989606) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 10201686122) (lf 1103509466014089296) (lf 1368199)) (node (lf 95119232770189) (lf 12080021532) (lf 882802289893998640) (lf 95119232770189)) (node (lf 14966989007) (lf 1116992771199942710) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 16643981418) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 963875882433953856) (lf 7231862342004387381256) (lf 12013723795)) (node (lf 12282388631) (lf 1117012562409111580) (lf 12282388631) (lf 12282388631)) (node (lf 6376054867) (lf 136347495776314) (lf 6376054867) (lf 6376054867)) (node (lf 3252619) (lf 1103512759985618956) (lf 3252619) (lf 3252619))) (node (node (lf 119857371897994) (lf 117657945423900) (lf 7010528436916257636364) (lf 119857371897994)) (node (lf 565315) (lf 7527091336166825705524) (lf 565315) (lf 565315)) (node (lf 122610245099679) (lf 116561655005256) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260715) (lf 1130534358689366042) (lf 3260715) (lf 3260715))) (node (node (lf 11611185285) (lf 963880281621315656) (lf 6272613645666841002010) (lf 11611185285)) (node (lf 48933703852041) (lf 1026919679543509044) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526567) (lf 9150611997831264501844) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 1103478677137915946) (lf 3440987) (lf 3440987)))) (node (node (node (lf 42334217805837) (lf 9329000476) (lf 5534653800828964536328) (lf 42334217805837)) (node (lf 12819226795) (lf 109955995090972) (lf 936856480538820676) (lf 12819226795)) (node (lf 123709085573321) (lf 105561572507706) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 1103473177297993736) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136316053) (lf 13691347020) (lf 792708307113869320) (lf 117110136316053)) (node (lf 1482905) (lf 16643981340) (lf 1482905) (lf 1482905)) (node (lf 66526963769429) (lf 8412634137495366893632) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 1103489670777962516) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 94568201568300) (lf 5903633724897170210836) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 98964502691892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401054597152) (lf 9150611991234194735176) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424567) (lf 134700912541728) (lf 3424567) (lf 3424567))) (node (node (lf 15503581351) (lf 981901277200597076) (lf 1044919782925336602) (lf 15503581351)) (node (lf 58829979623499) (lf 12214288438) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608659657) (lf 9150593984532266614870) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342697) (lf 1103489672657010736) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p38112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d343a653418d5e4d5a371c6db26c60b4444b825f1ff21b8c36b871d0e9a4d647ee82e71e6e4d0408946e3a6ce088475486e31f161bd4031803302823c429b3c6e31f160a740d086e326cd4d8e37193631f151b8e37182211d511b8e36d889727320a0c7ee8265202e4abc19a833f0dc54abe36d889704be3fe40da82d126fa4aba9cec28d25c607c29cdc8270e994e6619e82ef06711b6e7708897271a0d3c7c59399030e060c0bf90771e6e3d7c0b384570db6024a9ccc897271a4e5e13c939586960ce29c9c8290e554e3635a826f04e601e413f938e853b225c35a80950132026c19c829d271a09bc9c8c273271f06f4123538d912e026404d8339053a405c19f824901724d3c83252c7883a1abc219843120864194225835f07864e2483b84630ace15ac2b684d5258d4e2e41387a8a713112c049870b0e1e1b5c36f87c30f5a11c429b83b6a70f20a4386434f82f209e41a783388f7b1cbc40487bc8db7034436d534ba696059c03a8ee0912f29147fc8897202e0d2c19a82d105c23f740da821b044e07c47da8ea9270b1d3401a86d70dea018a9bcc179069a0ce244bca451ff2225c1258fb5049a3b8402780750d5e022c04c934702be0b4417182e11ebe3cdc7ee80d1036a4de236dc70b0e1a1c3c36b86db0dbe1cf439587210322055429b8114a70705fc99f5381809e022a9bfc0d502511b8e0c787430dc61dac149537d83e21d3436b86f526f24dee0008062a6f3044c9bac1f126e71c8c4048752a6e3044c9b2c06326ab1c749a6c8270de92d0e39f871990521c62521c4e5025d225e44b86af1689225e521889716864d9419f9355013602bc13c9017269a4d9e1a68f8aa6cb290c19a82f512fd2d0e333865d030e060c83b8b431e6d4d561a5833f202e4dc40c39354968713bc2708b42948b01e49b24a43a6ce0cfc5228a430d5e4dcc83b937526ed4dce9b3833f148a290c9b9937785c60cf29b9c45704f24d4c80b536f8862105a9b3d367148b290c3578f37148a41dc9b98339015e09fc2b58ff909aa4dbc9a0c0c901a24d029b9ca4520ee290c357833f26e64dd604d80a1015e09e480b934d269e3e2c95d9064a6e7290c9b852db80f64b6a9b8c2ef06794dbe19a833905a20a0c08c8fdd26db1c940da81f126d71b9c3aa4a458a8a14d45228b4d0cce197427786211679290e333865d0132027c0c3818302fe05e483b8f5f1f1615149a584ef148520064158800a6d31d5404986e70e254d9e1718334a6b71abc9ad536584fe090a9b1c34d06694d86357935f80ee057a9acc1b503e14abe1718f36948b4abc19a9347148a028405580af04f24d6480b535d8d5e057a9adc0dd02c54d6619f86af269a3e2c9abd34f20ca4aec9aad07708ae4d4e14680930eca4d46413870aa69f0a343b286d70e16112c049534d8d5e0a343b2876b0dae1b8c38587430126115c83b85670ada064c9a5815f1ebd291695793470d5e199432a833d013e02b40c3817f02f241dc522905508360d9c2e182230b8d29167af8f8b26961abc2888a44a69705940b38f111dc24d26026808aa68f02649a2c09b06794d0e33e86c925561a7a9a0d33f1ebd4abe17192aea67f1abc99ec07702c54abe83786670cba3cdc27584dd167d0cde33e92ae866b0cdc05583348f0319dc1c6853309951bc63788780a61f4c3c3c1533b89824ce63e886a30ddf1bbc41146f38de620b299bc3150c9e145299ac42b0af54cce33f85f50d3d4cc60a7816ca65f1f4415286ef0eee0b0a996c0e7028d4cae33e86caa60f4c1c3c1532985864c9e40d877390561dca992c81b0d451bb640e86ed0f360d0a379c6f310321a8a991c64f05854c8633e86a2a63f1bcc3cb531d8f9e130298dc4990a294c6634486caa62f1bcc3cb8344a62b0d1416e87970ef720bc3bd5313831a0d123bac775068a1bb43cd5311905a4c3e4178770a61b0a8c161530b80e20fda40ac8150ca11f3e40f87cea6131f2c3edc82f0fb54c1e4178818a60b1bb43bf82dca6071cdc980c81f0ee94bfe01380290b554bf613e8240a5f715dc249c81d103e1fba244c489013a124a97cc6750b854bde344832705b54bd627992f3892e12fa164c2c901b2040a978c13325df035408152ed9b7217c46d852eba5d60f3488e52eb87960f4488f52e980064b9e0f992e5851e4b8e3a688270ec94b8618d86c2827f016c05d813f00e54b7e3d792dd90121c8a0e0c0a3015200b20dfc1bf038219c296dc46308354b6605d81770272068296bc467016112de06d84b6a5ab14c422052d3889211d23f2c8270fc94b4629884448357025c05281a6834b06ac04c81a4a59f1614966c45f09214b2e05581a6a593030414f52c7876e4b1623887a92587209c3e152c184f61912276c4ed0cc2139a2c5c58b0b121b0a95fc5830b021b0a95ece950a223a8295bc67903c617222b2c07b06ce4ada2b0c565015a158295dc17b0b0a117c2b352b980b602fc1f48072a56f10b422e8412847f070c11f47f790561fda95ac6670cb24ace29886c2a56311fc24380b0a55f1a84956c6c925572064954c82f10590576071815ca54f4a9c6eb84f51bf94a9e27c84ff1b854a9634186a2a54712a4255802ca5434a8431281e317c54a860f081e316094a7e155832306254a760e1827d04094a6e24f85129a37346c27c84fb19e1346e67685031a35) (ReplayFast.packedGroup 6 0x4b9c124824b148a3f9a373c22d0dbe503414e86e30cca19742f693471f4639f422c85d70dce3e9c1e78d810c16188472546e79cfa1abc9b785651d761b6c373536787a6412a9a3c29d288e1b7c9a3863114754d1e0d786e30cba19942f681f30e9a1b5c3b29385271a0a3c9fd8249148a3a12518c03500c51b7e371938d280e503451886df0cba0a7433285ed268e5124a2553478dc61974332829d0bda513236fc29d268e1b7c7f38fc900f209fc1218247067209240d693668dbf0cd4168829d0cca19742f6944f04fe3ee422c85d703ea1d4436f88070c6d513e357807b0cce197419c80ad030e106c277802b048e51447dc53478d5e3ca478f807b04fe091c19c802b015a106a518d347281a4e34371829d0d5e199432e944f00f617b45188fb904fe091c015841b05de514e056833c9463511c2eb8a30a8a33fc42eb84e11c0d513e7f38fc900f209fc1218247049206b4177833d26cf061c9b3845b209d51362eb8e56a68f4e34371829d0cca1974a2485e5268e512e7ec85d11cad512614e86e328921164a185449a71a0a749a3c459268d50b61278236a81b0a74a06942d08aa4d1c9c65447860a511617a8334a68f024c385870f0dae1b7c3b28751268e4d62a21d3270d415036a16829d08aa503452280930e1e1b7c3a8943f1d0a08b41108ff51f26174ca20c1af03e550fe049870f0dbe1d4438586d70dea4eb47c980630446000c7fa85d303e550f60bf9360a81b0a7422a940d271950ee3ad93c7051d50e62e98e56a86f092c75d413f808e04faa1ac03300c54ca699486a0a85b0a74371938d285a3ee430e845501261c2c36b876505260cfc19a943385ea28d2a18c22d04463a049d68f8ea85b115403c827f2857090ca06c24927b1501e0c19407281950962eb8fc8a81b5034a12942b285950be4148702a85b1b8c14e85d11fb20a743718459271a4f6412582231f1d50aea0685d7053950a61689358a84f175c7a15425a81a0a7437194238bae3ee29a3c2d1268d50860da93ef283f08dc3a7941d90521d6a9ddd3bb0ea1506e7c7804f282d506603a94178172022a9f0d3e11cad5036a0686e30cba19942f6818326b64e34a0b8f4327de1d3436b876527f5505e371865d0cca17b49d9541582ce504e049808328231c2c4138700a81f0f4c7f7540d8306501c371865d0cca17b40c1935b27663d12a05c255051d502603a804501154ece3578e2519ae053c57b46e780621b9c03381f30dea002c36b87a907714dbe22e936e8dd71ecc04986eb0e291b9e3a687550dae1b9c37a87b12765501e13f9376a80b3a1422c940381261c2c38786d70dbe1bd43d693b3a766019aa00c8170f594ffe12f8242a7fb1d543f487b0a7f7395c66b8233051d4fe69da828ea7e74fcc22793f79cae335c11993d8a7eb1b5c3858092a7e71abc7e693ef08b21d5437387b107720ef41b184d5208e118c2b553f1835a091a9f7c1b503e54fb622f84590d5e4dbc80293eb8ad613542eb8363077d4dbe03a86af26dd4ede0f880d1276e1d4a9f0c23319ad4f5e1b184e1077d4e369c68075053a11643718fbd27c202ac049870f0dbe1d449eb90130ba607cc0d681b5048e3f829f0d38d00ea1b8c7de93e105394fa622c9368a7cf1b7c9f2c70f01254f8e2eb83b8a7c31164049870f0dbe1d449f082d1067a09fc7f081b503e6174c80993d7844608b49eb53e183e24d640d68fe104fe091a9c6c29d08b21b8c7de938d148a3f849efc093036a1c3c36f875127bb175c0f9535b80ee4d6a9edc5d707794f565a893db16a54e8e5198a3b0c6228d2371c29d27461b8c9ea53db8c622d629ecc0930e161b5c3b2828ea7ab08241708215066a0cfc22c93d727aa3aec9d68e68a7af3e5c9d68e88a7ab09349a953a38dc64e345228283053a0b849d1833ca7a71abc227845b1fd64aec7f85383819203449c18f44a7a3018c0008112a79f113c9a953cd81024f2e14693c98e064f1e4148766a78b01ec22e80b08dc7082437153c3a77a024a9dcd3b901254f0640b8720a77f35346a286311a7d4ef639093bb902e1c3a9dcc711276f4b7408953b58dce1db29d9c00507714ec603a9348a75f209c38e53ad806a4eae03193a981264d469a886f48dc70a0c371805f0cca19741708205042e178a9d3c4e102314e8e0c38fe11fe2116c049870b0dae1d941709347866a3e7e19f8292912f202439746e3802a1ad41418075274a09ac0fc934701151b6e7cf83c91cf90a7635a88970db601d4371829d05064e8c13593a58386091a9d1d36305394e862e583bea6c70d2c9b152e3a5c60a3214ecfdd053a405c13c9395112e1b6c12d8ff9030e41dc22b80930e1e1b7c3a89359273f0b449bec34b06690a763718fb51fba06bc44b82490d6a0a2c135936704fe1b6c03a8247003a0a7422384570162061c83b536781264d4c387833f0dbe0cd43a882d103e11b8e36d88970492097c1328ff9202e1b8c0c3907708ae024c38786df0ea24d9c7ee935326b20cfc1688334a6cf1b8c36d889704ca405c0c3907708ae024c38586d70eca0924146833f26c70b8419a46e38dc64d5e14192af85c20cf2371c6db112e099480b82211d52097c7fc8fdd036a1b8c9b08f5f009e0a7403a808d04924abc19a833f051a4d3c3b290650dae10dc21886d50eb2410c82a8235006e0d840a5800ca69b)) (q (ReplayFast.packedGroup 6 0x4d620cdd43d1e964c7c10386b50d62311c7a18635119a0d6c177819a988f3d2c44793a51616311c58b8b55064a0bbc58e4c478d6a51a2585cf4b0d6a51a45854c3b982631e2585cb0b162d2336103931f111e07bc31a833f05de0c1c18288cc911f1ad403c807504de223a0cdc6af02ee05ec0cd8f131eb20b546308c3b0a76311a466d31f1e8e081c466947a928f209c3b2828c919b233498f943d1e96081c35a832905aa2d544a38e631e2604a401382471e8a09aca10822303c23d6c2f88e4e919b4c7ca1e8f4b040e1ad458b88cd17fa337c16a8f130252009c1238f4504d6508411181e11eb617c466646359e864c7ca1e8f4b040e1ad469386351e76512c6708b17119e31e41938bfd28f21d4417a88170eba08e47a28247037a09cca3ec0b50341512e31a8f3b1a4e50f4a25805d1e864c7c7a38f4b040e304c168947d064a2524a3c87550fd21c4c04984470162190c0618f5f089e3d52a3ec8e728f70a343b488170ea251e69ac81f127e23d1231ad43d1e864c7c7a38f4b040e0d0463c8d49051a4d4c1948769088e205c3a881f50c8618d47af4d27a87a512c69381771e75512e7a18f4b0cd2197478982e905aa304c5fe4d27a63e3d1ca1e8f4b040e1abc334865d068231e46938d4918264d4c1748547030a3d62a1ed31f287a512c7a35477a74a51a6104826aa63f081c98f944714694c7e66e931f1e9651a41928e60a63f3374334865d26b6083c174931f18260a64585cb5506522c2a609cc1306460ca46a44c1398c20c94609531f8cca195410d82290b8a4d6c334865d041e0ba47cd902f28d24c7c2da8c4ea63f337414582ab263e0c52a34d4691a894c7e1a1931f0f0551a614c8b52a7330c9c5fe4207840e33725b3d327058126ae11d875d102e1d444cbd3ef055f172c31e421d8d0e14fc3654207840e51941248a4516ce08743c1882f0ee21abc9cc944702fe061c7a28f5928d239d451b89ab14320bac2a38997275a317a103cb67055e08743c1882f0f2e081c7fe821b1f360d0ca3c420796ce0abc7a5935b1e4e092436b8fe3043a1e0c4178771049651bc77e80cb040e317e15282c096cf0abc62f8b669a6f08241078f9b04963ff262fc2d118be092436b8fe31a6e092c7fe82271d1a4d840c0902b08ae4eb2a38d01f08aa40ca36bc0770dad34de03b82491f36086c7fe94711d9609347f181bd0489317ea32817f06792d9e15582d1055e08743c1882f0ee209247a58a45066a3d14a2382fb06963d1c12582c1132d0abea3b82ae8daf0914121802701564cfa157c21d0f0620bc40c877128fa0abc1928b66855f1b5c190824912920abc9ad8f4528f62e360d6824496cf19543328b6705de0bdc1758d491a8e2e3433e86a1058217bc0e585c51a6d2d9e32a866518c2304c5b383070582317c0e581cf0cfa1a8462785ef0b8951f636b8321055a51f210ec21d06421b5c18c82ad055651f6152947b26b60abc1928b67171a0bac609547b84921abc7a28079048a090c01581c3015e0a0420d8f431ebe3d4c0f8845526d151d638980928daf51d4a3b8e61064a51ec104821b1e863d1c9ac86d70e9951ee79f824b1e8e51e632a86650452171469b8c13189e073c5b34d3785de0bac5c681cf1a6d51d6a3a947786523982a3ad35b00ee0c8435a86af0cd2197435882af064a51d4104821b05d2304c0afc35b02ea057aa3ad35b28ea304c18289aaa8eb195433486650cba0ba417782170b8a18a469b42af8caa19a4332865d18c20ba410482170b8a18a4727421d862a0c5c15782ab054a081e103821d287a39d4a34c22704423d1c1258f3e843b0924746821d289e3b2a10ec251049a3e6c10e8ffc840f51a41038f4aa8e705d49b0535b82fa4d6a103d46d0492018c37a88270e9a4d647e094711d9609441268f9b040e3ff2a38c0770d5e057c0b080990026022aa37c07728d71abca35546d80ee1abc0198efd28d7035c0b05469a8ca50f45b383390306061c7898f5902261c8ca33c8090e22115c0494b6785de0bec5b35465850e518e13c86dea8c30aac1948314a8bf02d49d8545d850e516e2308642905b20bc416932aa8b33d1430e8f52a57b4af473a545788ce190aa2ac461016108967dc81f503e217540d78ff5044a3e4a9d3c5cb0c7d4e0e7f89383274d51461b1800ca6ef060c9bb544f816650229a4c099013e4d22773d44f1dce3ab40b28eb29dcf05ac0b38ee6a89f3bac79d81691d6d512ea258287273251360568642a8970a2c36f5449817606829c2c2a5270950fe11b943781264e1c3ad53e1a7c250dc76154318062018aa06c0310105501e0da85d703ed4fee2eb81f4a7ef205c3a853e184aa09347c9538d8e824d1e40b86f89f63024c9de81188dbf1b8c14e86650cba4e34a0686df1f9217b49a38fb908b250c47ec85d127ed1b9e049870b0daf1b5c3b282928dbf1b7ca06829d271a1b8c332865d288e1b9c11185e51f62414c2e98a329f6308842eb8fb11cb64f5631993d8a70b0b049878314a5cf20bc3c14fb18bae4d1c72d93e10c6650fc74246e7a81a4e34371829d0d6a199432e86e70bca4b9c7d18fb1268e174c1358f9327c24f52973c6650caa171411786b525ce4d1c135807b27aa092c12a8ec31fea175c05980451c96023c2db84331fc94d1e03d86af04fe091c015841b015a4e62973c1af284a) (q (ReplayFast.packedGroup 6 0x4dc4132818b021e1b6c0c4948301563d0c7e080d1279e52dc73187211d7e059440b8ef30f1e4d24a608fb905a70c3c19542658316043c36d81890a6a520c055940d1e863f0416c82d3296e3afca5981651de64d24a6082650db63d0c7e08fb9061e092477986b50d623ef41ad826b059a2dbc16187790f4220dc63f935308b21b1aa60c249290a097c7de8f8f297b00d4146806329734d1c3b454b3a96e3afc36d8f43290602ac04f818f29661d0c18788091f721dac121948504920a347de54b78db63d0ca4180ab013e059c0c794b30e860c3c4048fb90e0e090c12480310101099605680ab290a09947dc8f8f061e06c4a5981651de64d2412482350c861d6c7ee947f90521164a3f54b381a252dc0a9540d85aa07f40878099013e5034a5c9023297a00bc0188035006e3b2c7cd901b0116023413282490866525c80f844926a5520e04c809f067e520c168833529660b54a0681fd2972408ca5e802f006200dc765901b011a10cc80f8449297f4ea403454bd8db63d2c068818b021e062435986af0d62019437a88270e3a045426a85970ac152e6a0686db1e9603440c5810f031202b404f86af297a019437a88270daa1c74006811506ba135420d8561203e15b4a5c54bd8132027c0178031006e3b2ca5d901aa9731b6c7a580650dea1be441388170daa1d04006819106c252f480d41fd8156027c0d681b503f950361e094b92046503480d83db204d52e61ef9026a81b1b6c7a580d1015a0264a5c81150e3a209c380873d297a06442b6848b083a10dca068ecaa97b026404f816502ce3bf4765804d297710dc04654b989ba409aa5bc6af0e5a1cac40b88290e421cfc08a8191296b13542b68560a9670cfca4182d1066a3f0419183270db63d0c0c58099013e1acc3588a8b02ca059c0c68ef31d7e332c026808d1fa2165c21b84811f8a0f6c64554838db64dc47a193cf0e462024388948301255276018949ca907115c7ea81871f820d04a418fbca95f172c323549d82ce0202a33cff904b23ed2772c647202d1b6ea3384570db652747724eeba8de3baaa33c6db1dca519ca4ec0930e1e205c390949ca8cf060405680ab08b21ea632190768db73b94a338181015a02ac052809f0d5e0b4436d8fd528ee3fc41048fad006a06c49d680630dea209c3d486d508a2413c20d802b06ba0d9c102800d207a172c08883c907751b6e36d9467295e115c9d554af806651bc77946db88ae1bac36d53d786820a4a36dcee527ae4eb410480ad013e01843578fa308360d741b384e10db60eda7c9d47704123e4a9d0c0ad0156029404f86af203e106c015835d09c24e8410253d7a8ee05240af93d70c3a08249d68f92a7af0b4477293ad295e172c9eb54b184123ed2a57c0ad01560294102864703763ed2a56c3c9077152ae2b98476a8d71774323546783024d6ca3594671e62115c049870f102e1d44a52c0ab013e4d640f893f11e3d4f46055809f26b207c49f88f68a6e34f443f4875503e2001c0019370a8cf51ac0c080ab013e519c9e887e90eaa4d640f893f11fe14f4637e872527a1519ea33946b29494eee9dd81f4a953190c7c554a78d5e31041928bf4a94b1c8ca4e54a381260cbca50c71110121e42a4fcf6904b23d8aa4ec09f0d5e044c0648160a8d751ac772546d8c863cda772d35b03023cc422b80930e16209c37a946f286a3b92a35c17f05aa51b403186f5104e1c740bf8181205651ac77e80cb2937138408a549988a6024aa35c09f28d5525e7fe82d51e455256068830f05aa054c9e79493a7821cb2a48c75918f14e1e0068093270e1b623b0c713046a1fa43b0538f9f2e3f8403c938ea91f0b8c9be548ba9163d7a12cc1bd04b152363d683b6a9170c3c7fc5489883640123d3c8170f4d521e13a8fb88f671e543d9548580ea096c1215483888e11647ee948184f6190aa08d411012551fe3868092a587024c23b92c30e1551ee7f0830f1ff951de03c8c12a8d3311c1a3425980f20964122544ba71a063aa1ecc590652396aa10c6650cba17a2777c03100663bbc75682651df1507e9a38704a79f034408953a5893e14dc28a53998a6e38e29c0c17f04f20ce2466c8cd01254d761928342a6a310dc82e531f90624c5e41587849cc7063c08993c10e813526404875e9a4f1fa4384426580ea02dc1329380988f1f343cd4c13838609f41234b558fd21b92585cf310d8a3cda51bc093128f4d4403248cd90121c42377c6ef0fa1223e2498578903b19f435047dd90561f723c1d3170f051f3640f881c840f20ac3e6419b854a0b0a0afc207263e50f40cd815f1ffa223c05580ad030240ac46686432065233622d93d8911f223c9ae4635845a40ba0fec2471fc5057e9ad888f0d6a1abc358863503fa057c61d41fd911e1ad4334865d05d207f49d2820905de09ac4664635911e1ad4334865d067e23343ac82e903fa51da0cdd43d1e9618d40cd8759867e304c9cc8ce08337081ca1e8635263e3d1c0cd8f4516163d0c0da8237128e1d620cdc6b10d6a4c7ca1e8f4b0c6a30ec1ad830503363d1c10382811ebe28dc3578c468c6b066c98f8f47287a3d2c10382d103fa3d0c17782f50c6a0a047af8b551e760d0422c935296ab3d7c7a386af19ba2d546a48c478d8a3d6495d93cf1ea92d561928a36919b2c5c5aa8325163918d67a281b5283e) (ReplayFast.packedGroup 6 0x1d9435886b5030605dc1ad81f105a24d243628f7d26823de428886f8a69302ac04f8fe31ffa090c124828e9efb1b149a083411efa1be29a0c45b0d5e34b43738f7d8a22401279ac189030605dc22d86db1e690cbe0c4818302ee332c22d86db065e3cd67a58f3b1e8e3c261a086e69997116c36d80ad013e1abc665815f1e863c24a2c809308361c3ca13835d06ce205c7a787ad29593c26055809f1a4f091c0d6840a9997116c0c4817701261c2c41386f5065e332c518949e9997116c049870f102e1eb419785490e2220243f3870b104e1bd43808189030602ac04f8d270d8a332c2888fe704865214124949d1da1349e055809f1fc6090ca428249293a3b2a665c54d0ae23fbc05586af290a0964570816714623aea391c6af1fc63f9c36285111c4d152605680ab013e1abc20d802b06ba0d9c1238fe50e3a3ee2197c45b01261c3c40b87510f5a1c3441487b90eb61c2c4138701031205dc0c180ad013e1abc332865d065e105c20d85ed083a0d742a4836726de1c8c3d48fc51d7e00dc0b380828f53175c9f747239ece3dd438ec5d72959152604f80ad0d5e06240c1817708b6024c38688290eb61ee4197841b06ba1c3c40b87ad0a923d9c7be83cf27c515260cb818902ee1ac43598593013e1abc056818308b6024c38688290eb61ee41978417083a1c2c41387c30a921b141878cdb199615cc384c5d71f9915268118573079e11c2197c45b04ca3f040fe901f0a22187419742658d8a0c3c30a8ce08313065c0c48f1d1e62099422b94a71e6e102e2eb94ba865f08dc315840a8657050408241978312061478e81871e4e05ec78b80ad0156065ca3683411e4609949f481f30ba608a479a41978312061478e8265015a02ac0cb81f30b96191c2eb8f3684cb02ac04f81ad036a091c78f4197831206140c38f270db63c4c78e81970e9a209c3b282650526525a132c18503121b6c7898f1d030e3c9c3aa87e90e26024c3a888170f1e1d7438480ad0156099478f81b5061e0cb411d863328d9099636d81851e2605ec78b80ab013e090ca428249293a3aba0cbc0ad0156027c35794a50eaa1d443f488170e261e3c049832b061e3c7c123802b08363ca422a946c831319a432e810f04ca065c38e93b706420ba439182d526920344190810f0db63c240c487a9281a06bc0f887550ea21fa440b87130e4a1e3c04981190a920cba3d4c3210db60624807835505b2349c5f5472384ca065c38e93b705aa043c334865d06420ba49a494a70e463c243d490769e130b549cf93488f533c247f8830f18061ea45fe4f09815a02ac04f86af048e090c015824908364d4c22a904e8e470b54a5393490db602ac04f87231e124d04362845b294551e6a508092a6834d04a45824904854d2636d80ad0156027c9a494790ea2205c3c7832f0d8a190c7af540d81563c24187938f06aa0b640a78a669e131abc7848bf4a76f1b6ca418f4b04ca065c05594b3281a1c749db94a9294e40caa54c1fd021e116c3739497295252ee9b481f2a953174c114902ea94f02b40558642a90702ac13286db26f23ceca4180ad01560d2ca5394a8a96f091c7b454a78c5e1b7a38ec2650db602ac38e94b3294e3d2c9bc8f3aa96705ec0c38f70a94f02ac132871d281a0cfc0cb948303fa529c0f987550fd21ec4a59901f08a651d2a59c0ad013e1abc20d835d09c2115c1df54a7815a02ac2e586470bae40ca409c82b102619429dbc1fd276d520e0cb826501564de419a82d10e4550368159351a6f23e0a38ec19704ca043c36d86690cba0c8416a82e9294e1d6438e9349273e1ea49a88c028f5302b4055940d03ea1d543f48713012618cc3d4540d815a02ac2e586310c8e41da693c0ab013e0c3c0a78ff1048e090ca4281ad04923b6c0f880310102349c3aa539f85aa05ec391d3cf0e4620243a993d0a6933d640bd8f3a8e3b0b54a53810f0cba199c29a939f26920c9438e53498db64d2426d8f56a69314d4087865d0cce4d229cfd4a71e120c949a8c14f14f54d262748c369e1314d4087865d0cce300c38ec54509d22fca0cbc265021e1b6c05680ab013e1abc334865d0cce3d0c7b3937902f60ba47e08fd5032e1be42888fc9083613bc01584e1048e3ee41878bf3064e32d237cc6af294e0c8c1938cc2832f02ac05681970e390b663578c0d1a5a0ca4638419784ca3d9c0bd8fd501564de47e086db1e861b1416c8fb9061e31fc0cb89c285b309947b3817b1faa02ac9bc8fc10d8a115c36d8f43015a027c3578247048600ac124841b1f921444696835526a63ef2132c2650df24e7ca41826505b2061c7ea84570db63d0c9e193ce8edb1c44049471d8c863f7237cc265015a02ac32186de85b3061c16c871d0e821d0c40b88090df21c843b580630002045414984e1201d1c7616c8187032a1db438e88270dea1d94031802f006200dc149900f0ae6026404f8ec7200252ec804476d831e06549a482d9030e1b6c04c809f296603440b38f09022a1da43b6940d102e1fa476d8fad0df21c4c027808d00c601a4049803708da4d4481e54b39eb215c47ab534985b21b6c055809f14621bd437c8827102e1c743a08769032a063c7848f47051a092412582431e893c260c380d102ca059c08a940d201e3b6c784828d04924d22a06c6af0a6e14fca238a1e85b34e7c9b8426584ca)))) (q (q (ReplayFast.packedGroup 6 0x40dc22b94a18792500aa44d0471f921134a41c1b526f30abca5d4f27a8b63c9a798c079048e00749bc4f27a95a5164793851100324edc82380d1089a024c385870d104e20a437a87c30e561d6c0a98643208e028c04e83cf19963cc411a4f27a8b63c9aa09c24d16214de635a80790486091c05881bd29413c9e02e80191e4e52b43218511208e1134049870d10521d6c395870b104e1f0c37a80a3013a0f3c66582351e62054c9a8c00100c93cc635982491e62022c048805108793cc6823844d0d661104768807f193e14ec2384f27a912520a00cc14f02a2504c00c8f27050e52a48154f279e62055ca54902b067a0ce4168833f1cc64d4200cc14f00323c9c235937904f60a1c1408f351fc6115c7fe8031049a5044040549d803e02c2793c0190d661abc793807b08ca105c20d841d06ba0d9c222807d29664de6a568f2780321444a098151029e055c9db901f050e0cf419c82d1067e398c9bc8f7880331444357830f293a007400c801f014e02a41238f26a8270544a0994a9294640aaa54c30f1fe201e4140949f048e413c0d681bd1f5a00d4a54945b20b952a6224945181261c3441486d928a1504e02e949d0a22053c3578457295211ac230945d1e6a504c80f54a98a220174a4e86b30d5e52a403d8465082e106c20e835d06ce111403e94b129670a1c9c48f34a9631444a5494ad88ca190aa54d4a3203d52961438642a9470a1c9bb54a1817209caa4fc0790502091c01586af08ca106aa4ec30f0a22053c357845729065224235846128fe3f9c9e9941380f6105c018841d2825522622b851102ae1acc357942d00f6119420b841b083a0d741b38445016a4e2405882811fd5520e22b85110d5e5164235846128fe3f9c7b493d300f6105c018841d282951fe230946d8502190aa2cc4570a221acc357942d00f6119420b841b083a00ac1ae8367088a01f49c493d30502091a9c4c3cf271150b67f3904700f20a0412383cf037a3e8c4a3c093006a251aa06d07709c23cda6fbc6670cba13bc3578fe31e3e3fc47fc84e10d8a37da9f1cee126de419279ad02b20463b2c2888f34a7a73fc47618feb0a224dbc7f347158e2a024a69bc30f0c3a1d6469b53b79e62144479453a1902e1b72585c6af2742330c0ac80d116154e86a45830f1e3e3fc436284e10aa14e7e20e84169deb3da40b28ef4a71f1074238534b805e019a9a4c15f28b23d7a7c9c61d08190cb601b83c900cd055e0ab820f06593c9e20d8fe68db715cc961432d865a02b405586db08b2190c80b4ee582ce29fa69bc2390c5610223acc30f0012002c0ac840504751b6e19680930e1e205c3d680ad013e1abc36d901307aa1d641dc835d06c652223acc0ad0156172c2e88ee48db7085c0ab432d815a02ac321832c8a930f54a01432d9a6e1b6c0ab94770dc63c9c3ac815728ee1b8c69b86db0d6a1ac49a5845901260cb43878f3b1ed20d6c40b830f18fe31e43d6861d0a910cb60bd8d3702ae51dc3ac934b01261c2c4138765065a1b147f8820926923eb2196c15701261c4440487910eb20cb438588270dea4e3c5188f92a71f0c3c0af823326a54d2e0ab94771f163fe40bd907708ae024c38588270eca52c49a4c24b05191d660ab94770dc634dc36d80ad013e1abc9a487591ebe3e2ca45817702f63cdc83b80d108ae024c386870f1052205c39587ad02b2144482a841b06ba0d9c27083b70792410a3acc6db02ae34dc371947726921d6430a934a8a931164056809f0d5e1b14318854902f63de420d835d06ce0ee41e48f748a9302b404f86af209e106c1ae83670a914d2e32e86671ed23d149e9817702f6024c78f8ff10e1e034436288170e4213842778119064632d23acc15f0eb20b449a58f6927a605dc0bd8f1f1fe24d060689340a6970c3c9a5947f0eb54d2e1278238a69351dc793d4b31ee23d2c8198fe3205605dc22b8f270126034438688290eb61ee49a4861d0a221034005942ca693115c049870f102e1eb49d082d1268313847d84d378d621ad40c58157015a02ac32186e306b651dc36d86af268234dc6a68d2918f635141198ff91e8a3f8c3628151029e0ca47f881851cc63c7a69bd477068234dc7f1534182ae51dc05680ab0c861b8c35886b503160d6c36d934126a6353463d8d450c66522c8195341868240cc22c93d89efb116422890549e6b4dbc80f4ccb8006019a588c341061e2c420abc0ad0156190c0ab432f9e8a07f60da94ba832f02ac04f81ad036a52da0c4c30f196d055e0c481770306065c055809f03fa3f747c5903320ee115c049870b104e1bd40ab8ff9048e06f45188fb482af1b6c7af845701261c34414875b0e5602b404c809f0d5e0c3c0da823504924d2c0a98157001200042889055082e106c20e8367282a410c77083c926de4e2483241fd8312060c0cb86db03fa3f548158f59065e3fc41878459065e3fc40da80ad013e1abc049870d0e1e20a440b875b0f5a08ec30e904f08360d741b385d70a9352b481e432f815a02ac04f86af048e00ac0d6841b209e115420541fd831205dc0c186b50d5e1ac422d8ccb06b60cbc79a80930e1e205c3d6854903fa3d9c7e08fc91f7a1b149a041fd9efa1ac435a818302ee0d6c055809f0d5e06b40d781fd048e4e3c3628f691fce4d061a085111a593df622d80930e1e205c3a8870b104e) (ReplayFast.packedGroup 6 0x1e4049870f102e1eb40ab86af0bae0efc26a856b0c7302bc12381ad29750ff603c827504b23cd41218247049206b4049870d10521b6438588270e020ff401a840b1f923afc1b1863887fb1c3441486d90e16209c3808fa307fa3aea31cc6390101534e049870f102e1eb47f38fb9299b055c35783630bae0efca6184d51fd6117c2b553ff80324f9c82a8f7d1ff2024c385870f104e205c37a87ad27fd532e26a8fb0a7ff0d8c9ff94b187a641ba9ffc07902ae1abc1db806709aa00c401a856b1dc23ed405793fea8cf1c2c41386f51462519aa50c2850c854f9ea4293e6a93b0b549b8548588a2112c7f3947f208d4f9e049870f102e1eb49f3542d850252ba9f3c6af02ae119c2b584d526ee0d8c1df83b70b960f4c32382811fdd4dde7f3947f28591c26233948088eb034416a8fb08033006423a870927ce40f4815907726ee11649ef503d861e41dc81e8459280633943188cdca8c7107423953e7803211d483b870908b201ec7f88c131faa175ca01903d8d5e0f241e7903d0aca41729d9c61d061e337266ac5d119a94e7e7ea90770cca19749cbc5ed271f175c66a4f3584ea5212384c475209e1c2479a902aa6ef3f549b186e29e6b006436f8f2782ae4e5a384c01908ea41dc22a80930e1a20a4395875b0f721c24a3b8d371fe11c2600c847520ee1154049870d10521d6c7ea87091fe2187418781b504751c2623a801920ee11540498709201e1c4e03c93d9049209140de82571f591c2603c870d10521b6438588270e0211d413a94850486091c76d8249035a0ff601894c901020ff431cc14d001911d623a80190c721c4c384807b08ae1abc049870b0e1e209c40b87010f861eb479386e31ffa1c7481193771e69406e126901a9e4f006422b84750c721c4c38480930e1e205c3d6870b104e1f0c0ab827720661c749b190228e3b01ec35783cf08ee11cc29b841d076e0d7420c4709861e1c7413b87088e3b1c74384cf270e114e0e9c784188e13115c049870f102e1eb438588270f861c0480b93830e1233929c1c07b0d5e4f8c8329377849a117480dd39f29911c7679381572066115c049871110121e4438788170f5a1c2c41387c30dea017c8328709079e0cc4168871d0b9608140dd8fb5135700d4033471d879e500a389c0190c7211d438989ab00f61abc057841b06ce0d7422b80930e1e205c3d6946300320a747e0871d203526ae03d86af015e106c1b3835d0462115c190830f0512024c793870f102e1eb432e86650bda115c7ee904313560f242a283b68e2711d400c93770e26115c14e80930e1e205c3a887a90dbe3f02389c01908ae11d49bb829d01261c3c40b87510f5a1c2c41387c30c72055c81993830e12024c38992c782ae4e547e047138e261fa440592c6a7130b4419e503380f61abc819538382ae3f3481181b50bae0cf416881f6a6ef006431c8475061e3c9c7ee81b50cba1abc33285ed00f6115c049870b0e1a1c3c4138829102e1bd43e1875b0f5a08d49bb901729a209341b38ee1086610629bbc6af00f6115c0ab89ab0e124194819c45d018a527420d4709879e1c224d5ccdb0baa08a483d470980f61abc2a2853b076e11c41ae841d083111d622b8157135611d4a3b8fe305060cf416882e726823c7a23ac01913560a7431c807b08ae1abc9bb8475015e09fc20d8fc106ce175ca50901a88eb4ddc00c89ab053a18e4357807b048e00ac20c841d0836117432e86650bda115c049870b104e1f0ca65853b276611d4384429d853a40ca9bbc9ab08ae3f8c9c193e726ed4e0e31c807b0d5e02bc20b841b083a0d741b3938929614dde3908157067a0b449c193771e3d26ae4d580af00321abc31c807b08360d9c22b80930e16209c37a94cd29a30cb482154cf8c4611ca4d5c0190c72115c049870b104e1c044d594cd8d8a532e580814f19c953260188084a98f175ca0152c78bae18ea4d5c07b02ae1abc7fc8243048e092401581bd08323ed420e92c7006a021477046398a2226aca6385110c723f9c00c8264a96f135409746398032115c4d585110c7126ae22b8093003214444d58fe702ae1c3c40b87210ea2099480f833d05a24d64a5b8fc8a6f34154332865d26f126ae00c851120aa115c4d554c7a8ca407a9bcc5ed284a336a31cc0930e261fa4405905504fe09d480f90050d8a18e431293d89e4f1b1467249ab80f2304c1238fc9035a5094a5d426584ca415200cc6af00323c9c4d5807b08ca527c20d8ff106ce40f401b83c926f241749b78edb295a09ec142900f1faa09340da82352913019c9a3875ca6f3112c51b49ab9e4e0064827948908c2531c14282811faa3fc40da9379080626aa9bcc46126f1531ea2d9488a98b11442a454899e4e413c82e8449291202bc14282811faa520c7f854c388920d8ca60c3cf07715226793905d079e3c9c82783630892522482784490dd552de17393cf276d52269d383b8a8b3091c0de89471f593c9ea2c846b1e4e0a0414280af0142144400c86af2912105c216841b06ba52c431e85cb08ae4f9c3d6875107720f249f78fc4a9634f4c7f2803108ae52c2a44c281050a02bc7f394891f9152ce22b94a38baa1522a44c1b50c7a172ca5d854719c951667938285015e028428886af28b2522420b841b083a0d741b382af294552c61e48a36a9531f0c23954a3a712)) (q (ReplayFast.packedGroup 6 0x4ac75d80290ada4e0a371c0a90032055c371812b026e019401a8eeea58f024c38888090fce1c34414872b015e028c00c814916165034a2c824709c206b42058f1c9fa31c3c40b87ad0e16209c37a83cf08964fca520c44b1482024a77ac4d71fa13aee04e83550351290623280af08961c343878829102e1cac3d683fd274e5302371c0af0146009c06480d5048e05640aa830f1de90ff600c800906c6056418793768473024c9de811480330064357815707fa15ac26a8239258e2904a50829d0dc6116481383d3280929061fe82390032290475d53678d5e4e52520c3fd0472534c1fe92c726ce533422880190d5e055c2b382390d6a190c05082870502408c7fe901f1fc64dbc95d84171d9609bc7b8848102ce093452054cd87fa08e4a6694d387a6529481354cd80321abc0ab83fd0ad61354a02c0930e161c3c41388170dea1eb49f9c709076d4e5681192bb1ee14d9e357801902ae0ff42b3856d08960f3c96153638f621fa43aa82af03e54b1e10783fd04720064a408ebb853a1164375870388b21abc0ab856b09aa1c0c1ae83631cc650949b383bc9cc71abc64bc07b08351c0e22c86af02ae15ac26a83b7077e0f4c2eb8fd087fb08e400c846708be0ff481186df02ae02bc11c801908be0ff49ca902287fb08e400c846708c6111c1e7870307fa1b8c80f80930e16209c3e1841f08e50ff600c846708be1c0c11c829d07fa0f3c23184470cca19742f68c9702ae4014a1293f28e0708e400c84630e06398c9b1901e9cc7398c11c801908ce0a741fe861d19b9398e381801908c602bc11c8157029e054475d901f067a0ce41a782d105ce0cfc7bc8e631e513aee2238019192f024c38788170f5a1c2c41387c3079e1abc1b194d28e0708e400c8467053a0ff42318447015e055c049870f102e1eb43a892c7036a175ca6181f72712407a1fec01908ce08e41fe870328ee1b8c7f147038032119c1fe83cf04720a742318447015e028c381824304923aec9ec90048e0701847dc85d728090ff611c83fd28ee4d8c7f143fd84720064233829d08c6117c22386650cba17b43818c9729aa0ff479a8fb90dd65332a6ac6b300fa108422087c4992f509466b47c59932327c3188c968e0708e400c8447015e055c0a787c50e060ff479a93951fc50ff611c801908ce0a74231844707fa3b0a3e2c2390032119c14e8463088e0ff47f3470380620d8c21080830e0a1c0c40b88290f5a1f149f353e385aa410e30e8bfca06f017c13b80b09f8b411c832861d1f8934de395875b0f7234da7e2c6650cba4e5c7e64ee58c4a08d211cd4d5003208e42318fc5061e11642258ee52942322603d86af08c6106c1b3835d0052007c0ab8567082e0c3c81b84812076322281bc1571f9a40dc0da80370792019c37a88270daa1d340069359019a03441688f051e5a04dc0944ee580f61abc00c846308360d9c0ab8567082e410c9f1906507924aec2408ee51f155356357801902ae08e4231856b09aa01ec20d836706ba024c38788170f5a0edc81dc3d3079240ea11cc019269608e2a5ac34118f14d2e3578157088e159c2b6845108963df49b390472576516c7bc827b200a0d04665c069271a065211ccfc501261c3c40b87ad0e1a20a43dc875b0e560c3c00c81570d5e08e469b8ccb0ad613549b383b70eb6002c30a823a99973f14049870d10521cac3ad87b9047234dc38588270f861bd4187801908be411c1e78ccb299e08ea384c00500cd08e600c8709047241543acc467294108e67e280930e1e205c3d6870d10521d6c395801902ae1abc3ac8239015e0a14a6c856a8e131c247e280930e1e205c3a8870d10521d6c187934b1f9240140da823527de092c2ea8fa30446414a9a5cfc501261c3c40b87ad0e1a20a43ad872b0e16209c3e1830f04620c8400c81570d5e1d64a6a94ad296a15ac14484d5055e0efa384c0190e1209dc11c945720a908e67e280930e1e205c3d6870d10521d6c395870b104e1f0c37a830f0032055c3578759296a0f3c9f383b7083a0ffc21084d52696233c11c856b04920274233808f1dc11c2600c94db0e124152a6dcfc501261c3c40b87ad0e1a20a43ad872b0e16209c3e1830f0032055c357875929aa52b4a5a856b04f6536626a94b1076d53560ab86af079e4f9c1db83ff09aa08ec2b581b508ce3f72a5ac1570d5e52b42b584d5076e0efc1e985cb0c8e41baa56c45f08ce41929f3c6af079e0edca5a84709f8b006435793e700f6118c20b841b083a00ac1b38fc527fe527c122824908b2112c82193e329a200dca07d41f01094ffe03d86af08c6106c1b381570ace105c19086b50d623f9422c844b07923fe47f5936f295a4aec2408ec304f63da41ad81671fc20d045464fc58d5e055c231856b09aa01ec20d836706ba4ffc609949f01261c2c3878827102e1bd43d694d1076e0efc1e485d71f894ffe357846300f6106c1ae86eb281d4f9e00c93e71efa0064049870b0e1e209c40b87c30f5a4ffca3b8fe728ee1abc1b1940f08be3fac1e794d388ee52d41db540f82ae1abc2b584d5281e0eda9ffd3ff0032534c049870f102e1d4438588270dea3aec7e4942503e6000c0314ebb81261c3c40b87ad02ae1abc1b18ebb29ae02bc2b584d529aa0edaa6bc0790e16209c37a8247037a3e3c01a806729ab0f4c7e84ebb86c6) (q (ReplayFast.packedGroup 6 0x408c14e8c85203e01ec9b7845d20363b2a20dc2af00320c3c3578cbe855f1eac1579477273a3fac7f187031ff20624049871110121f9c38688290f721cac02f80190292055c35a86af0d62290437c82d906b64aec5858cad027652dc20d4a41a8ee1abc16882e51bee3c7c2b580d129951eae1579477273a3fac7f187031ff2024c38688290f720064357845f08ba32b47f386c506c6101c3118e2a8e074e747e882af01261c34414875b0e560a1438187ab2046118432385cb0bba152481747ab850a4e7400c86af061e23240ac8007019a08d4124824d0496516c7828ed51f4e5284029809d01151c0e14294771fd6118432385cb0bba15247fa43fd80f2024c38588270eca0994a5d82d1035a1be4122824905190abe9ce82af01261c3c40b87510e1a20a43ad872b0e16209c37a8fd100320ff438187ab061e3f043d4829c8f57197433285ed00321abc65e8cc31192056465d8007019a18c411a8f1129a209241268055282e3b82381c2af1fa21c0c7e08fe3053a01e42eb8b8c8e07006415780930e2220243f3870f102e1eb45208fdd1f723aec38187ab1fa93aee05794d6948300640c4939d055e0ff432e86650bda024c38788170ea2055c75d90611e62026c32e86650bda00647c98019273a0ff4049870f102e1eb438688290f721c2c41386f50d5e2904a6890770aca52cc82a907b06c60f9c9f350618d5e3fe49fd85d719760ca47134ebb80324e7415783fd0cba19942f680930e1a20a43dc8fd1014602bc22f845d27763fe465685d70e450ff632e86650bda1abc7e68ebb20c90abe15783fd1fa2006435780930e1a20a4395875b20c23f0418788c902b2001c11a8249049a092ca0d8ebea0c31c3c40b875108c2265a1fecfd1273a3f3481181b5270652ec12585d51f4e088c83042af80321abc9de846128fe3f8c04982af0e1a0f041e488291fca1cac3dc856507fa190c9bb809b27cf101c20e848ca77b3f449ce8fcd1fd6408c03c82812777091c12181ad04924e0a7e8c1891fa21b7c7e8939d0312517480450598bca389a7e8c1892776024c38788170f5a4e7400c905928ee3f4282cd0172012416422f8702a77706249ce900928fe3f467f08fd107a640329cec44b20654e5618782d517e92e369ec94bb04922e329c1c0930e1e205c3a8801926a607c416886f8a58f1abc1d9506fa9063f8a82cc65d0cca17b43578ffd1f7a405c807903d8d8a175c7135033879e52fa7e8c18901261c34414872b0e16209c37a8231003251ec7e842af9f720abc2a84f938d5e38bc71486311c493c9e0d6824927393bd6357830f0d8a330a779c46708c24172656c01920ee3fc481e904f190b0d8c7c944698d5e330c65b853f195906261078f27031109969dd80928313099400c818929020a747e086af0cca19742344189831209948118fc100321abc332865d08c217b475d829c84cb062413284471de65204357844702ae159c00c814908b23df4832807b082e40cc2b2848104ea40eca458c849de73bcc22b845920ed3bce223948084cb09940c48ef32902024c38788170f5a1c0c520c6af02ae15ac26a94b114813bce00c86af0cca197422f8467295a3f34234c5ed1d7509960c4801902ae1abc132948108d23f547e68fdd0d8a03146618929125602c4187948688d30994a40809300321abc332865d0bda11a475dc5d71c4911a638688290eb600643579467061e06d47728cbc84cb062423480930e2220243f380190cca19742f682651faa3f743d5cef508350996049870f102e1d4405780a300321abc13285d71976389c18783290d8a3fc49f881f684cb024c00c86af20ee4194a33845d04ca0c3c30c8cbc88d302bc0c4846508c2411c1b180930e1e205c3d693a707720f4c82c418988963aec7e0818902ae1abc779801908ce118c14e901f0bae0d8ca6184690f5620a43dc4ebb8896062475d86af02ae3bce2b584d52902024c38788170f5a0f3c5204ebb83120064233846301261c2c386870f104e20a440b87c30f721eb475d8fc91fba0d8c77993e69d770f3c23380930e1a20a4395870b104e1bd400c8ebb061e3f469a881589d77024ca6394668aa3024c38588270dea019c00194ba88d33e4c2038fe308423cd4765441b8d8a15421d9c6c51c5d062600c86af0cca197422583cf08d252042f6818920563f0414e85d70126389c385870f104e205c3e187ad08ee14fc520418988d252041e7844b003205240ab86af01261c3438787111052205c404872b0f5a1f9c52084d5031203041d9807b0836007c01480b104ea2c2c09d812a87671c3c40b87ad0e1a20a43dc865d0cca17b422580190766530475d94250bae101c779cf9308423bbe7dc8f351d7d3aee83b84d720dd0ece35783630766413c82a86c51c4d0626a40870f102e1eb438588270f861bd40c483cf08961c24a6085d71faa52ac7b3418988d61ac4359859300321abc83b8f8b28ce15cc0c44a41876e0ef41ae83631cc6509482a4469879e112c00c86af0cca1974234902b1f82290414e85ed0bae024c713870b0e1e209c40b87c30f5a11dc29f83bc948302bc2258465203e1b8e37593a7298511a61e7844b08d60a2c0ab8a4108d2024c385870d0e1e209c41488170dea1f0c39587ad1fa2135496386e31d7604cc03280050066530478885d71de53aee05480a30d5e) (ReplayFast.packedGroup 6 0x30e4715c0b319120c3c0da8cd51c4f1c34414875b046a3866124940899ab32eca4c905c997711240494c898d621acc2c986af1fc23da47f88feb18af0d0428885731a45102e35886b502ae0d6c35986af088230e435a826f0d661abc358859318ae0c3c2058511150a324465b8c71162a01fc0c68eb698af1ac435985931fc23b0c7b48ff11fd610841a0857319f908ae00c8e811d323a147448449061e06d4049870d10521d6c11a8249049a092c7348e7d00ea013c11580b5011508ae18786b30d5e1ac41158c3988ce0cbe2cb856682af0cbc04f80ab013202b40ab8f5318724d247af82591e6a090c22a8f3f1d66092401d8ebb003239d420e842508423d3c7aa83e9091930e60569480986307240164a738a223bd465d441b829e3e9a205cedb1f0641740b38421150108ae35886b30b26006435792bd1d423a6473c8573196d055e0ab865d065e02b4a4086650bda19a41158fc920aa509471580ad29024154a12865d0cca17b43578185209e1b149bc8e27029e2be2115c32f015a520432e8f7d0156027c3348ecb05d230c40bd8a73045608c412c8243048e09240d6840b1e3a3d9c7778f8f06c603440b3803b001a3bcc040422b8cba19942f68c57083608ac70c8fb91fb20c3c30e8cd494e7197433285ed00321abc7548fdd1e6e08ac16a907b0baa2fec61c814f14e530c6334865d1d960ba419780ad290202ac04f8c891e221c741158c3104853b2e19780ad290206147894e2b85d23ca416a8c589c330b5470c830f1e3d106e20d8df7861e410a62bc0191d0a0c3c6fb471d8e3a3fc2197c32f02ad30c66188e2b1e0530c632e86650bda1abc6188fdd1faa3f6428885d1187130c6333865d09de1abc62b8c391862175ca064c578a2241dc2eb8c56865f3c147be832f00f209d4123801d0486092479a82591e4e3cc47654fa794f629941928a669e630314796c45f01613c9e7828f13844e3c4632e86650bda00643578e811d524af481e8ea09e0b0abc197807904ea090c1248f3504b208c4a428ecb844e3b2a781c29905b13bce9d087049d97006474a80191d3239f4734803b08423aeea0880849c5714449db82d51fa93216357865d0cce321270cc2d51e6e1ee49c74df780323a0473893e31d513226644872288373fe4332865d0bda106c62bc61318ad1c8e334865d05d200643578e811ce23a3495e9394865f0cbc3919348998740ac7b886b30d5e1ac42c990230ae6386265dd0770d661ac465d4c89861e322430e8ce10d8a4e7a644c65d0cca17b483b85110456322265dc59319764192391c32f0e46089c5c64cbb8d5e0c3c77a8cb70ae63e2a644c6af061e3bd465d8fdd0baa41ea5c6c0190cca19747408e8d1d2a3aa4187861d272d1eae3ad80191d023a340da830f0c3208ea391c019044e3a1238ecff90cca19742f6841b0e4518e611a8007036a05647e485111fa90cbe13d8229065b508431f41578032019e1138e8c8033055c00c935700cd058e1a59380803300640b187ab1e95058e0b18067065e055c19693610032055c3578f131ebe1164049870b0e1e209c40b87c30f5a18e4731835d06ce3d3c1e483b709aa13842b58f58865b00649ad8f5f08b2024c385870f104e205c37a87c30f5a18e47318367065a3d3a31cc0191ebe116422e84631eaa3d6438e92c6865f1194a50406782c61eac03380191ebe3d0ca138459065e18e473183671e9e0f242a8463980323d7c22c94270c723d0a033c01902ae1194a4f8e6300520d9c99f8f4f1e863d1401b83c900ce1bd4413874d132d058e0b18c8928ee1eac5c64cbd8682063a3dcc7b91e6d32b68028fe10c3a405a644c1630f563df400c8f5f1e86175c00c94bb0a9206bc7ad82231e7d18e603c863882c7058c0ab936100323d4c00c946d1e8a18640af4c8589d615aa609d363076d1b8e01993aa82c7028c35781571826058c06b8461088e024c38588270dea321437194351e053216a1a8f048dc7111c05786e2982700642308447015e3d4c3718f54971b00649a447b98c3a3c7a3d5c15726c1106ea118ff8882f4e2c37a42af88c252020c4c13b034100660c480190dbe0064157844729490066157818900321ad435786b10836105c22b87030f561ee41878cbd198618cc83b92bb06b63e2c554c34118e11ee6157841708b20a7220bc2af082e0a1422386428df306842c844178f721be420d82af088e4e7400c81570d5e114422b8b8d2056407c2b3936700f64dbc2b2841709023b2c81d816715512e36157845708a24e740c48019061e2e34644934a971b08c435a86af209e4dbc1378edb1617093458a47b988364e7481182af088e52849ce845108ae411c644905c8df30abc22394a103123ff43dc841a85b31be416c47b9855e4e740c4845108ae4014644900e88370abc0c480190836115c38187ab08b21ee2520c34105b11ee635a86af0d620a7483b92bb06b63e2c1a082d905ea272a3d5c2af273a1164832470388b2405a20dc2af05ce3f8c22b948527fe3fc2173c44728d90abe0c482af0dbe0abc143939d02ae0cf420d945b05a23f3417394a11e5a4d04779441b8836055c1578287067a0b449b4935888373f449ce82af050e51740ab833d05a20ce419f8feb00f2304c52282471e4e3f32157c2af0e064e747e880930e1a20a43dc870b104e1c0400c86af0836))))) (q (q (q (ReplayFast.packedGroup 6 0x20a43ad83fd036a34dc7ee43fd847618747c5834118f50dc67fc8f6906824efa197c15704561ac435a835b05ce09bc1b88723044a1ac435a815706b61abc197845f0ace15ac2b68a3c865f055c11586b10d6a0d6c17386b306e20894357832f036a0c3c22383fd10521c3465d8fc487fb0c3c3ad8d37046a093477043718d6a09bc7b48ec30682059c51f862515390cb600c8ea91d0a39e430e830f296908960ab822b0d621ad41ad8371044a10842058e2b14e63f52173ccad1f7a3f84a3d8703202e338463c83271a6e20a43a7940684570b9c115828128990b9e35a8157045601e41408243048e06f4139878d016a007417380b108ce0cb43d5822d0502006474092bd274e0ff23d5c019045a3a223c6c22b050201e4121824902ae1e348028f7906820b9c9a9478d82ae08ac140944d0d6a01e41408243048e06f413981ad003a092400c82e70f1a119c05880b30f563a223c6c6b10d6a0d6c35986af0f1a1eac05980b108c2164c5428fcd1ece315c7ea4a8599aa1c3c40b8751274e07ca3d5c0191cf20d049a9478d80321acc35786b11d123db480780b30a2202c42308593201215cc6918cb7064a387a115d4a704551c8e7b394131d7d0dc635886b502ae0d6c1128c888457055c00c86b504563a547e48fe7036a0c3c1b88b130e451d7e22680928e473f9c80286b50d5e09bc768824d162a08d458d875b10521c340498547209e4aec225904686e33f9c1878fc9036a401435a86af0d620d6c7bc834118f20dc423385670ada06543a188090ebe3b921b8c6af18e231fc35986b1209e14ec2c88c728457055c35786650cba08ac23083712576030c54288c90ec21c8c02d8045028a2aa231cc30f01861abc95d863910521c34395c451012518e6395875b1c3218e2391c0c30d5e4aec00c8e810e464af40da87ab027620a43a7878d161650a416c4b0b80ba01d418780190caa199419f82d305a204a401380130192056439788090ebe08d4124824b011e39f421b822305f6170c0f64761861e055c35a86af04de2c2c759824d162a2c5c28884031faa024c0da87609617006435792bd161639a2464c30f01861abc95d80190d6a199c744900f00b614444648145044209ac7cb8b1504a23b1c022808f28be01cc95c87811df2400480684bd19452a1635792bb1fe2114c2888a84955301cc1f68ed4950b006474281450d5e4aec7f880c301261c4440487e7034615b42a584d71fdd0dc6115846102ae1ad435786b106b60dc47dc8fbd1ece0c3c1a08c7918e2100c28880931faa1c2c2b388270ada1cf40ca43718d621ad40ab835b0456118435782250ace15ac2b68a3d01720dc41878b11155211445424aa980321abc73c8e9d068231e463883ff18d610dc2408aa91d212c460ab822b044a1ac435a835b08c21abc2b585670ada28f41b880b908a200647448a85836a0c3c71343718d5e11842b3856d0ad61ac435a835b00323a147f08f691fde0d041b88a8518f20ffc635843709023f94554c3c518d10dc6022805b00ea19a4332865d0cce0b64174812502464ae41b8822118612a160a781930e8620243889485012528f626a86b504de2a1418781b5147a2aa45888eb7049a2c5c595c235080650da588cb2b061e2aa43598341162231e453e824d27c20ffc2018ee7009231ac23a84431d5e04d495c4b2b803239e4a098e68947b0c3c00c8e891eda3b1c0b38a3d04a208847cb4a858d5e3f847618f6902ce0d04466c193153a2a543a184031199089635886b502ae0d6c2058421044a0c3c5958a850a223e0c1a08c790806024c38688290e561d6c31c824b04423eb2542c0450d621ad41ad86550d5e19a4332865d05b231c41748341027a4ae4110822d0b8e3dd47b18a851f0d2cae02286550d5e19a4332865d201e144416c82e9027a4ae4110822d2002171c7cb9013150b16dc65c422580fa1ac435a835b08d63f847b48ff127a62904229809305a21c3c40b87510449108635a826f08420c3c5428aa90a223e0ca098eda95531abc6388b150682093475b4a858d5e3db4763900f02ce144454244218d5e3f847618f691fe2059c1a085111529102e00c86af1d0a3a2473c92bd061e2aa2115c1570d6a08ac2058fb9061e2cac2108b1399223b62210cfbd1f723f3435a86b304de110475f8421049a2c4a595c40b1f720c3c0ab8fbd0d6a1acc35786b106b63d9c1a08c710a2230e47ea440b82ae08ac205846916563b2c76cc0bb28113b562f4863c9d971ad4648c22104d52cae23386af0ad613542b3856d0d6a1acc137844119220c3c59590091daa093458b8b1507fe2c4a595c4491d962cac76c4ecb88920c3c05d805b0842024c23a8b130e16093412888271e463e5c3e18139009211c41e080729923119c357856b09aa3fac7f784491657024c387881706c60f2ca4644699656324418781b508d241742248eca88d31acc32e86b10cce1444272858d08d13b2e05d8e279c4e024a648c04500ea02ec02d86b51fe23fac22980930e160514110882700e609ac3e183c128c6023a595c6b50d661abc137844116560c3c7598c9120124174126851116293ace35a826f0d5e3b1c76d85111d662c52648c6af08422c4c648824d0a22403a595c6b504de1abc7f08ec31fe23fac288842116563ace11093e08817055c11586b50d661abc358835b0816) (ReplayFast.packedGroup 6 0xece107815685cf05dc058422b80560ea2112c2151d19055e35782251ea608ac0ab92bb1eaa11241738f5f1e86006473a8221045a3cfc7ad81af0ba652ea173cf430d5e05ec2338f570ad6135495d8f550892006473a822107663cfa0abc22b044a055c7a58f5905ce3d7c362841b003239d432a8665028a088420583711e7e3d6c2e28f4f0b6e394a20dcf5f1ea6057c7aa92c70ebe0ffc38588270f864b4c2b78f5685cf0b9c7a18f4708c23d6422b80191cea088479f81af29764f642e5824b0836191a173cf5908ae3d0c00c8e751eaa0b9c0a282211e7e06bca5d94490b9602ac31f441b85023d12205c019045a39d2173cf471eb21d7c38588270eca3e7a115c2251ea6055c7a38f3b1e961144784422582ae089480f8fc104560b9c14e947100323a341108f9b035e52ec2e9863485cf062c7e080191d1a0b9c0bd9367204e102c1108f9a88171abc233856b09aa11241d9c1af06c60f2c60942e79f8240ac22982e686e3012c95c42e780323a341108f9b035e52ec2e582e7050218fa173cffd1f363f8c121c24b27b108ae1128157203e08ac1218019045a3a32121c29d1f82199432e85e5205e184ca1c422b9f8208ac22880191d1a08847cd81af08ce52eca168fe301261c3c40b875108ce265a115d02b08a608aca3f846120dd08ae7b8902b08a6024c38888090fce1c3c40b87510a2218bc35886b506b61acc35790230b26330c2b98d23196e387c2a586870d9220c441587850c320c4c94f82ad03e108960ab80190d5e08ac112824302f64aec1738e9520aa411c22780930e16209c3b283711f3e4012173c15704560894121817b05ce00641d983711d010ece0ab822b044a090c173817b07660dc422a80930e1e205c3d680190d5e4aec74c845506c6175c1dc83cb1d390ece00c8ea906e302ec0a281a085cf0cfc17384550dce006432a86650cba3a247de8221045a3e5c2f285c52026174c2da8e4a865b00649d98e8485cf0cfc35792bb00323aa480b906501760884224832d26a638647704243845600641218e9520aa413c362822d20aa3f24332865d0765090e1b882250456055c00c840b04860b9c750822d1faa199432e85e520e6174c9df8cd7064a396a173c4550cd2197428886c505b20ba40bb813b28fa0cbc04d809303521c442b688090fce1532121c1570456089417383710816106c1218fd51fe211a431c8760848708ac11283710816144477a82431f71106e00c8e85257a3bd4750440b803219a432e8ea920ee144416c92d905d10dc611580190cca19741b88e951f92415482786c5045a0ece2f290530ba6396a1b8c22504560064332865d06e2102c7408fd5045a17941d9440b86e2199432e8f11045a0bbc2f283b320e6174c1fed43d19ad0ece2888f9286e300643578ea91fba41dc0a2851105de30f416a8f3702ee0064754805b0cba199c521432d9f6a09549a942e7a02e403c28886c500323a2480b8fbd0d5e199432e822d0bae4162121c225048608ac0ab871d171a18e4234424382ae0894121822b0ec21c72122c24b1629090e00c8e891f7a3f844648468844b08ac0ab86b50cd21974358835b048a027c05582251f92401482a8f7906820ecc827818505d23ca461d82d517d6306418786330e063f9a112c2450156027c35886b502ae0d6c11586690cba08940c282e905ce090c1b88f671e2e0b541964371849219a432e82e905b20dc41a08c3b08064d4a1b8c6690cba0ba47de9497065b2ffc20d82d885cf19a432e82e90d621ad41ad82e7065a3d9c7b48f8b1e2e0b546fb432d85b20d0461d84030f72024c38888090f22184c7ee8ff905aa0b4a173ccad28f65242112c6b10d6a055c1ad822b003208941b88e89202e0cb480742458d621ad40ab835b04561abc12290051ef20d0417383b3209e0ff42b3840b0e8620243b593d687fb111c38643b39ef2415435784570d8a024c6968c7f0e16053c413873d032615c482542e7a00a3de41a086b10d6a0d6c7f3830f18f5091635886b502ae0d6c11586af05ce09141b883b307fa3e2c38985670ad61ac435980191cf201142cb8f8b1ece1954332865d0cce17b427585d7027a4ae411682210b863dd47c38f630b6e392a389c45900f202bca1543fd86821abc1fe845501261c2c413873d0e1a102c2b3470d80f202bc381c24304924d4a1fec3410d5e0ff42b3840b08431d0c40487110e55102e2b6819487fb01e405794ad048609249a743b38d5e0cbc05785670ad615b426a83b31ece0ff47c543b38682102c75f81670765102e1d981671dc20ff622a80930e1e205c1b185d70f5a0efa1d9c6af11990dc635886b502ae0d6c115837107660ff47ee832d1fa90ece3578f8b1f0614441d943fd8d621ad41ad83fd0d621ad41ad832d08aa1c4a1fed07708ae14440498a410e1e0b4440b8751044207c40d78fb486e300643578ea91cf24af475083410d8a34b2122c6b10d6a0d6c00c86b30d5e3a247de8703202e0cb4807837107fa159c2cb82450bae4fb412fd3fd03e5091603c81ad035e091412f8f9687fb01e40578d2686e31abc049870f102e1eb419780af27d50cbe03c86b52722090a196c6af0cd2197428886c505b20ba409e8a1e85cf1ac435a815706b608ac332865d05120b9c112832d00b60cbc03a80b30162111c22f85ed06e20c3c7e28cbb0e1a)) (q (ReplayFast.packedGroup 6 0x56a0aec51d02b932462e886368b2b165435c858e932f02044cb8190991304dc09445938682164a63cc2f5026131ce16a811298af12b429485530a4130ee06b817502b51f5e12587d698731bd4032458b8b160692618c5ab0ce1304e05581a0971b09e414f42d385aa4dd41694a4585aa29125aac4a509952c563158082962706bc518934d03e12c462c281a896171d0c23b4aa9826e040a542c185025129ce13d829e86970d2c1994a45a6da0eca173c05d05cd290e057848a82a70c3c0a9482f830e20ba3dcc1b1046e1ee40ea4a4183221c843704a3f894a1e0251ec0d5026118d60c1805d0c69265ea17873e919b07cc00583b89193119c3f9482f850e4b5a415c3df0aea01a49c6819090530a9418948278a66133240fc5750321205e96e86e0902b026c04c83389023062c0a3480f80560e92406d3f52951202e25e80f49013061c3e14805822a524c0aa4803836a4e6c0f882d106651ffe9a693588ffb4d1c03247f98cf219cc18647f3850e19123f8c585034d1fae06d8780809f013c05a8269011517062e083a68fd30cfc19947e7a68e018a3f0c0b9086e023a3ecc45709ae0eda3ebc1b1287608da3e8c36b06d219c23e4c06326aa4f3a3e1c28706751f063bd87708f731d243ae47b7807609549e647b5835e09540f8939b0eca0a3419f92d88f5b07d43d5d3fd07711e9622694aa8f4317bc975479f889653023cac01925790cc6339833088d304ec2344793903e20523bfc81f0efd1cd641587348dbb205c36e4791902e1ff23a4c8170e911c6e40b871a8dab209c36a478f904e20123c6c8270f6d1e2e3d0879e8f0b1e843c547798f421de239dc7a10e751d863f987f08ebf1fcc3f0475b8fe61f4239cc7f30e711d6640787f88eab203c3da4651905e19423a8c79510191d363ca87fe8e971e543f547478f2a1f623a1c7950f911cbe3f4880a8e571fa43a5472990121f9a391c8090fad1c8640487428db320a436c471d90521e92374c8290e8d194640886508c5b200c316400d8dd20032370c6e100191b7636e800c8db31b6400646d58daa0032389c07925f90b2602982c88e23030c967441380f6104a047c075011d171633a85c4859f19e4167441580f6105220cc07b0831081602f8204848f01e4123424180f2090211fc079047d1ab633986ac899b19dc26645238d5e148a292c6af0a49149e35785268a431abc290412980ba04a2097c05d025d04c602e813080e7016c039408d80ea0232045c0750115024603a8090825b0174096412b80ba04aa2e4c6750b91171e33a85c689a719dc26944cf8cee133a265c6770995134633b84d082bb01dc0ae415b80ee056a0b0c07702c1055e1fd81568e1f017c94e470d80323a72385c0191d291c0e00c8e888dcf006474046e5803239f236bc0191cf11b1600c8e708cab006473a463980323a9231ac28728a9170e02e8177027604a22c9d44b00c5150e0bb805d02664dfa20dc0cd02ca054a205c57507be332a202c43709191006127829086b301740bb813902510d3e1ac86c286631a44356432fa78e1d6a16cc1af04aa4b940f842d385aa4f3a148c3410521065e1698fb10232151c392819706610b4e2a2854328f20cc214ec5670ad212b429342259a921cba0d6c0c30919065e3f4879282c70b4c9ac8751102e1e3a0abc06702c6019c0ab937c82bf1e543e04157844e0b440ab806704f20d2c19c818700321abc95e94471431055e0ab806704f20d2c19c8187069e057c12c8f35148a092411380191cea39e495e8e7d1cd2034401d81670102055438088270e51057e033827906960ce404f822700323a04742861d035a3aa20abc067291e00641138e7080cf055ca3980668127095401d808080cf055c033809300323a5410a8fc904423e8c0d7901f26b63ca416a81f10e9a209c3b286690cba0ba4802814902be1ad4358835b1ef20d045f5828d0466092436b8fe68127024c10a822d044251cc0cb8fc1205e3e6c0d78225267e02ac05681812056115ca5d85cb0ba6191c14e4225835e05240af80c901ae3bf401f85d5297607cc200854c832f1ac435a835b26b619a432e82e9012605240af82d9080610141ff840b26c202ac04c832f1ece3d8c16a819727a21d543f486e51dd6032c112432fa6b60cbca37841b068238649a9432f865e164c1a093e126a5164e7638f971fc2094401d8eba8a9b00345aa875488373ef477c8f97292e06bc9ba83b288174d6c78b8f231e320d049a9824904961b5c78f409380321ad43588e8d28e60d6c9ad80191d1239c473c834128de39b4065936103023a8422980930e161c3c41388170e7a1c840ca8113022a0b4429b82d88767032c0894067841e019a196c0290751089601f800c80cf00641128066855f1644248422582ae4d6c334865d05d2089c112424581ae00b2112c14902be4d6c03b80190d5e3a0474a8e7105aa06b475484550c3a3a1436b82591e6a09d412382491cfa39a4013803b1d764cfc1ff818118821b1475041ad803209ec1578e990892024c38788170ea208940fb81ad036a091c742422584f64e9a0abc01902ae089410a8e74844b055c00c822502ae0854205830f0766055ca3b832d0836082400c8e890d6a1abc73e826b048911a602f817705ca04a220dc0190eb24af2196c0191d2a0cb4754440b82ae51dc00c82151d09) (q (ReplayFast.packedGroup 6 0x3d9c95850059b6a18ac5a950018c4636c27fec0c30b21363e3118d8e9ff3188c4fb4feb9fd61e227fac99312ca03c45014ff180ba016c0cf8146908320e442880f110813fbe02e812b004202c27f5c75f0a293f9e2528fe58d3219c27f1c6d125c13226324864b19113f8625385850a4630ec76d4fdd82f23d2a7ecc67d0d3d23762d088dc9fab1a642724397856a03ec1674385870a0e5c016432d80260cb27e6c32706893ee603a807903d209c27cfc39307e923762ff92f8917f028c04a807b00ea3ee243fc4810b2d217e30283f490b3206c3b9819a907f062c0b6434f869e2374182883e90a70b0c421c779104a1a8a1a7c34f1085212634a84ea90870c1442443558a5e3aa21a7c2fb060a3e7c436809f012a0084008810310be0d541a68353034621fc42988591faa210c33b852f069d21660108011020601d40a7830f10b244dc12691a690a70d341aa884700420044081807500f201dc45f814f1f9a2164899825510a5216642188a910b1214e42991a323320b54104919c917f45248de91ed23de0b5412a91e90412479242fc30510760084182801105f6040c45f823310bd3f5603a807722560934128918d043646227e8c329066d3f3603a807922ba05a48d04fc584a2092c8b34fbd90361dcc62f4fada2aa093491648bf80f222fc7d6816702d2464a7d6c8bf00ea01e48998165229d3e7e050809f00f60cf40334cd58bde1712656c499098122a603d80770a5622a2429ccad19aa0d348c148439076210c078885299ab45f4894816722fd32b68c0830f22f93226260892b858623463bc87d284df01d403c826e9153129c293487b80ea01e4138486d9f8a22a44368021013e04a4050833310f60c2c44248b3863a22ca43dc13b10f522a64688fc51151237618d807500f224aa436c86d112122fe03a807900ee45248ef816b231522a646e88bf064a22a2436c86d00f201d43608271043609ba49bc45119a921fe312887e9123250c312889092570a641374909926e18844a148b383ba09c243dc13700ea01dc43bcfbd1f3d21b604f802102623eb446880a1191221b443d8877067a22ca378c6830de122ce04f802102623eb44598ea9025224ac03a8cad1f7a067c4848fc1a35a05a48b74fbd9f3646540b49150995b01d403b91f9231e452c484816b033e478243bc8d110f622cc34182ab021e028404f8075066623841918fa305ba3e6c18a93170ef921b604f80210262322475488d1014201d403b8fc5066621dc43688a9029e22fc192918f229605ac2e191e090ef3f0443b88dd86463ef243bc10f10ee053c155807b00ea01dc6568315231e452c3c4803902d61d7c7d191e111ba4b6424c8501218614540328453275121de34182ab10ee21bc24c832305ba1df498b8813253e185c43f4fc18d060aac0878fc110de0c8c3784fc18042053c2e18fc09f934c144194f9f9f3e47827e2c09f00420c140944fc180ea01dc7e091908de30b7435186f110493f068f1816b22993ef619488ec9f7312442204c898042027c6444fb58a7614527d6c07b00ee3e9e256852692570ca4495492180620194a0f94c88f831a0c15582c30f820b72484c90909fe24827d1c68305560c8c98a4f9fa31e05ac8a54f9b82ca059c89b48cb82d2454a462c8c50c4e232a7cbc123038f129427541c5838a071c33847ed8fba1fb42bc4f938ad202642474f8f818a123a36ac1af0da93e2e06882389f0f114c9fa4f838d0a1b227bec0c11ef305ec05843118622204a024c04900e53dd62fb8d809ee318a47294f6d8bea17c46be4f699ca218a45ab482d905a20627b3c05d09d93d8e73492a49ebf1d1c37f400d82be00327acc0c3016a44f27abc44b079e32dc1de47638ea21d8a3f3c7e70e093d56a0f80809ea703449b281149e9f112411c480b8082202a7a5c07904fe02c27a3c0cb01a244aa7a2c27906753d0e1b086d90ded3cfe02b802c9e77169c79bc6970ce13cd604e809b0c850cbe146832f04693ca60d8824b046d3c9e22c85d107713c8e0be80dd02613c7e9e181169e3b05fc13f83329e334c043cd4f178a8e18cc3634f13892e13c42604f09892e3c22788c76110693c26278821d09821f3c4194f058a5e132a781c4ad0a45043606b815a820f043400981069dfb0dcc25f4ef989963bd633592f89de7129c3c04eef894e132a775c0b9091d0eae30486ac87430e8400b83aa811f02e40474ee780a210cc1b383a29dcb19b42e34ee18a7615e276dc52b094e133276cc497040e12fa76ac4a709a13b4619283169d9707a41674ec787321342761c2850c8d13be34c84ee9d7f0e4c75bc4a5099d3ace1c984d29d5f0a8c19382dc9d5312942664ea58732171a750c7871d3b4c040cd4e9989ea4cea74ac2070a7e3a463f685769d1b1a6409184e89d130e4c97c4e858b4a00b21fcc07107f13a0698e87de9cfb09fc19c4e798fda1fbc10387cd098219243514e719ce20b0a73ac5a50b4600b2738c64b0d4539b633a86c29cd3311c1a24e2b81e205c2713d2e70e65387e1528318837b06f41204e19831a05ba6fbc7cd0d45352624c85189a6f01d405a80b09a4f1b0421e4d238a5a149a670c05101191fc606187f099ab0d8c1ea8cba999705ec0618f2c998700dc1ee806499770ee465bc41700c932b68fb91ab02d245b2651c55d095a148228ec17d01ba) (ReplayFast.packedGroup 6 0x2141d7870527ee07ca41ec811213e41bc1a4908d059a32142c080a7014a017c02e805b0036003c1e283d121d642cc86f9115035e08a487c92bf059620f47f1810d0206431417a82d30666440a41ec09700b6003c41e82550116422a41ec05b107a0c1417a9083112a222c44483272205423602d8e9b093b0f1474742cd80b6088c1668ea306a30f4474d42cd8b0a321495f908d04460b3405380a500b6006c007801d0216040c78282f50cd6057497c81ed04ba09a41998351078a0f4488a435180be017402d90ae8693427c20e881120de1614642849d0782029400d800f003a10b421b90a106924afc165835121224304085839903da097408690a4a183006c0078102a14b016c05380a500be017417a8333214a42be85c90ef21aa423c86490f52182441a848c811213e41bc20e842d086e0d242c280a5021a016c84890d52232423c87290af219143060b39494a123016c1e890d92236424487390cb215f11448ca50a580ba016c1e890bd2236432c26e842188a23e2a1a8c58506a242342104c858152029402e8c84a11b0b3400d800f060a040a1a8c05b211a4afc1a8910107a243fa1a4c3c1214210dc216841d213e20448378585093a029402f805d00b6088c8528421211a4afc1a48351021a43dc87490ff215e43ec86084dd08a211d2846c05b02ae1c0a210c33f233a016c84691b7219a43842108194a36f00ec9e58084a11b016c846845126a54676053805b003a0924120919d210a092c84350c38d06510c98650a590220f04850909f20de10b485292bf0596430a8cec24d04aa436a861c0a5021a02a48ce84c70732348c2b591812186183a8cec01b001e042a852c0a7014a0ce403350a1803e003c33b8675074d41be7b3906f12351c2e00d800f0cf219dc08441578152017c02d801f1cc6055c38548439086066a84fc49d125d426605280970282068a84bc81b20771dcc9865027840e1312408c81107aa0f4c8dc8811078240ec813909387a60f3c8da503b878220441e483d3079e424c8db91b50152029402e805b0b0a46c40a3903b212e3b6c2b55097803e003c30083a6a12b02a404b848ca12746dc1aa8553236a016c02e801f001e16148d89197028e0e8c21b914f227e46440b388389023127402d90a51022424c84a83c1204e45fa84ac05d00b646740a3509380b6424c1e583d1078a4284853909d10b6016c1e0801f001e154c1aa919d0aca17041d19097213e426420e8437229e114483e91952129424e02d90a29023204402d805d2126469c85151d7837206dc32851bd8ca220628d3c4dd10a946762c2917fa1460f2c850481180b6429402e9093093a1fbc84b90a307961374850858512291fbe02d805d102112761e080a9012e016c2b6849d22fe1fbc24890a08fdf15b424e8845233a140c3f78863060a46228cec49d22fe46728d0c3c7222146761e080a9012e016c248911c8fdf140c27e84f710c6243c48e80ff20ca228c34c88bb0af61fbc98651998b4217128cac03b2829464e335865f09d54626441818d11d145fe8bf85ef093a0f4c8ae9188a31b08a4931518b83e60b443e1518987a645fc24e83c1108a02a404b805f0922491c1119235006a06bc431806316260c1417a86f50f864e6c0f951818d2a41928bfc3d307aa12741e080a9012e124494845eb8ee60b1a2f3c5eb0cbe179a8bec5331d51457697d86a4a15b0f0481345c1803e003c2e04ec7894a14cc7634f1f8cfa1b1a4a7c2d51e3d1276236884507960f341e783c312961a9440d8819040e4aa48ae890d25ea12fc324849d093608e402f805d00b642b44a786c70bae1bac1df515d88de23f48ae83cb07860f3c236886100b6444c1cc893505fe08a4111889f21fe43940e793d8a2db0d340d45167835e52ea8aec3cd07960f3c02d9122a2ab0c94995515186c6101a8a7c0a500364cf2841c0a7014a0d2419d50818ee60b0242cc8590d4941de83b908302d242fa83bc16b02ca420282ec775033532ee00580031975213e38e86f6908b41dc422884f20ba016c1e79120909f2114235914f0616213a83bc84508d60c2c8a790770d2241ca8a7c05b0c1a0fda861c69120c923c647884f109fa23ba478c8f109e6245283dd4b9051d1f0e052805d23aa0b542eb92710f864a4a422d05d108941de42d9073109e419427e8850a0b302a4052805d0ad241642b3507390b6213c27b8854a0cb01740e34845860e017c832924900ba476405380a506160bdc42282d5067649d2832d06500ba41cc8eb830b20de0f4c427885b09e22144054809700b618341fa838d091d41ce26e9064a0df017402d912109ba42ea832c05d09da41861858854a0bb02a4052805d0ad2159c3489059895a13aa82ac01b001e0412829d053249e174492850538baa175c94c504f8c8617aa825c3272632411e1a190438f1620da81ec77305851fbe98087eea077217442783b110a940be02f85a10bd140ae30483a6a04f02a404b84908f5f1bec3d783cf27e5408e335866f03911ff61af83c5076d11c623887fd0f8d011602280b300e51eee3d387ba8f7f0d9c209472f881218dc39787bea03f14440ac501b81a2046280bc097012a0d9c02a802c826704cc095501380aa0fdc1d24ca38a1a053c9af90c6881f14b42078ca2900b03440b28804a01f0e7c02985c6a01b188c61050098b1a)))) (q (q (ReplayFast.packedGroup 6 0x1c2c27e8501126117f602e885509da14d42c2907682bb13741e280cb01ce0f0402e805b028e2154276853520ee154c42e90cf022a1c7c39393c1285e1ecc3a0815d0bf92176202914f10b941de42d88450a06218a42ec05b20ee20e22fec3c5078202a4053805f00b643ac2fe885d0bae191488b45fd8152025c02d85cb077e12340028363083a020c88784312115057602e84ed078a0f04052805f00b6007c00783af10ba460434a885109d613f4280866b0322218c2f481650bfa05741d390c4a0ab016c00c80e700ba41540a38860a0df05ac41c50558032016c82a911d089641bc06593b8a0df016c82a911d0032032c225906f00be43bc05380a505a20b5419d9106a0df017c02d90ef069a441c16a93b8a0ab00641e080a9012e124406580a5012e016c00d800f0ada16147b3912108ae1384a4d87270e9621e42a5850d267a43240b48511211e4464218808c91e3198433782e8880b02a404b84049117095c0ea4889803e003c21685651db60e8a040c2550101020e0b58082907b3d9c48e47e780ba3b6c48384ed0a6a154c422870b9216140c487458f803e003c297888a8b0719ac26845818a661294268435780be1a542f4432b879a4682184c25501090bf62a5874b0e4d0abe0d781f082af08cc94f401982ae006429a8f670782007c00d800f055e14c429783a305fa0d5c08582ff02090c0e34086a285fb006c00782fd0216041418187e7120e140448e42fd80b60f4c1e2909c855f0abc0ab80190a6a3d9c1e080a9012e017402d848b086a14cc17e835720e60cac0a3830903550d5e02d90a3079246c217ec15707820abc0548097091614cc21a846b003214d47b3805d00b6006c007905502160c0c17e832b06ae138485c83c923a10d5e48a890710f2247446f8e79031a15fa195c3c111e21f9c48342af82ae00641578535065642647b383c100b60d5c47883d30796135c1e28907099244421abc05d0b061602195c01b001e1654297832a82af006429a805f00ba016c0ab82af0e16115c1658357217243bc111947521ca4dac0d781f105a20b54883858f20de16322c7c0a5012e16040a0916c86af14d47b383c100b60f2c26b858f20e624540a083568b1f3d9c2c7814110a91c2e02e83d30b070f3c44a91d482af055c00c83c10152025c02e858307920f541e9883d0e1647248e891db044647142468035083a10dc44491468e17006427085350e1520f629a8f6700be017441e91c6a0df029c05286d10675225622b84e127ea08e437a937a8b07006429a805d00b6160c85c84e10e173d9c48d4583803214d47b384d712350d4e33585c6859b02a404b84910da21b0c1a9859082af016c0ab82cd21460f4411490a6859b055c1ea83d3045246e2157d09300b645fa0abc01902ae0abc16643578ae2434a157c6bb0a6a0f04054809721220aba0abc15705990b2e02d82ca82af00640ab8357078202a4053809704521244246821b053e1b3c20e82490e1620441ea83d3086e48e42c1917a8e17006429a8f6700ba016c38590b9107b138448d470b8032017402d84d707a2247448f90bd103a469c40d82ff05ea1dcc44e930d115d160e01a940f1461055e29a83c10152025c0ab870b2142050484685910922160a408c3c907aa0f4c9424583879e0f241e9927e82af055c361408b87a6022a2c0c5351ece017402d90d5223a42e42b984e112290b3602d822905970b2c1e583d107a6447a165c08b00b61e84891408b879e0f5494840198782204484f82cd079e0f241e98019112a4a0c2c0927e80330b34408909f0b06006404590910b2d022e84f82cd00320f4c1e4805f00ba022c8e8924526e25274168908324d1022e84f82cd07a600641ea805f00ba022c92591db26e25274168908324ed022e84f82cd00320b3441e808b086e0924837408b859a20f40459095059618a449a42cb9022006c00783990596042a84ac3c10152025c246906f87a61074216858722ea088c22893ad22ad161e018858680330f041e483d320de160c00c506fa14240e200cc0190d853e5e34c8f968fcf13ec279890e8b0f1f9ca6445838b0e0f3c1ea83d320de160c8c69290a0df4a5411492648b0f0f04054809700be0f3c1e483d507a6161c6429283251e4a54111848d246e107421b8035111245e2642c6d1014e029402e858323aa4dc416882d5067649c22c3d2490b06491a166d09f10220b3402d87a120de32141e085871d36447489183c30896444c44a822321ca425402f805b21de06bc02e90b9014e029436890c1220e0cec16890a4a1830b54852d36903e1161e02d87a120de32141e080a7014a017c02e83cb078a43b485b911f2222137485286d10d9e161c11490d321fa430487090cd21be23a2870c0a7014a016c47590df86820bd419d9104a19b19f440e881925521b1c3658459129d4306425886510c60d04857c82d1039429644a805b1d2e42562cb86c32123050400d800f0596040a44ac01f001e1324445c53107450b361e080a9012e0b34246483d878242521a4c25527b10cce1e29114859b427c408906f0b0a160464280a7014a017c02d801b001e10741a482cd211a20f487790d521ca444c02183c7224608a487f92bf0596222484784310116446408182491fc6114417a935306660d048834889835e0954444408b812e003c04548899d76) (q (ReplayFast.packedGroup 6 0x1a54272401f8b3a19fc00f514fa61e20a288bc19b264e2072850d0a11065443e258802ca20319ac32f84e4a1fb0e3c46e50fb8d463ee640d8773040e3ee287cc0c3092143de3ba930ca1d7182484850e98eb643a2845c299211543a627e84c0a1cf1a4427250e18c62360286fc6311bc54336078896ea18f13e42818d58a18b17ac40d47cb896219c23d0c7a10f9543060788958a17b0d1c62386a09d33125c74c50bb864a1b2285bc82d0d4532c61928cb099a30c9466850b586f24bd2859c29904e53a660788e98a15b0e3c2e350ab8c021712854c6211ca13a663408e98a12f425c95250a7873a42960f585c6a1431f3440e509f95fe03c46f5509d82ea02c284cd301261942560788962a12707842e3509183c217226bfc4fd09fe35fa846c1e10b89422e0f08272a10706340b6507f8c0a179a83bc071028d41ce7ea8afaa0df182c2e450619fce351282ac6211c0140ae04d8099048e009c0ad4d6d89fa13fc2788d6c9fe313e44fe4fe78c4234e27f0c29b04e53f563108af09f5b188471a4f819f5a15bc2ba8f809f8b18846ee4fc197c218c45f34fb9a64613027d6cf7f0ae6419a7c9c4fd09fe2e827bac4ff13353db65ed8f558c422f8a397c4550e5d39767e28fac9af7117c7c94c9188b23242184c03b06110cae1ea832a994714bc7f04c858cee3f9a5cec45927b52ab62f88f748d8b060436242cb83020b2a1d1c3550745020e01c8082826705dc0994931864e4c623f8c17b0fe124b6357816100524d7c0568c9702fe019a492c31d1f7124562338281016124467ea85428b2700cc2c9490b86be0eea469c0b90121232e1258290918f11941408640916b061c2b3488990c639343138db490c7188c3108da890bb3f048fc485b92ba256c280896c8afb15f446591e28fcf14bc266468b8d161a043438e5c8f43022c3d047cb8116447c1e591228f872e746ae80f115591d2e6bf8f6d1af51b8e01886e28e934dcc08b4105808e035409a81048e27129c291470b83020432379c5a900591bb60e187128dc73d5403146c588c6147c2b3463f8376081231ec63d015e18fa2fec62b08e51706374874e8b3f068c7f181a08b1f163c48584f9120d163e27f84f51229101624783f0859b166c2f8801fa37a1a8200cc01f0032017416683d3079247441e083cf23aa039c44491d308a21b8a166c05d00b61b1407383c1014a025c73790b907960f1485b90b31112101485a907f215a163c2cf8f67059a42ec26b85c1123a1b3c2c8830b0341170602e805b2172029400d85010fce244c288933d2151167e02e805b01ce16140a3906f215502060b580808b131c143a481d489c714cc26844bf893212fa1d6c6f30d8d0b4e37686a48597147c99e42ada86e08d20cbc0a7012e0c1414f415d8cea3f8a00fc01901ce017c0ae83d3079e007c0cb82cb248e0ab47f894350dea4e6c1119235162606bc8c542ad8782007c0ae83cf07a60f240cb927f0b1e017c92382cb00320b4c94782ad0b2e017c92380cb286a1bd49d7939b044631cc91a9271162606bc1a6918a855b0f3c1e98c84832f007c00c815d079200cc1e980cb01ce017c02e805b032e051c16984e3075a21541aa855310a2219442b8499097e1f2c3ed85130a2a11441b181150e3e1c9c9c986d90f660efc342859f23ae194490582ad08350eb61d680190dc605722bec16b02ca4532271c3c107a60f2400c80e72506222427142d38a6a13847b38854832f007c1e0815d0032032c07385851ece0b4c444819710aa138427142d3803e16140ae83c907a6225494141978032039c00f8ff10b0a3d9c0c5856d078205741e983d501962224271845709c2526c16988df0e4e1d2c352854b0a9e20943c58345064e0c940cb44e387aa006401983d300be4a54924928906c650d437a86d5044648da169c4e110b9007e00f82d30a6a13847b3885d10a90b4e00f82d302ba0f4c00c83cf0196039c02f805d00b621144318147031615f43fa878b215a491c18288e9286a1bd49d78c7306890b4e49882d31089007e1e080a9012e124400f42d38a6a13847b38914803f00640ae83d5079e0f241e980e707820174165927f05a613b429a83a322ba007c42d43a380ba13b405480a50b81007e02f9247003e003c1d3830505ea180445a87c312590b4e0ae83cf07a60f2493f82cb07aa006407383c10152029400f800f05a60ec427084e3251e1a7c2b188231db61d841d385770c0224b2169c01902ba0f541e783d301ce017402d891510aa1a940a3882303161d842bf415d8032039c02d905507960f1426e815d22220b4c1d189150a0616221d1c3c10152029402e801f001e13b438583a30b833b6c2b345898782217483942d3a0aa0f141e5805b02ba4444165801909ba039c1e082d30b12418400f800f06aa40aa2c4c05b014a017448e84ed0aa6220c4928ca311a50b4e1e09055078a0f2c02d815d2222017c87682cb00320f4426e80e7014a017400d85010fce162427683550a6a170448890e3215e4cf40d782d3218d1626052805b122621e465188c682bb006482a83d109ba039c02f805d02ba062c2fe90770b1216147f88f6711be0c2c48e8501120e1334330866f21060d1419082e9115e0c9c48f50838f361f3440e891ea0ef0f04054809709161c2c48a850310bb0c2c48e470b80ba13b48be8535108a) (ReplayFast.packedGroup 6 0x3f62a40d0c923f247aca4e91bea8ff01d403d8442a8f701dc03d8526a8f3204488983c7224551ce0929192a8e30494275546f88a614448a847cb96961f2aa34c6610cc60392a33c39925f1518e2d092d2a8bb168c1c592f8a8b7083c17454598b4a07640fc81c8a89b4e4c37b45e18bc219c2a25c5350b21509e192899ea72b129c255933ca69716940ed85c4821301540844cf5a69633d470e4e0ba84e353a676c69927291a2e3458e0a99d733ac27a850119d951262a98f0296872d0c07a54478aa61642a1ec38b09521342929c62b0c4a3262914c64b0d95457e31586251a05397672e925322be0954914543980f650e2584c327064a2c22a1dc32506293f9622f85689c1f19842f44df5895a3f9214ec29d0a49122e04c848a82fb05f40954d999bea3664707543986ce00b2a1bc0cb022950b613f82469cc7398c03347758eea0b029e7c099279d143e98b88130a1e0c52a15d1f30682478a925d12323b64dc49254eaf8d123abaa13cce70646319aa12c3250689508e22a92cea8371a5c5a58670a8235044a0d5381864a2fb29bfd38126fd1f2e34c87ca85670acc15a802c96970adca1147e180a21f82594cb29169613f459d5423857200b2a10c9dd09fe278a956c67d2559497692e9277061e47fa1d6c67d0759506e63e8329182d34d6237857e99eb14fc6fa4933872e0b3c159802c925324cc4948537123d33c634c84b1057219c25f9c325064e2fca5cdcb9b19ea345c27e8d3497372e6c28084ff19e1503e8b6940f0d91320e2808c82a82f0c9418954158646270aa09cc6d06523022a08c327281f0c9460044ef824e13baa06cd2b0a7634d206cc0d901b619c2a04cc5f064a453a5fbc2a505462fdaa03cfbd1039382e33f8e0aa143428478f49eb93d628224b8c9730a0225c29ffc50113f9342e4b984f512e933ae67584fb1a15284e15f84c293d727ac2798a12a7fb13ac54284e4a7f719f49f9c6811c254fc633e868318c94fb62f88be0a7d7198426553e78136026419d53e38be639626ccc3ff1b314f8629a8930a7b70c9c1a153d396ae073c5f253d1a0861b229e7c09d0ad54f2e242847d01614f1e27c8a0e9b8313e46e046f38d2a19c42d3c5a70de54ce62d4933897032e0c51f8b80a16f19f485b53bf8d2e08049dec5a70bd14eee03883f4a5eb1f6c98d478d8f1a1c02975c68325d5283627a8a0c8e534bd43b8454b8eda1ca42a54b5396a618943108b4ca77324c498892c6a76f18c45a84f199e320b0a241c47b09054ece3068330a74f14dc2bc53a1813a15a2956d2ad0d45122e056848aa73f181c198539d81c204b20d4c0c303524e5e056848ea72b12bc33852f58fb6145274ac4fd1d2a4bd29abc46308294ce60fd85e8a5f71a0c99c84bea18f4bec3514f378cea168479b4fb589323ed2596cb2d26ad3e4e0f285c89bff13fc28089e29b7f379c3128b389a1f0a8c34182da97ab150c2734b9b9b7e343a5cacb9517422f5427e8bb8972b2e6c7c9850317292e6e5cd8501176136fe2818cea9aef28a44f584fd141135b66bb8d6d218e4e526bbcdbf1bfe35da6dfcdbf1bb213ec6ad4dff89ea14046b34d779aee13cc6ff53959b8a13dc6b053918cfa1a0c33f8c5aa71f16940ec85c69d234e9429b8e90a71b17a42f181ff0c854e0e4c884f913194e0627c850313bd4dfe4f184fb1419484690892730aea4852908c5710ade48429bed21324e215cc93a51a7a34e110a9bdc60b25f14de61b38414a6ef39843128b58a00b40143118625166138a6714862516894dd672f862516ad4dbe3128b0c8c031a5c10085a10c0217929b6c6610d59411e82386c8a6d3151478f4b2d8c4a188c596536781ce214a9b2c62516914d8e34e8afb26c34a7472f4eef8a563bba20cc3670831439e25290e696a739343148b52a3ab4754163535b831a15e29abcda10c562d1a6b4c4f90a0635a26f8c53b1be14d3e34b85a90ce14d2e2a2853b1bfd4d262378576a17b063485e53418a8a37e299fc4fb1bf14cee29584a709963b6c1b3932780aa0e92992c0e726194c8e2d281d90b8936ce33e867f1b65307e3118c1ea63b06347e6531580ae0e9a97ec6310d0a1b1a975c2a310264c92970c18d249d310e27f8c42a5af194c32b85e2925724ac2624e858a7e1b1a346c2a30d1a19425e8c4ff17a10e762e485c5073a3a12969c69724a14b3e065823896cf2d9c952483f8e7220fa91bc67f246d4b1e15182c0a57b13d427f8df8a57338e494ec4ff253303c487d528f851609aa944c4ff21f5499622e858ca4a308042f450fb991243ea927c32721ed38ce9278e330c4e3682927c6230c42367a91cc36f0b5548de2f886a097b32e9c3118bd8a45b4c8c2614f838c623e0a8f7c5ef215d47b60f0826aa3d313d45694b6785462d9a8f2c533085a117426584a9094e325a488c91109d9478622e8490a3bf066c16182a317f1475e0c68a20a1670c6c85950c5a18a1a8a8ead3270d4946f62fb8b9ea36f17dc55751a7992e117422251a1815a0cea8cec6490d9525a60c68968848b01ec26584cd06ce09126f8c53f1be137de3c3867d1bed30ee61d85909bf7140c27d8dfaa15342a472f519586463d8a47bc01911ed46366c48e5b0be6394a748c7dd1d21462e3108e528907120c058518183160d128bfd4690d4545e609184eca2db1a2419386c8a2bb))) (q (ReplayFast.packedGroup 6 0x4a7c1a18231251d0db61b6851b192d47663858520a1c70f4c871480f802a203a8e1c0e71d514626299839909951f2e3e5802ca15708bc038830c854f0a9c16147b786821eda83dc6992087048c275503b8cee1abca4f4f1f8a763c7a3ddc95d05ea29aa204c36108121eec1bf49bd861e18744de4e639cc60d9c0334ffd894a3aa42658055122d3a362528e8c9f9313fc97d4f3986aa14bc796c05509953bae19482ab0625350e12a92e4811f01340474c7780f20a04a4347ad8baa1eb2608cd4318ee0ca46084eb188b2531a685c53309a532c68218fcc95533ff42c649779a3e32c4709416982d23ce40b58eb082d305a40b28eb492e744fc8c88167232d1eae22c835f078a1eaa2c4c03b04aa1624184419383262546390876a92830ebc9fa4939804e040a497c0d10229247e06c8102923b143499e491992320f4c1e890ca923343241ea91fe8cab24b432a491781aa2aa2489c36308a20ee2487c099015a1232483c0e10261241622e937891ef004c47b48fb85560c5247cc18102b50cbe0d8824b065d23de01483a4857700ac01482bb0fa123ae216848c91d348449be417d81ba05f2471c04725dd237e2e994410eae1d342fc48db8dd60ee446cc00b2975235e4ec8a2b031a25ba45ec6250c6d22ee2d090aa8747185c1d148b1826e04b606a812c915f060c09745558aaa499429048ada0f60192377d2f30dde0c0a455c05703d9229e3678330914b039c3f3436f8cd6148c293836f26ad228e337866309d122764bb84ff12e52266685897c910f14cc2224883896213aa43ed2db09c921e62188eea90eb1b3c356487389ea526499048718d123f2498c486b82ea056c00d8d368dc30d8402186e090d30a3c23987430edd219626d943690af115c3fe4855817e016c0c38f2c90a301e413e80b0909711441b183b6908b03340aa483d81ba0b2a3dcc35f078a12f41be471381721174218808d002e104a2c7c8fb0f31124e2958712880b066c4688f12874716c43dc437b87ea0fc42f7846b0d42124c2bd41aba07620c2054c0a929621a44422892f00ba016c0d5837b028e21521bdc0a90036003c185810281530deca58892f015202942c784f909fe140c1d188df11b6235c7b38a3f0ace236477783930c4e238a1d1c92f06f6163c27c8405296206ac497837b0b1e140c27f80a9014a006c00786991ece159c41e81030746214241ecf670a6a017402d801b001e051c0858eef109620f44558a3f072622b2425c8f9147e241241ec05f00b60c9c498904b215e20dc14585ef0f1608bc43481cb2771163ea58892f2312163a3f7d3110335163e45194b10b1e0dec44181ab0fde247449780a9014a017449c856909ba470a3f7c6991176254492788f701e2243a363d04328490dee41e94b106f61fbc05484d5014a15a44228951125e163c02f805d2492476436388350ec24d6c441483da9620dec2c787ef108a02a405380a500be247434c8695117625044a8833b064e48fc2eb864524f11fbea58837b0b1e24bc05380a500be14d43f7883d0d261a3c348833b117a246448f8327247e1aa42ea92768fdf0dec49784d512720c2c49784d510a9163e49788e9108a1a442c7437ba9620dec4258535125e3d9c2c7c8df0a7e23aa1bdc84b0a6a24bc33d865f0cc221ac351881b0ee6081c1bd87ef2956215c29b889d258e163c0e58907097e0dcc2dc85c7122d215e1bd884b125e21ac42b87ef0cf652c402e805b265a22c242bc8570a7621923f7c69912250dee435884b125e1fbc295852d0cf61a8c40d820706f64a74486437b803214d432f805d10ea21c443984ed10f24bcc1b9837b26f621f241cc32329691fbe44c892f031a20e4497884b10d619ec44c818d110e0a8c42980e70fdd226e02e805b028d221e4978535113614fc443489b9136227602e84ed115d226644c884a91371a6443c48998cf624bc35188230ec215fc22686610a6a206c39a852302920064406888108563862435c84b10d62292434d31310d121ae29a892f00ba14fc276889c9097212c17a867b0d462064954889b10d62294498889890d7226c497867b0d46208c3b0935b109652c402e805b035621ac0a382a326cd226e42594b10cf6017402d889b114e4cb615181ab265a214a992c69d0619212e49794b10cf6212c35188230ec24d6c41c493b88b206bc3d548fba62e52d2477c0f12619163e00c88ef0f0223ec49d9325099d101600c88ef0cc202a404b805b0b1e1e0447d8405127700644778393127552d615283149277189c48b490587262414313893a8d8f19ec36586c705aa175c45d8697128124a61e49280922724bc494853f0a76244a42ac8650a7e215249cc9510a7e247245ec8af0a7e22f2480d317062523de34880a9014a23dc51f8f671202159c77783930c4e24e245bc533099522b64568627116d52ce0858146a9630c1443054ad80020452a55c5351ecd52a602e84eaa9430a943284c39806a1b5461c549f8a561b0aa4cced91035525e0e282468a9b06bc2a682aea1170c6c8454081807202023d7c44b0f5d4efe30293bea89314a4a24413381aa04ca3d5c5d70f564f72a4ac52f0b2d524e0f09198a923011c039548fa5f24c8c1c2548d81e2066aa45c31d0d85521e0619454a90b4cc4981d303033539a673486a09e333c64a1254839cbe188c6dc482d905a) (q (ReplayFast.packedGroup 6 0x157c09384e8859b2bb4004895f059a19dc0788a06859b19dc33c86751fea19cc4ae896d10b6254c25e84bb05ae259c2cd867f0d420b3440d82bf0fee16ea16bc60517ad063e35e86b7201202c2031c679133100265768063001201ac0c786770cea0e9c1b3822d027a41447998451259d063e0318aed031e08b412fc3c5207d063e0318aed031e08b481f418f801219dc25e8d5e80c7002412f8063031e19d433982d700ca1bd437b938b27361c74238860f042e172c48583bb1f86002c0f9447195da19d433b903f097a1ee43138d5c85af39a44084063831e018c16b83d30a0d0b5e1e986770cea0e8421b842d083a019437a86f7271650bc58a80831591018e33b86750742107403183df0a0e0b5c773847126f90b5e35e82d70881141e32986770cf2196409d84eb1ab22e5c0788aa685af039c35e86530d6e19cc33b86790cb2051c2cb8b951ada2ac428384e509fe20f40b48aa480c7063c03186f7285e1bd433b867507421074576905f07a6088c11482d71f4a401c82283091da5141e6ad80f115550b5e9cd938b0cea19cc30785cb1eae212c1de83bb08ae116400581f305ae418c2ee8fca85af19dc33a83a1085a1c44826425f80120b5c12f8e7b0cea19cc5768ea30c1e172c10b8e7f035e07cc3ab87b31d1e39a4485425f85ae39ec00486750ce62bb4751860f0b9619dc1d0841d042e08a473f8e87035e07cc3a78757285e1ecc1848e6700a2097a16bcaed04463a8a12fc6750cee097c1e283cb1d1e3a5c21b83a084bf19d433b890b07763a3c1ae83a6831f2bb433a86730cee000c0198039008200fc7518e8f1cce39ec30783a11dce08342e584371d2639fc74b84510796097c1de400980e2002491f8223031e00cc01f8e7a831f01c492480e7028e0bd44368009247e085c111822905ae063c1f886750cee01441e0904507524df4283857526ce3a5a283c0712492039c0a382f510da002491f8217044608a416b818f07e20f0482286bd0d6e165c33a8e3286f7375c7c0905b1ef5063e1e080b907ce0dec020818e86f73a3c7b98fc31ffe3ac42c990410c6a40620c7c4bd01720d7c0c7841d08620df473987a300ca4e2c4258e92831f0dec0328e771cfe39ec74381af0f563a9c31a84611d16123c1a0856d031e141c3a3874486f71bd437d938b0e461ff428384470ada123a16bc07101ce4924004923f0452088c10b860505ea051c43683c1258a02e41f3884f1ee63d9473b8f61097a01040d787ab162601947c486f50df618d49c587231ede215c283850b05ae0dea427c3c102ca3cf420e851d109d39ce37a86f727161c743dc884b2069213e7a68e7300821ee442780649e7b02e435f88d3011a09ac017851d1e9a3d0479e81af1ea201947394f518dea4e2c4258f51118e1eac7ae52c580e24924004923f0c0a088c10b83c10cea19dc1f88051208a33841d4809b013a0d74962803326cf019437a938b26cd4b1673f8e7b127619147535045a6fa107421984711d2e3a4c2ba844b258a212a238c03300ca1bd49c5884b208a15d42258470a6fb014433a86771cee00cc03286f52716212c9b3937b1eed416e2b8857520b54dee21983a8a47f01c4415c3f507ee48fc067c43719c10026038924907822bb4067803300ca002437a938b1056212c828482b87822bb40389249019e00cc03286f7285e1bd49c58009044608a4415937b02d62b264258f7690572b24415937b87822c564258ece9057024c4154ac98782212c7d0482b8782212c80140cf8d7e3a8c73b8e67044608a40b58e7b04e63a1c12a8a4880134924073807105ea051c329865900123c8c41e84e4801349240b483c10066019437b8aed285e002425e80cf1dba3b3475a83e710563b4a067c033162a1b8a004c03300ca1bec39186f70e321bd49c58aed0cea19dc33c850b0f76295c56480f50d061a8400480cf10320eec2cd868ca6cf212c1ae8367076e112c8225249a492194c32c813b09d5499635e86b71ac306642ad8590956319cc33b86791ac22e840788ab0a37b1af435b8199030e1642734c3c507a608b47474d7f8d0639a2594c6790ce619dc5ca86751652073c6ef8d7f1c6d2bb657692650cea19dc8de936726f317dc6ee51bd8cea19dc33c85010f8619e48de80f1155d4d9e33b8d5e95db49242f78aed17ae4bec947533d8ce619dc6f550098ab2402297dc67525df28b42f88a32a5cb13fc513528f8ce628e25ebd28f0cea195c32986770cb2178c2f484eb09ca0804142818508ce04a44368013005202c403783f707ea120c1d44aed8bde195c32992e515da07fc2f44aed8ce64bec72c86750cf24bbc99e8bd701e22bb299ed2ef0cf24fb40788af6a5f74bec932532d84d62d4a5eec6750ce619dc33c8bdca5f717c497792fb0cea2bc297dc6750cf203c45ed52e5a4924b9493252ef8cea19dc6ee85f11bc54b962f78071251e194c33b865909d613941fb8123024221b4958830525ca2ba427f8acaa5cb14d4087867925ca13fc0788bd2a5cb19dc33c8c2b1a2a2edc6f682a3064e21c296dc6530cb2139422f83f697bb377c5ee80f115e54a3e3298659295149963398aff0ce619dc33c8deb01e22f92924d2490cf22efc0788ad6a49319dc6e1523f817202cc1fb49fd8d7a1adc243819d0b2d257e33b8679131a257c07889fca4231a5c174451b8646) (ReplayFast.packedGroup 6 0x40dc8a18f5d20b644a40bb912d030a45041a09081032a15c489f5081a0b644a40c291410e7a115c9fa505b842252748985037a06e0844a519130a09b0f5446d5037a06e115c8a05037842244c40c28187201344a47f7d49d226d3d1e10891310baa115c0fa9141030a061c894848b85aa44da11fc42d091508467f780ab042a082483e912f03ee1bf49da904d226e08448948177225a232c1489133049208fa108c215209a40dc8a09009275e084489681751e8e526a826d009275e05fe0c1817f030e44a47a3949b2281402637a900903ef41148a1820d03ed41161ea8068a06f061c0bd8211225940d64859138a03713841de5009842a41f27f7c20f22693e2610b91428f5b41f489b8341041244bca5e8249049608fc8994211a0fa44dc107913527ae1da4104934703ef28c489741638422086489a835d228504e610a913f1f1244c4116914305e602ec02d8fef22720f6409c913d08c20d7c0b191331fba0a0489b8ccb05ce4504894845705aa1eb20b1d131045a450c2ea8f89027244f47f7913907b20bcc05d805b03ee02ac1439137028a40249f791290eae1ecc48584d509ae04bc0be914105a244ac588833f02c5402616a93590eae1ecc26e890a83ef44c40da8461290e332c17381f6827308b409c914283ef05e40ba9129228244dc89584db05aa52bc0fb4f899f123fbe0a2913f045a450c1b8813922793e2611691432262451489c913f07b208848978aa511bd3d76114913483ef07dc9b9901a927f4d3403247e984961fa4a5e46db889a1b6a0e9c05b0e9e1d4ca0e86e925ba045c08a82d5000203447a3913700ee08840bf8f4b225e02c4899827903a644d23c7c221225d047e8a0878f1e824e2c08d83b7000a28da08dc13b0236112c89e411b8246046c08f8f5d017e24fa7aec11f00ba0b4489f813d20fa0b94898844707a6114422c913b228a01ec0588281226606d47abc1f11ea34d340344f3f85ca44c245ec7d11e7d201e17291288f630614095447388ae11cc8a04007800e07c22b7c4dd227d04e617980bb100e016c22588bd00160d8c89d8f510f62119409c85d522620a14058817b228215bc96141398176201c22583bd09aa1374894817702723fbc14294bb226122f645e8f51a28a0d7448248bd8176201c22587b107720edc2ea84d509ba135c898912922820a140bb813908ce3fba3d8c2f30176201c02d844b0f6250049b587c71ea222f423b4f51a8021f1c403844b08ce45042b78476920b089c89a48bd8ade45040bd80b105020a148999131036a21562ea81f2900f0f2c89f479184960a3a3c7c4d7227d1d8e11b87630c6d0db6231836c8edf175c22c940127ee0ee400593dc8ecb10b4482463b88be5292239c451089644ec89e807b10a90d761ae828f0ba2112c2398807117911ce1ae828f0ba20f343c886290bf10d762e883cd08961da43b2876f28021e3c3a18f27077a18ec239847706ba0d8c29f841d22764d5c8a04c91879e3ac489882091ea2450c1e7844b225e00d403286f50dfe1e3c3a194cf19213d461e78eb11e9b085c898494192821d927a0c13d1e7b41f4750c3d3227d074e0d8824b03a608d46ffcea12969064e1488341032535de6bb9113079e49fa6bbc3c30792447266dcd77284237fc2818a0099a325744b184ff12d9316e6688d3a9823304466d832318b52fee62a8d3d0646334a58dcb1b181e0ca463a4b1b864e0c945fc4b0f98220c9c1928bfa96132c245878323163526be4d0941513b126864d089ae9c1750447054f199d0e0d047454b8989fe2e2427f80f1152d3b4e68b8aa101e22e42599c6271665227644e897c996b32d45054eb3a5ba1b82740c4dd022d39ce2258575079611da734d0790bae3f5a6aec04d0215356602886750cee35626adc055021535661b3937a845719d433b80150455348e2ea85d11fb534860048e6a9343509c4d04cb5a19a2672658c4991d02144a14ec567053a02c263cc0bf29212f5e1939380972f30bc65583231a312c5665a8c3706463482576c3cf07864452564c18d26610bce1798908927f31e40a342f3912217bc17981e10b920e3c47f42f391ea0bcc2f785f5292624fa4a1c1e3117523fe47f8623128525ce24b84f50981233e9529307253d01fe119807e916701d403c88b280ff01ec03a807900ee01fc8b0914907fe053c467457d8afa25ca558c533073251fa555c39316a925362978eb290cf32c4498444180f601d4220429d8d5e028c04f807b00ee0a72426c07500f21aec13842f385e60c044a648478cc619b42f142f3929a0c2c179483b854a3c62179c2f3013e02540d0883a85e70bcc1a7483b8022008408180a1013e01d403b883b10ce0bdc1838847067621341938876954f1144a28414b82964e1a436c86d154e42141259088954f093412890dc954b44bc2db913892bf059c0c848f98d720cc2436d08721b6095487945838a660e642c18ea4909f00a42598d2311f2148241ec39f21491ff613880b701191fde2d281db1d491ee619293d128490aa615480e90585163e192858f28491ed675183cf20bd1eae05d80488f4717b430747458cae194c9284723a7da2f6a2ddc7f7210219342dd4635a06e17920dbc1af036e0b02283c1af03ed11c63419443258d0b3620b884a80c740447d78edd0f6a3f5a004c009059a018a16bc6530cb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e648281c3227a02fc116914305e604e4896805b009208ec0ff914508c202c41428281050e44c4899913727de4fdc3b488cb0f1d07fe110912f042a07fa11dc0bf045a450c179805b009217542e89131228a0a14a2a41c3847608b48a181c308960f342ea84770f8e50049fb88cc838704e48968575227d06ee22381bb038644bc121913283a7082489786fd276a0b9c89b840122520b940e944018dea0b9c89b8209225e1bf49da93af03a60b4474041d38136074c387844b22663d64465912c85cf026c104912f00920b8438787e9226505fe8a18f4d228609dc89a82e7225a0124116822320fa44bc0d78b1314620b4437a86fd27364ed40f9840127ae172c89b88c90fd245048998f8702fd10061438281226e100489942e7a27e1184173848b22661bd42099131050a51aa245c13920fa11d61e9806888270374024939b26b20b442e1912905aa44dc143834d10050b9e09c907d018611840248079050231dc1738019225244fc26e8069082e212c89d88c7067b172c3b2903484ef08a48a141d38c7e4eb4897418987aa3c9a0c1c0c503a5039683e80e50306012413b827b1e61060e03d818281cb0394024805f031244c213bd12d20fa44d413b9131067a41f407287ac867b41f413b913100920394957427781ca01240c4d371293a0b4419e91368307114489d40e5850a0a1c7f7913081bb0124010801b0052037489480e5225609dc223845908ae11442259145228244ec89e851f08261b149e58481050a0a1c898913703060622239c6ff00d109de06e91290ade037413b9128881b44c410a8209081a41f44a3912e881b085c10a914307aa41f21dfc5d702c509de064823882c71bac46c83be81cb09dc89b81630092039489880dd22521034239907d27124dc2206c277226e058c02493890c7509de072913101ba44a416a816301ca44c431d80dd2252006c0108049088e112c058913d017e0626a4e907c82c7058c8a280e5226203740a494692252032402480af050e0a0489b913305aa0c3c0c4863b02b2115c2869141110615aa0b1c45901ca44c4a3a936b0ede4f7483e800380064eaa072c14902c6039413b9145042e08548a1907d0ba2152213bc0dd225205240b180e50192009c142820505a21782072c0dd003600840138049088e116422b914522820a1410280b10572039425a84b1279d058e0a480dd02c6085c13b416382c644f4206828301ba44a4064801b004201242ee8461228602c423a86f5275e122a0b1c201041e44d420685cb01ba44a4225816328ea1c548a293b50f6617748a183cd20360a4c8a0833f101110362068f888c77037489480c90bc315bc7d8440d8292037400d8021009217bc13b8285081a111c22580b1227a3d6406280bf225a1eb489a440d8b9608542a4907c84ef51a442385e30cd6039211dc21522610846107913083131cb49fb81b501c30b540f840dd81c206248a28285226208441409133036a09ec89a81f30baa450c143913726b20b4406e912b061e088c897826d04962c24197421181c206248a280dd22560a1c89b828122660c3c05780c900521d3c9fb93930c764f920c4c23b0e9e03840c4913504ee44c413a82108477037489580e1031244d413c913704ea44cc1878277226206d405780c9005250749c9823b02b218742f04189881a44c40708283226e026c024845928ea4ed4149833f06820624896476f8bae459c3c7440d88b20384a3a93b526d6103489b876f20fa04e49eb912c8edf4f94750876e881b09fc108c7a92265057e8988ea11d610386108864301c244c44289133088e03748958855228a119c2329141227614441b1871502be18642064855888e4f7a428c027048d18ee0ac84510bc3143464b913a8423451407091310bae03848988027048e44cc22c81fc81c30b94070416382c6324483e40e181c2037c01382110409177e648913c84233aac7568211042a41f48a284590b96500c9d583d5006a450c2b9c20d225d122e2b7811488eb44f405f904520f90ef608c92df109508462ef85e08417113c9f241ffa26206bc9f493dc83a709eca2a4183a27e02fc22f8139225a016c024822d22860bcc1e880b1044e44d40c1863b050a0a0489b913122660d042ea93ef0ea61c840ca856d0921060e8a191450ba244d402d80bf00920bcc058818310a2082c0ff913304da44bc1258b228307450c8a285d108b2236c898417f918e44ea024c183009244f40bf912902ee44b40c291410ae644fc2ca83cb09ae278c0908d668307012489e844b02fe44a4108913127ca50040c29141015a02ac1e0913f09ae0ef45ce85cb0c8a45120bfd13f009244f42258211226213740bf912d02ea05e48958475226d05fe024913d02fe1c9c3a18e7282ff08448988e8102fe122a024c049226a060c113907c809322548a1818320fa0844898804907820fa489f91390baa0d7c46d8f4708ae1d5c8a087b3030a0eec26e91288093074c024424185aa0aba024c099042244c444a9143030641f4055837100e601245528015005e44bc0d785d503e61d3c37481d50492092c120913283a70844898818320fa22548a18221225e06bc09c912d015a026409e913f225221543b493d7226e061c8a084db27ca074c7a34855842244c49fb8854912b060c116907c83073d7489b81872282060c44a91289ebb) (ReplayFast.packedGroup 6 0xb2396c52f0e59176634285d8955b1a1c742484f879a2bb23a2c6050e891046208884e954b05ec58845558a52155251ec66b1c1d238e228915082370c7408d4135826a238a509c03100c9283634a93bc90f3117443c485789ae215a422c16510891a2e34e868a940b129479c465d8cba19942f4863c819f02e406749f98a5e134a4f9c44f27b127ae3578df48d1719f4345476f8ede27aa43fc53110fd27be15b934e93c735946b9853f1ae10bf617e943693bf02d467049dd8206041c02a8eee93a7050c63c4007a7824fdc0038c7291d701441b3843307490a0622e88ea837b0a040de49af9aee0f4c1e583c52221268629786cf0b1926562988481071e10f24b4c96913a5251e3bf82da911f223c1814911a59a117c04c8568920f06344334905920e28f426643bb8c160eea480c3830995236e1c788d98c164242466c60b09c522560f088739d4a19ac8c448558cea4aca428c52f0b19211e19188fb02ca3d8a396ce8d06aa12943964807988e5092401c31b053247b23f6c0f102d91fa6717814f16011f1e718814f16051ede72c86311cbd1eb623084908bb3167431885d88f5334640788aa28f1f16a4123476f8ede13ec9ff476f93ba13d44ef475385ea0bac083474b894e0d542a98c570eca24442ca472d97aa1642395c4eb01aa4ff2384c2a505891b1614182048c770aac40945e1840e284c40945df90e220c441b8773262e1e2c0cd9425100a50ea2b9ca3f18d515be7de93208a9b345c17c89c88a93140c990451f8c2a240210ec3250439141e13285ab25fe005408144e3871e1722245d32b10624c5c3ee933688ef46b48c290a3293a467a0adc15b02c2060429044758136304a234c967140a03c44ca432f86460ca467b430f86820c3c19744658792118e65b884a888f189c3118e4e883347647d344139cea07a42e3440d863a07a44994401816a0236026808c83eb07a436081f51dca0b3a1f0cbf318150efe29d87ed0a290ef667a8e488017002c1de85f70bea392a1ded3e31ca10eeea4793231cea0e147c9435d8736138a1abc6b908890d2e100907e867b1aec3608d6085cf19f47174277863a3b2a132c029002e040a121c07b08c63de2024c04922d6456412591648477120496842259b36189c710421f9472087c5068a00843f13fc7f8421193de27cc27f89f883fb12948c441f781e24cbc26241f587160e7c264893283e319e4a4541e7a8ca0ce20e9c38d1a15070e32f8e88833b36543138df882ff4c4498c4163a2ce07f4a04415f85ba136c98c41399dd6518411b822502a904a61b98872823f061c2b4411b83ce0404167411983c222ea072c433083103764d089af064e0ca44d840c582d61eda053c0cb01230b542a640498092495c128923080930954126922a80171d2c5568d86800710c404840018016000c89480010272112c22c8457227a3d648a280e52281002e053840c8007000400580c5227a000c26a813920fa0f3c225940480170124898800309aa046437a938b2736046c06e815f03e6002c1dd40dd8006135408c86f52716046c0249131027200049cd80dd227a031c22583b7001607c416885c2823704e479e4119827241f423a913e80930374024811905ca04a208cc13920fa046437a81f68233000c89a84d5000204e483e80dd271611a47a08209018e212c89f912f227628c419e81d28007037402481311e7e000c06e8049026204ac000809d027241f408c815f227a031c1e7819d00d21bd42b4811e823304e483e80dd009204c4095811b1e821542001c0dd009204c4095811b05a204e483e800322622c4c89782650baa087c8a1400381ba012417281308003037402480010006046426a812b023604c2000c0012262029e053913d02be04e483e8ea10aa1057e2eb815e8233000c02e816308a2046489d4163814e44f4000913102c60efc0afc5d502fe451208cc0a7227a04e483e8049278a3a84053913d000244c409c907d1d6245140bf82810baa44cc9f7875727361ecc37a87090775000e053913d000244c409c907d009244a400185cb02be45140bf84610bde0bcc1ea904d08ae450407285850ade046489b882f0ad2464c1ab411985aa07d43a9939b25ba1bd49a8811882bf04e483e800102bd000e0009131027241f40e191450bae116400194ba8387029c89e8001226204e483e817f0baa0f54a62913b118e44cc7a893ee814f112c09c903320f9000609c907d00020a148a280a70bbd06ee9da8790814f000413e9133050a4514053813920fa085c8a18209225e1f5c3c8861d0ed244ec9a38765198644e2000c05f0092000489e93c5227604e483e8ea108a2000489e805f027241f40dd9143146e00d42b941bb827241f402482f3016211848a285d12989000602f80a7027241f4024821722860bcc1f080b103860d748a281bb08ce1194102914122760b4440384e1077a212c00087b30dfe08420e1d1430b9604e483e83e1014e0d740e19144814f029c89a4211879e0192053c0a704ed060e0d7803500ca075439586fc814f08442ea813920fa060c1ea805f2262029c168821b225e07fe2838035127d029e0c181ff014e01241a541ff827241f402f913100ba40220c1c2110306451409c907d08b241320c1c2f3027241f4024818304f644f405883e10387119489d94c30f661bfc09c806920f9)) (q (ReplayFast.packedGroup 6 0xe162f786a110324aa41c2915517050ebe64684ff19250e165b9915517590b7e61b85ef105a0e1416f8cf9191a2acc0c68c28870b33f42348c9285bf17bc416929d05bd020e172808318ae154c29a817f0d32007460584ad0d8251ec18e831b075e4d2c1c2904304220b7c5d58db30d46208c3b0851d138d0e1635a88dd1e6e40bc15c83848a3b11a49ad8c9288d332746698b82875f2224172c08318ae154c00e831d0636236c172408382fe1a64256904301050b967b68c910c422bec6f393611c7d020e605808313ed0b7e5408a8f14aa2b0455f82a51949020e0418289823208f2041c6c118ae154c18e817f18f2157c2ae8c730636069400e81070a6a1a6460584ad28f6143435f824909d614740928fa705ee0b7c17182e519b627ac041857d04c209a477380870112336414e8e75051218bc1d788d7075a30ec5d043afa32e481c90c85b90f85020e66d895b19b206940838083232e454c23483af00723aea041c1a512ce020c8d491ad12820a42041c083108a47e48f9914d285600e49e640838e62225c9da8707010645bc148916899b301142188ee7135d32de1bc81f6994b19f46698853191a03c45404c9d96e6334c5d64c498c4236da61dcc3b1892066c76980f11bca37646f48def0d0a18c40c687b89893332463e8ce719be33649ad8f1125f930ee3b8877725521d8461d935b1a82351c97e8d4e987738f472092fd1c9130de55f8bab9b222eac0788c9c9853201c5c1cda715824a746c9482d97062dcc5d68bab064a20b25cdcdf718252ae63108cdc85fb116c17e4807900e4c8253ad3030fd9289607889c8920f18248464411951632ac94e8ce68757255c07889b682ff007418e831b075605fc63d86c1186e10442efcca7151203c45be4411998e339454492e116f905fe1d5831b0d820074605831d0bbe3534208832919f22e0c5478c3b01e214d40bf819a88230eac18d85df1a9a0ca415584ad0822197c8c9890709c9104620888db003a0c6c36084110bbe0eac18e8d4d065230dc15584ad144a2e6c0f0908d0b8e17bc1b98ab9263220b44188ed3204e345a512c69109ca13ac483c535021e21c22efc6c10756241c26a850d187614d42ef8553144a391a2efc3230556177c4984a258d820eac1918907187614d400e84d5049229d4498883110661dcc3bf8a2494eb37b4580818d01e243da483c31d075629d43608ab917ce241c52f4a758d8230dc5e943ab863a2da400e841118921aec53a8bf114ca4a741d58c0094eb00742088c490d7629d46178a7b253a0eac6334a758636305400e8c49064a0a9425686c114ea29dc0c680f10b1e0d140a487990f2e148c98b92a90a6a30a4652831294eb0c9415282c310761dc40c692a925ce0c5418981490a4614d453a8ca58c2a1b32624c6c1189230de2a98c3a88230c7418d86c104921042611cca511de2a1a208c41116bf462c7304411a0c2104455cc5351875104626a8411106220cc3b9877f1eda103c512c2a31d5e412c16184e7a86e10669fc8724882324c4207cc510c42317200ec4ad0d820c7464f8b5f003908f651a80c78c4228b200ecab9081e1b0420884ad28f60c7418d86bb061a3aa451284cb186e3ff420c8143028200740eb8433085a139c2af8c73018e09b411e80b097df02240814ba7848e09b2109c21328ee09b25afc31d18452ae625686c117de3b6c20c80e70d7630dc5aa838316be0cc46b28c0b063a0c6c64e8ab9192a188464c4ab998162e9c18d8cb719fe2ae46d6883b031a367a65bc19b0ef2209460584ad0c4248dc9ab915d1b5d2e9e18e8f55174d2fbe6b286c1267612b420c815b11ee13425afcc0b063a0c6c36086bb0bde12b476d8c3701ce308c64f8c9d16be2fba64fc69118d73ff42754c239db612b434c8f9709d603544ee4bef9a122e0c88b8c6a96bf2fbc5d68a5516be2dcc5d28325031a35fa5f7cc23193e324c5f792e11501308e152911726521a0c6114c9d97562afc64e8d071b4a32dc6de4d658d823bbc1cc8d651d5137d6815826c9aef06bc6a180e098e70a5c14d829c944b12b4a3d8ea9186e2bb4054c0a920c925a64b48a24981731cc6058eda9ae3289c4ea818d12d5302e6058c73083a359625686c109960e2c20c831d1ffa4d5c2734cf78cc613aa639cc0b18e61aec1d5c691075531ce3118cf718e6359466e4c73863a2f945db84ff17a651242a98c729acb33dc311831b0d821aec6b28aff1bd6352c0788e651076062c0c694471c89359618d8de709fe315c29a85531a662ba472380f10fdf1fbc8aa4d6182ca509267bccf71ac2188c6f3929915f535863118e5e9a7b0dcc0fb4cf78c460c745f14cd3864a42da661caf117b6377494c8e50996f063441d4bfb9bc24ae457a4b1b96362fea605c31b063a189c6058c570aa632465788d3917b6394c6ee8e35031a4a74078924f1ca2314417c8a2c98f302a482c4c77a106389c6094c738a3a13b2605c6bb0d823b6c61b8c570a6a302a62bc6c1187712b4781851d09cd30dea2485531875304e19294b49817189c18e831b1db6039c6058e3515e23b6c073831d063634e45ed818d1076333a605c6271a7a334c57a8e3917be06340cd87770e721d8499a817297ab46dc578415b82b6149a5cec53f26912c8e1949318962741547064b118d0619f461b4b0999ea38c2576c0f901fa) (q (ReplayFast.packedGroup 6 0x2e4c68c87a90e6100e607482f5003a03a419e935f00720184133914d04c6479c01d856d0636092419a809123c6265c2be81370286083ca40409181d20c6c048406181d20bd4074801d067a4d7c01c91f30ada0c6c19a91f900c250ac048c7f10121018626a824900c2478c0a0813b028a46448df90c9286a4d54a1b414b83ae077c016403981d21aec360803901271644048c13b09d901861468951032900e601c8585029603a42b6801d063a0244049806122a6465c389826104d23574067921d241a481c0649219036200d47a18a3080c315b407485850072024404984d502ce01848a3892f0e4a4f0496e936b0e821bec0ca82ad22d2098c5189156855b0c6c518834122ae45bc12e8209066a458ca14915a80c31614074809100c200e42b6809302ce051c0a5801d09aa0c7418d82490e26098413482671aba033c06482df055a51148e5926d24b248cc934892f06c206c401a881685bf4954917926124be47240d88eb3125d0ab61a08195297a1d048e293c1125d059e18d8123026e0cd400091ad04c209a4133830e8127018400e831b01ce0334019814702460cd4049816506721d0439f93472726019420d815322de033c1e4926882a70b7c1568aa28127454c389826104d2033c90e920d240e48641b0845103624e1a048c0390b0a03a42b684d50126054c04892dd125e10820a9c56d01d2161401c8093019a007426a831b0e821cfc39e93c1272624bc0b381650852048c09e8335211e441c130815321e910a685c91470e2609a406791d3238a47441b0803f0daa08548e340918ada03a42c2803901260244210c167067305940c84167a1aa04f48e04091819a039c01c858501d215b400e831b021e051c0b383390e2609a406782f5042a0cd40488191243a481c37092188673052419c416781ce05242b681670673454c2be819082cf039c08781470ada0c6c389826104d2033c17a8215066a02440b38191240d059e0d881af2479024e00e84d5067224bc9e092dd0e82024c0b38143211e098413490f5036243920b3c00104c209a48d281b12335024e19c80d102ce050c8cb80930321059e847871304d2033c88c90e50dc2444a049c1490afa1c4c13480cf2366466c37091b0807303a42b684d50492024c0b3895f132e1d0401c8031278224bc19cc339026e050c85c4339a30a04f485140938b0a13542b6807d0292024c49791c1027a04dc86a857d0dc5024e03e81490e3e0ce4a178143044e08842be920f0126481a0a5c0e9003a0c7418d86c104923ff456085650d761cb42c283550ada050c0a542ad8652299a0a5c0cf09aa052c1568339125e42e48e081670dc50ce69e092dd0e821bec4af943121a90ab68a3842122e9052e067870b237e47f48a690c90062432426a8f97066a11448fc894f08c647ac10b891881d30c6c18e80e90d820d54502810301aa12944f540e98f8625ac00e831d0d821aec12481071282156c2ac935f08aa017407491910672165c2be871304c209a406791b3234a466c8d8845106c606c4021814b05590ce602e831b049211d42c292d91a6e10a2074d35f063a041c18d80e908ea34dc3df833910b903a618e83ab08ee053c9af81070d821aec2cb857d0e26098413491fd23e2479c01f81b101d2262c0758aa681d303a4553447793fe03c44c74455803a25042ad935f063a041c4b584d506361b0435d8477066a205419c8e7d05a2068414385970afa1c4c22a83ab1386053c0b28a19241a489c30e921c88ab46448c291bb2366034422a8fb088ef00744a0855b26be156418e81070f8625ac18d86c10d7e1ad435d824908ee165c2cf80bb016a217421487bf87560c94512898487570eac4c14429a36a428c000803113b246cc214844b1d7510a620e84290f7e46c223bc01d26be0c7408384d5257615f403a871304c209a413380cf017211dc0588841050a29148c891ad237646cc4de91a4948b270c0b29213243a48344de9226938746fc8fe9423240121064208091237e47e48f88a4523d502460b280cd2382484c90e92072432482c1b0803f012121068cb9191235a0c3e8cd91a5061e46a223bc10700b6017c42084768f870c6c36086bb0f86164446ec8dd0df11f0e4b5801d09aa0c7436086bb0492156c9af87c30b2e270c50f814f15662b040838cb523212b062528f04956715941b880cf23fa43242be914d00aa040c06480d5237e045438f942f084e532254bc14f143d1f0e00e855b152e25ac18e831b0d821afc35a859f016a1f0c4e149d98856112475d47c38ab611d419c858526be27640c587c3020e32d48da8001290a373c0fb842b06e64b446ce47c383161294502835501ce4bc455991f9029e1f0c64f8e3095670d540738323290a3104554c699038d2a5e18e899c9483129464f46f995521be24f5cc9f038e1a6418649418d761ad435f86c1155216442cf88dd82ee13b2416c18b28951f0e1a287990f361dcc3e68e708e634cbc6564707862606c4520455d8d821afc35a86bb155216440ba859e8a3b2dbca308b5c870b4c041c24469a2aa4c7c60943afa45250ea1c2ced303362e42172c32311f50b7e192832314f5084654684fd152d05fea128b970689020e0c69424803b05fc17b8c570aa614d40bf801d181612b418e831b05ca020c16f8c370422048c4248db3075e0e1467c84ff19f9) (ReplayFast.packedGroup 6 0xdac616816508d103ce152832514da29e4535867d22aa126407680f3106220cc41b87930ee64c5c3ee878b0582144ca1283650e0d05b635d86c10b22062c0b680e706aa2da453b836b81e230940a7858e82db0c9441d8b63149a2dac0a793310cfa1ccc95492e70d923b4430a8be2829b310453d8b6d029a053c0cd87710eee1f6c97387391c3e05b40c585910a6a145c30c8c60862b024c00e831d06361b0435d836b075e300c6208a7b16da053c0a6819b062a1ddc41f8590829b039c1aa814c862b14d45b682a514f631040a7819b0ee21f6c9738515062a125424c8c9f172d0ebe1b58023003a0c741d7830b133a0c8c366819b0ee24b9c2b988fa8d9b039c1aa8cb48c8f0aac3b99317058623ec073814f06aa122a1d7cce506d70c6c36086bb06d60eae29a816686d71a4418e86c106d6008c34e80390ada007426a831d075e0c9c498886710621dcc98b83ab05565184438892f0e4e4f043a387410a120644187948d17910eae49888310ee60c2c1d5930d13050ebe0498023075e0c94185899e875f024c011801d063a0ebc323830b020d0ebe13186cd16c629345b0814f093214543f1875f0f0a20d41d746cd854a1b345358c25029e50ec36ac7890f0a1d7c41b919d0a291b36078830b12a9191e049831b066a008c00e831d0d821aec12491af0ab64d7c8c7864717ea2d6c5328bf109321b343b88797054e0d140c58f9b0b2e1c4c13091ab23462cac5fe46cda5521f6c36685130c262ff2323c093003a0c743238a6d149a066c3b8877725521f6c3ad86cd0d961a1453584990a26130c309836108461cba323c09306360cd400e91af0ab64d7c8c7814f061626922cfc55b09dd15ce54b896e8abb01d41364559829e37340788bca8a9b0d14623881c81270bd4049448b9b9e03c45e6441b8c462ea219cc32510760d143cc87970e6a4aa499581f997964cc453040938836007418e831b0d821aec28e81f90916024c29a896f143e282c19c899c89170c7465a41f9863a0074011841b05ee14740fc8a390a9a14d4192932b106e1e2ca12896b08ee0594245454d86361b0435d809381261be20fcc41b00460c9418e831b003a0bdc28e81070d320b4436086bb0a9a14d42c88f670aba1be404f812702f213bc451918f23060ba425884af042a07e4016909b005e1f222a6c3250ab215344cd45598fde28244b68a1d029e12647f58c128a9b254c0a9898e8a3b28141aa810301aa2aa222accdd0843188c64d441b85ea26fa1d1ce7508a90dae2528c6a8543326c3138cce8127049c27640238d6a0c6c04983a300460a8435d86bf0d820c7400e8a4106aa039c502836b05861dc43bc92e7104a106c210851d154110861618779104a1ddc39c87710fb620745518d2d2662053c0c585910a6a14543249328883731fc40e8c7c85430a8415182a5190a2faa1b5c31b0d820c740498a4106d631f420d8c750bee189c2b98c6886d70c6c00e809306aa039c35a86bf0d820c7452083a3004628140cd877125ce0dac210851d9a56353c0a794b5282211566788f9702051086049835501ce1b0418d831d003a29041d1802306d6066c3b892e70836108451f8d390853189c682442199e617dc4e78d2505ea053c58d94b4883717bc011908c86d717bc18d8aa106d6423454c436b8bee189c5468a3f151d028e17393288047106c049865f20ca2b041b586bb0d6a1afc360831b063a00741aa8a05094a008c05185ab0a0e07140df833d0e5a071c9788597019e09b414b8f308147197c8328e7501aa464a011c36b00ee008c05080a305e621bc46088e111da239447385ab0c8e053c31885bd2405106e18d85a120c10e8e18e831b171d059e2768591027605dc37c409382ce1b0435d85910636024c46e42ad829e03c453a409382ce1b0435d809282cf007418e831b0a6a059c15689ca85bf4ecc67742ad9392256415689b0858b4ecc63442ad89320b120b3c31b1a9a0c6c00e8d29055a048c34c8167092a13aa0b3c167063a0ab417c853506360b7c68b8b85152219f4152814f0a2a1f7c3f187930f0a387c30b8d1285bf059c18e831b0a6a2a7c162cb8f029e0b7a156c01d0a6a0c7418d82ad06160b1219cc14f09321ca40cd430f829e126413442c5863a0c6c1248167153e0c3c60682c518110c3e194830f1a2e054c686430f8d120ca41628b870d9603c40d542df8a2a03c474e87de858b12640a785150fbe1f8c980873b0f0a518428e8e1f182e0a940788e2b0cfa0b143c9803b07450ab660c8aa318fe2e4c6968d190f5212640a7851521321f7a134cfeb11f5099e5f588ef16dd059e18d8c7a82a7053c24540e981120e4411d40918a9a2e446958ed30e6100e601c82f501d1018618e85de807303a436086bb0072165c0c5858d0a6a007419e935f09aa0c7418d8335028204ec0a2835500c202440a99191214646140b391b482a7054c433826396b629940788bf082a72dfc54580f11955024629a84d50122054c0a6832323f249c48e5910702cf24bc96e87ae82a70c94a1291f924e2472c3cb80cd25521b342278238829b2db453d80f1185d02468c891ad02a60c94191814f188101869af809100c205345338b5d181a30240788730829b0ca48fc91ad220e00cc19482ab1ea621c2048d35f18da29f45b78c7101e246448c291b5196205347a740619a5a)))) (q (q (ReplayFast.packedGroup 6 0x20c4ce406180c2461a066c4ff1959024e011831d0d82296c049850309fe294c52b8a3f155605fa049c31d149e0c6c52884d50492024c526832305564a94378881b104a4c5c3c5811481270c7417a895280c3058407181908073024c066801d063a00e407a806108ee296207ac31d019a024c01c898a80c30c7401180cd00722644030869d06363dd44c280f5133900e617a803883572f0c27f8bae81df2eec19280ef02a500e60668039063a29340498b61003a2d8c18d802316ba2d940c68061029e13fc24c83bf16d906469af818109dd05fe52e862714a9058e18c817f02c6145a0bfc6191a25058e29d8d18819b033401c831b02c603c453382f512b1058e049831b1a2a033606680e700721b0475480f11856033407386c11d5203c417a8a0682ab17fc8cc414d864a153209ccd8f1bcd033606680e70d823aa401c813909fe1eea09cc02301ce1b04754803914de2b1c17a9094819b01841528023003a0924066813915d60c9433e8cd326424ab42a3856f10364c5c287831303661844a1f413980c2007401180cd01ea2c02066cadb15c2334c2a08b9b019a055444b876c81ef04645ea40f58a76334a079c5f70bea2b8c08c8ae480c3039c3608ea900c103467708b7e80731b040738ea9063a00e42ef40cb81ce29f45b780f11d5231b201cc023063600e4073831d0d82032c7548b891a29032e00e831b00721a0c18e80cb01a22a54528849916ce4bac35181cb0b62166440d8a99040e3bf42e340d181e22e3a065c31b00723454049c6c1238500e6155868309aa0924191803901264a947b186f11036206441280cb286e4c5c3ee877b0f161c7c392929f11f60b6c1a1941d0e324ed40b28805036a08e411b84030a2612643c88b6701ed024e19182ab0d06039c01184d5063a1b041248ea901264c5c94f88fb01a20d147d1879b0f2e24bc3bf871f05b650740da82370c2e194425d801d1596053c6e540d185561a0c1918093262e23ec066929f0ee61a740b28cd101a20b743bf879b06860a3c3b487670ed61c6c9c98721101621140c88fc914ae03d401f92c681a305940c580cd0ee6039c0879437100a051c38f87190dd201c44058b95258e00fc0d881d50db203d42d884a30bc1024e19182ab0d06024a01cc32305561a0c26a82490072024e3be879905ba139c1a14039803a039c36084d51d52024c19182ab0d060c741249317253e23ec0668039068a3e8c3cd892f0efe1c7c16d941d272606d411b86170a1e122c0aa403986464c5c47d802301ce1b0426a80d11d521a0c2b88165158e12ec01c40d186460aac9528f630de2206c0659437262e4f0447d874102ca201411c85390321024e19182ab09aa024c66986f1255a50dc22d93c281270c8c15584d50492024c82584e710e1024e00e802301ce1b04754831d01a203bc0798dc9158e053c2a38839262e024a079c53b1b9503be5d8853b175d034615586830046007418e84ff097603445e18a5b029e151ca3087870f9a1dfc3c9881d25ee06e42e794ba81a30074011868301e22b6c2a3803901270c8c3be881b1062343c40e916d0ba6058a01cd3170c764a7c30b8ae68047007426a831d063609242b680390046024c18a80f3029a0c8c06880e706aa03bc34182c102fe06ac3b99317258e4a7c47d81b1019a07e41348ac5097612f42f08617027109a619181ab262e23ec0668773258e4a7c0d8803f0d060aac17e830f10ce09a4287430f8d821aec0c5859101ea14d438b8871275e50da17ec32303561dcc9639317253e06c434186c10d76126425e85e10c2e09a40c585910a6a1f5c82542698c2e1a0c19187b91afe219c22d85cd0ec505fe35d86c101ce0d54077832302fe2b8456784990fd20eac134417f89aa1aec36080e706aa0b043418323066a191c36680f109161df43cc881b067a05fc0a78d0f06861a849af818b270a07bc14585ef0b2e21dc0e590ab019e358c1ec91f485830c8c36086bb0582298c5e68bbb029e0c3c47d8535262e16443cc918085831a0c191856d03564c5c94f88fb03f2295c52c84990622185c5f141f98d06053c0b287b910ce0bf47d140ef81ce0d5419186bb0d820cd426a8a39067a4d7c0fc8be9179629845dc80ef029e0c3c25e85350a8e47d42c68565019e47dc8a584271d7507e60fc8def01e22c0a0fcc32305561a240fc94250b1e1ee443387990ab22b7c287861115f907e619182ab0ada062c2c88535126221c44189437262e4f0447d87410ab20642068c0f30046053419182ab0d761b040498315003a135418e80d103f20b0c3b892a90ef64b9c47d87c70d12503c4988eaf08b63e2a0fccbe9179629840a794610f121e1439c883703f220b449840d181e6008c0a68323003a1aec360831509aa0c74124816d17ce06ac98b88fb01a2062c19c8fa30a6a043c27640d186460aac26a85910a6a412c068887083571b0435d879910620d14416915482db0c8c15587c105861dc43b992e70f32045647d834301a3034420c811482cf493c986818b0ee2164495493e0829b053401180f302ce14d418e8ce516fa06ac498416786361aec3608166829b0c7407383550bbd03ce011831d0126007418a8bff0d761b040a6832502da14d416080f30fde29e461f814f0daa304a079c325058215b4073835501e50b065b18a4d02a62daa079c0f301e2) (q (ReplayFast.packedGroup 6 0x634065814f187e3aa419180e720b9032e75480e718ee043c633408580c2024401c801d007a024c3608f97143a470c0a94061807a00e44e086c11d52039c01e80390122024c7cb8162807b02440498023003a0c7418d86c1148200f404280cb0616069408386bb06164ecc0c6816d02e203c40b989b31346053c0304173893213f426087d30e762b244df41718616281a0b6c18d054605b40bf89b682db126407882ad058626cc874877681970c2c4b54085803a02141858960810b1b0418e8a41003a021418589fe810b1aec00e93b30616278418e86c114820c2c083809301e200f4048818d0636008c0d284fd232d00f600e8023063a02440498249007a0c2c50b403d8d82290401e830b137100f601e830b12c500f601e830b140100f60a784d5093203c4a4687710eee1f6c97387390eb6352428a8c131c56130c2298425007a02142a787e50e010246011831b1a66007418d809300720c7436086bb012234ac54a8c71148234340658d2505be13f465b40cb8122007418d86bb0d820c7401c8d2b148234346388a9501264e7c67784fd1a7a43aa048c0390636352c360831b063a02445208d148123008c18d80930d76024427e80cb0d221ab4162816d0c1a08420b6c14f055a52342b892f50ee1032e25c80390046007418e831b18fa2a840a7816d26360e143ef4091812600e400e831d063612e436080cb02e20be40488c7c82e305c43e987792182066c4d84171a18232b2065c4b901961cc40b88ed2819729f4065826711a232b20b8c0f106162562049c31d063605c4049830b1309024e18e8171004600740b98b7d17a62f240c6814f13320be40498b6882ff053c0494173863a297a0b8c31d00722f920b6d40d1a9d058e60092e119cd054e9818ac8822b38740a7810f18963e5c513410fa61a4c3c17240f7893232b498d8d49098613f429c8619084616e4021840881e7304c8418e4881df163c6f740a99d523762049c3230f060b9201cc0ef022a024c0548039021e140c42c85f50bee03cc18d8d3e81e70c6c08c8d3881df045404980a9054a00e4011801d03361dc43ed92e701e603dc077911726521924173814f1c3e146430c8e4281df007401c80930152045407980f7049213540b680230bea17dc077850102a6374c6228f971445054e08c8e3481df045400e8039012602a407980f703361dc4973802310860b9c0a780ee81ef066c3bc88250eee1ce42a487e9210503ce04980390152045401180f701e6445c57540f7812600e4054819b0ef2209408a83c10a061524352933301ee2be208ac093015200e400e84d50d820924087811502da054c0b18171155603d20b8ca691f2e256a0b1c19b0ee61e643bb873901062b246b986c1155628fc1124153812600e4054811503361ddc39c810f003a058c564815282c700e4049810f25122b2a0a9d28903361dcc3cc8ac50106373a08ac10f012600e418d8115251233cc68a8093007202a400e831b147e058c0a984291f2e273a0b1c19b0eee1ce43b887db054a0c6c341885308522a646928cff029e4cc40b88571084e145a0a9cc0f0c4e301a08ac01d0636043c04980a900721b0408a8aab19e50456944819b0ee24b9c3ed82a51a1a2a440a78162821f008c18d8d33012600e4054819b0ee24b9c011801d15d203bc0a78e1a81df304c72340d186124f24a0540a98046331c07780a90072024c06884ff194d034687d8a83031a0342077c0a9012600e418d928918d902a618d8c7b012600e436080a901de140c53f8a3f15562a043138a8681df255c077881b0ee60b0c1518f9714c903d651f888881df4c8454540a9812600e40c680a901a303441a3917f0f32192c81e40d181a203bc862867d19c903be0c685b501de1a8c32582c30eee1ce43b0817326b615fc226834881df206c41187350ee61d840b982a70afe10ac2c440d1831a092435291d51036208c39a876102e64d6c2bf803b089a10ac75d40a98a0603bc3608ea9063a140c07a80f9004602a425284cb00aa024c01c86bf0d6a034498987990f361dcc3e6930d05860b1c32586a10b6a043c5f683a3190d043e5558f9723bd03d64d98a3f155626d431389ba81df1b044618a3f15562312068cf9701a2038e5eb8c8a81a31b0451f8aab054103363138c9a812700e4011801d063a0c6c360809301c603345bc8b6f16ee03445ba80ef0a062dc451f8aab16e6189c5bd40ef831a03d41a28f630f3a2d6c3b080ef1d1903d67cb8b5b064e2dfa077c53526b503460c684ff1cf20342066c31d00462f4c0718093003a0c7418d869d007203345c3818d01de03d429a8339179903d62528e8d16c60c8c7d18d7f1ec60d1408785ef0a061e6c2748b990f9a1a540e18bc7246e2f12077c093003a0c7418d80cd170e063401181ab100e2f32066c0e30126008c00e831d063600e40a780cd031a03bc07a8b8509fe32b4984931a81eb0c6c18e80390046024c071801d019a03bc0c680f51f2e2d741948b9281eb0c6c18e809302a62e4a077c18d022903360a793310e6e1ccc39d87390f9e1f6c3fa879d019a03bc5c280f5022b14ec5c940f58af2145c2bd8503083e2e02077c14f01060d1419180ef0a6a4d6c28180f481df03bc7468b6c81eb145c2bd841f08922032071c0930046007418e831b0072260c4c78991130a053c84187390f3a) (ReplayFast.packedGroup 6 0xbcc2f788bb264607940164647896251c2084c0db021118ee2f785c881f7168c2d280fa8c33395c3128b508c23026c057848e8bff168466a44af81f610320bec17d095d177e8f48ac68b9f1a64a3845cd8c462f8a2d9c0d50206014c2d941b98bde517417992f90cd616940dc45b385e617bc2e485c5073e10022d7c3991dea46221cec2f30bde17241c4839c8b4f14fc9ad41a7813a02b40d34599944213fc50145298a521b0a2c7c53f218d03be0778e168b1b141c48f457d9ad235d20adc4a70a56056c06b85268af702649d045738cee19c435984cc8adf19dc35784a70ce115662f785e68a9f145401645499db220c22a3c37325e5150629086bd0ce114e66e08dd084ff09fc3c742458a2a091207dc10101f5146629984a90672107c1cd84d28a2f15a40c085268a2b3cb426644fd8a02261a25bc67d0a76431a234c5f708d10c0e50a84f5141501b625b806d0be20bd4519406d896e17dc03682f513d101b6036830286df18846f3430385de12dc18185f1146612dc18185f11a7e1a74005836f1bc60bfc9f68cd70be238249fd869d0a2a389424f8547106213f472d45159de614e21b7c303096e17c470484f50a290c0e17a851905de0c0a0b0c0d702c10c0e18182f514210c0e25b85f705ea27a428b82f5057a1a5c181811506de275450d89bf093e12dc9fd8547106228ec27ec54522a90c0e27e82f50a9212dc28b93fb0606206c40c87730a8226fa2a4c2f51d32281a2a3c773054a317c2d788128a83210c21485408a2b0c0c40d82070a29150662f85af294114e631392ec8a2f0bd451382f514220bbc27e84b705ea13b428b451985d6266228bc5f713aa1a040c6830322fe223c411853d0ec215fc314862710d114562d992f289fb0bd44b544ed944e13e450844e78c423832261c125042101b634c82f30bde08049df92d306964ce4a399101005a515c036827b07ea015c11744b785ea28b207dc0fb005912d619c841f0fcd0dbe29486af0cee3bcc76d89dd01ae0dbc06c44b3864a4ab2257c0d50af9128e29f84f90759122e5788ddd253a2f6a049c5530125120e0b2897288ef278c29d85451acd11a63108d8488a70ca495492e7263214d447d8149092510ae18a8d7c865f0bfc4f440e381c63014071832f18d1038e071832317ae307218cc4f9063110a624a88a488231294208442786721332212c297053602c2211c09b2595043e04e80ad0341003e007810e855b003c1564211801e08420d8c00f036106e600781b88367003c0d9414b801e052a20fc00f15d91036007840c83eb003c0fa4413801e104a121c00f0485106600785a68823003c3794409801e22f20c7c00f031d100e007941a8803003c73a429d801e0a721ddc00f07750efe00794388567003c15943b7801e24ca1d7c00f16950eae0078482873b003c1ce4245801e09121d1c00f1fb90e160078f7c86d7003c7a54365801e34da1a4c00f19950d1e007882e8163003c058433d801e4ac2016c00f00590ce600792a2863314dc44743158c42360a189c2e3115d02de05b829e859f05d40d041f9870e22da0cbc40102061fac083414786be24ea007c861060a003a085c1e904e502963378cf680b7016c16740978a563b5202fc8750cc21f9a02ec44b076d016e33784d0803349f42ea9242801f218417a8019001e23ca00dc1f92399003e189890d0626003c00d822300b60fd41c683148037088c486805b1f3d003e02f805d00b6006c0078097014a0bfc305822f032e23641c994b2814b0c5404b805d00b60bfc05285ef028e016c00d800f02160e341fa40a585fe0c2c45c831901ce029218cc0971135029644f90c31295025e05280970282069c18c81d3129a0c5218cc31312190c5649a862711f90c4e17f88b906260c5434183190bde1a8440d8773261a227a18cc4b9001e006c085805b00ba051c1fb83f50fe20dcc276831112350c5644080f1113d0c4e185894a862313d4377430f89ea4bca17ec4e123b90be60fc91ca85bf2d343158da885bb213c494911e85b7181c1c986ad0d723be2162cadb15a6151457542ad80ee4272153c2ad22fa0a9a160c01d04e50ab68cc83a6854f46641d242a1a50a0f0c9484269927a18844a442679c6e380c6ef8f091ca9084634c84eb2326199c3378210846f1a04588421199da1f2a0fcc4e109ba49d20dccaed099d06c625a81b083672124257910e836312cc01641ab8b2e05ec2c64191898e12da0bfc4fb142105ce70883b11cb105c69538e451c2213c46f5416d9bd607dc5f2400785aa0a44003876882c706d411b4153908a5134a1a411589ea281a070c2d50e920382087c079122903de97488ac81e70264056849081df4d0471c40cb8a7614dc6b740a9a54a4aac8b64093895a13a2048c96b01e22662042c7b71cc901860308dab0c562d3a030c629166500f631486271661008e2558bee803b00f401c8aff004600e400e803d0122024c0308cc90d8202146ec811501ce02a2042ce1d029e03c4a4687710eee4b9c39c80f280c3007401e80391c5a00f401c8061029e338a030c09300c203c425c8091031a00e400e803d0fda1cdc39993010f9e1f6c97380851f6a104438480f71c3d0216a468cc080c302440c68039003a00f40308dcd1952053c01c803d012232a4077809280c3024401c801d007a024c3608061010a))) (q (ReplayFast.packedGroup 6 0xe619780388cdf188c6824237890208da197c2ff065d186672985f11cb5163e7268e4b1ca6155631880a88a733f045f1432f865e00e411e85ef03c60f0437044159dde3bcc253855502b60e0c20a41579672055c653448b94ee2bec5248a9f02ae2a2201cc039065e122c11e88db0da9122e01c864887f3188472b439189ea2b5201cc039065e17bc985419f8da2067c43f4115822a284211bc38f07f105be0a4816e836704e427f8236823b125c56b4039823a06cc2f785af023a0cbc0d985ef09c6120401c806d25420e046f393631c7d0e061c0862514910e066df93650c4a03c427f9097161906ce01c9004823b00e45a940f596b24c745a44039865e03d408e803881eb0cbc3718039065e03d408ec8d9019e422a07ac32f023a03d40d98039060a13b211bcda30c4638fa0d9c32f023a03d408e846b065e01b411b838117b6314484b888901ce074a08ec889023a4a9c197848b07fe17c429c81e527d904761c8888909160cbc0d993ed0d2a04744cc45398d2a04721c8c46b00da122c11b838183662f4c5df858f17cd06ce0368618823b0bcc2f793bb26720e041c8802d023a06ca20fcddd09ea38021cecbd309fe2eda188c6810d0630ca01cc41f00720cbc2408311071a17bc1fa80710ab10c4619788db0cde0e740f285f1091500e601c832f11120e4c46c4039862200e420f832f00da1a742f788890cea07848468665220214e422f92bf1f1d0c4620f863d065e01b444481e111b20dcc3b283e9066a0c442fb870a862301b44bb8311194e2e5c19294128e17441c93c923324da00d42e889368bef04e427a84359b2e188c706441f886a0cbc2fb841f0ab30e34299878103a63bcc25484ab17de469a20fc47b05e6074c3c080f90952052c179841f03f6408ca368558886b046419784350dc712044444435865e1a742f786d30bee11ec37180390d2a4e3433286570d8610d49dd83ff023219ba371c119254e19be036869d1eda330c30cc5b50c422d9c62e45f7823222222d9c5b711bd16862668901083d03be6f880ee873b0e742f88bcf09fe2eca29cd0ab0e1e09aa251cb0f182111a695e8538873b2f445da42b58cde0ad49fe432f873a0cbc234839d0bea0bfc519439d88d217bc1ce84a3085616840f085b30b91168632e84a388d217d42fb8e4b073a17bc30c81e10b920e640dc439d88d217bc385871b08561b8c6af81e1211a17241b98aaf08d21684151842b0e3213d44f484a3073a35ac38fc11d23251c6e385846900da17bc2fb85f51c962f8462c8de303c20a8c28085c906e62bdc38cc0f112551c2e32e86198bea11a430c45a180da306a0f2cde303ca38ea234c5a1023211a4215415b82b63b6a31dc63b1642188c592463b8c4a18ac6aa446988d217dc38585a10c7613ec08c824900da4fc47268c511c0228b41aa8ac105fe1c1c72980e70e962f6c69c8327261a38843b8877325521e6478b93d9068518ee2d081190b4217dc03687071a723144124863b1ca5168680285ef08d22d4c2d094668e171c2c08c85ef0e1611a42d0946720091c5e2818a268e1717dc0368c511c6a2d4c3858d3904922bc4389c503254a208c3b08683031a45fc2bf846d27b11c2e2fb8706882319dc2084709808a08ba2ffc4a50a6607e420f8ea888d311a408c8dbf0bfe140432e45ff8bfe072c234806d25422d9c9b78c5c8bff17fc234463b864e18ec85b4707860a28b2380d29915e11bc62fb8e528c774a94412878b0e0d11a623486f1145911a631d84691ca518ee38086f10c7610aa380cb5304921bc418287012642206441292a90f1634e449887078152116c9ec93da8e0301b4628448b891638d2378c5f7085518de31086368c7714046ee42e185c208ba2d9c3990947128c0dcd0011cad04a625885ce80db01b409485b3072618ec0dc83930e0112ce5be8be709662e3a371cb9f0bea2f8231dc1e30c75128e2fa84a28db3236480244a38de2360a0dcc6e3057a04a403682f30bde06e42d983930db228ec51a8a33142218c42518a271e0a172425486cd89561b3236cc393277516ce37182f50db106e6094806d0d32129438383931d7e06e42d984ea8e0f04a47cb86d9946617d44f4412985d601b409486d917c217d45cf8be30e020e3c20d470197c6236430046f38c562ea2377cbe30c03189458241d98c5636ea094c6e303b201b42f786010252378c2fa8d5f0de604e2094c1291c263a6458041298dde04a42f7806d0de617d480281e105ea1b82379c8db071e12041f980710da904a62fa8d6b0252360a378c6231aad04a603685ef0c4a04a459346ef9c1201b42f786190253078409485c88c031b8c0ec86ef1bae37b46f390df0c011bbe371806d0bde1bc437782f50bea1b540f086e08de3396c73085f51b124ddc31188db1b7506c60d885208ddf076403685ef1cae382471d86190c4607846d885c909c60dcc6c083cd1d291b8e03686d98bde518a300c4a31b85076603681d903c21b620ecc06d03b218042f78a330bea1b8651a89e90c46138c4fb46d983b21b5651a862512f517362e68ba88c9327dc3118a3487ff4b94503421197522f8c1ff8bc883cb4a7457b41d9824601b433a82f30c9207940ec82108cbb360c3128b268c93048c03685ef23261712300c6750bde16841008601141a197467886488d9b07940ec802c8c93) (q (ReplayFast.packedGroup 6 0x23bc6c684f91b150476311811d02b30e4c1a984ce823b047428184fb1b2904766a884f91aa503ae439869d119a35b2063cdc309f6357a020c0c70c020a2402081f5018e016c08c823701d5031e14481f5008205bc063803900b611c40e5811d03ca36fc45d929902b107961c784810476513c1f8411d823a4a6411b811902b32b5c55783b115ed047608c855481d72efc5cf83b117c101060b780c7007207d408e8601083a092434186a110461d8440d82070e6a297c5e98bbf176e06349ad8f13061e46542bf8319089a0104075876d1d76225c0ac8e18823b07d40b78289018e00e41c086830d422064124811911b607942ce868d08524a6408e44299596375c3898d5e83eb05bc20d862302724a6455e416f8512016c0b78277083505be144868300721a8440d877308e24c340e580e70b0605bc0fa859d117606e20b7c683018e00e4350881b0ee64c34073828908e2072c2c1803908e21a0c350881b0ee64c3401f88230ec21cd43128623086a2af46d1935b031a14d429e85371b36124c75d816e8723127c346428980720a2421483910c422ef427a8bb287231a0c350881b0ee618847e288ef072110a614486210dc50a2614486211eda1a0c01c86a110361dcc98680e7111238040e984fb08550a263108289018e3db434180390d42206c3b981f50c2e233c667428996a63db434180c700721a8440d8773261a039c124888903a610ac7d687131fa907d6986842925d5031e25d8fe7018e016c01c81f5098a0a2408c854685131a0c350881b0ee612bc1448b8e898b08dc33742b395621fdc28c918883eb07d42a3427795620e648c4938f0a3107d67f381e110e619ba08dc1f5124a07a408d8277287a0e7c15940c7818e12ee17f805a818f031c01c8fe7056a2e3c3418d1b0d3e206c3b9930d258e039c0e585830cdd12be5468a9307622a6a1dbc8230ec2137c2bb40c78072031c15acb8f0d061a8440d8773153e0a264778d14818f031c337860b0b5d031e0638289171d031e34180390d42206c3b9866f018e074a144c6211a5e344494e8a9880b728d402d89ac83c7188460f405b80b61b52063c0e70c424c345c5405b8d0600e402d831d018e07a44ea86a11036209498b878b0d35055638589e880b7016c01c81e3051205544c586230c4213f44c488db1325055634186a110361dcc1518471261a072c3108ff502aa23bc50341558d3a216c4ae81550976007c4b34289856a188c4c48559130e13ec4c681fd05110ad634180390a5e0a8c99480e706aa134c31082b5129a0e6431189f109f6276a15aca0f09f6188c4f2855913e9078e34e868300b600e4350881b0ee6078c6688a0711de0ad20f1c1e30a663fe215ac4ff1321078e0f189912706140c252898709960e4c144c6211325078e34186a110361dcc98680e709a63aa49bf862107261b82085c1db0b8d016e02d89ac81f72ffc62c8c65064a3e0a02dc05b146902a65a38d35165d016e34180390d3e20943c5805b01f61894054937681f7151c02dc05b09c6163c14480390d061a7c40d820701f60edc15a81e30b8e042c2aa43b781f6016c27180390d06163c34f881b040e078c68a810b0b8e0ad6335866d0cbe1cac13b410b86e6131407382b504ed03ee271858f1166016c00e80390d061a7c412878b10324aa440d931703c61a7407d811b095e0e7c1c583b7099208a4116870d03e2042c36989df019e165429a866f0a3624c4672458f8daa00e4341869f10361dcc2c78091261a2662048c091140d163e01c868309c61a7c4ea805b02322064954881b0ee614e4311930d01ce3b1c4fb40a981524f549ed45559bda15546f145398a7245b45f345478c4a2c7a271d3250512163c7f342b58cc60ad202dca3500b60a242a384e3183630d41d889a880b7151c02d8c35185629dc74c89808a8f1b5499285470ce24a94412878b063a078c40d93170d37146c4df45478d364c92271d3250a8e4034207860b03c6138a2a3c5470c46188431289f1141e236c4ba4547a54a206c103805b264a281c11e860b0a8d1a6e33882890b1f18842c745478a8e4ada338c69d0ce20a2418646719a3e19c44e883b1138919c69928fe70c16078c271866e8adf188c67d441389023c1435d8d2706da214202dc05b081b08f40c8c60b07260fd411085c883071254266405b80b64c9207dcea5156203ea02dc05b0306078c0c84397a4a62c5a0c8c891200a3a9407dc0fb0b05060e5a9805b8d3a0c3411e81e10b5a0924397869d095e016c0d28873091235c40c1411b863a0e5c20985c70cda046a0c1d2072442085c116920b21aa04061e7818280b7078425789250cee14bc34d805b07160e7c2de840d056615bc0c88671045a1c3202dc31d072e104c080805a895f2494a2e934b0b920e7c25742378c1608da303c60525a50426263810886d3181c0e1419186d20642399c0c315491cc635a827082bf1a1c0af4465806e1192206c925081907d649281f48827249420945c18b820752397c28926491cb64b486210e5325948eb89ce8bbf177c27f84f915850a2617f8288810f021c7f04727802e022402a91a68e370224138c27304e20a5c123428985121c6a392c05507511c6e4a18b528e331404505470b8a02281a380c7011ade13d46b1470189f614046e346e39bba1c045ed46e1a78e2882197c1e12009) (ReplayFast.packedGroup 6 0x18a458c42eb85d60bfa34dd0d5244e482c90c83c91d610c061c6888685ff0c0417d804105fe28e2346cb1f0c5234e2344c62713f519c608a8a388cdf09545ab45438a8625b231dca3d0999107e20f908e8c3b13cc5664619809601ca30bce350bdb18a45a445df82ee24120d5c1ab0342165a262c5df078a13122efd10307a649a20d3c1a721f116be8f084428b1f02bc8d0457f9bda437c6f345778136027432243e187c22c522acc6890d92251c41943e187c20ca45f98c6e85430a841e883c507964a02150c2a1078e0f3493f45558ffa09aa2a6c43b04e108ce449823311a9151e30c8e648a8728a40c689d68a7b49b492c861d24f114e64fb8627145914a66108dbb0652326a27ec6af0a51138e3138c20817b02f413944df8156026414f44c58792441a237c46f12f512ee9cc8e22895f18a4628448b810a4a5a16fcdb90c4e394201ec03d05bd11de3148e50877b33d41de8b090a6e3852237c629145910ae9c886a08853150c27544218d2a10642f6441f879e45da20dc51122350c66a3c83d10631104e4b8897c881f00a41d34403a1fe0f3c93141c98392003c2f642398472360a1cbc53308850e3e2ea85d121e10e0687283cf24690cce1e983cb21d90c8e19190ee865743bc1e7924686470f2492241a38136068a0eec1dd01e64d1424841a38156068a065c47713c6032c6bc42dd86560b7218cc81106650b9622f8590856b0e642444289835e350c0f94239a1c236220f2c46f1b710776057945281271a640918092836710041d78c8483074f3c2ca415999d20ec46804157835651f209cc4fb141d046e038848107e103ee1c6841281eb3cec20c840280b7304c6b0819a8083010462e805b05fe010407a811b007203ec53b8c2b16d204e460d40fba01a43f49c886a11032305495480fa8273140494c40f99562160c75280f901fa100207ac04102364dbc02d82b301e9046e020840e81eb010480640a99886309a020c0a90272046c020868300b600e40ac80f50d42206c41293170f16055c0c18cdd1cc24a7c127935c83070a2434180390d4220943c5881b040e4c5c5238b37162e0c8c17283450292053c0b28e2912e6512459e41598272046c020868300722f8c151815708e21a8499481cb1036039c2c187731b7e23bc57d415782364012054c11b008202a409c868300b600e40ac80f50d42206c41293170f160a240c18cc502ae2d1a0c1cdbf09fe2bec0c6919519b9056608d80410d0600e407a86a11036209498b878b072e2cb4191929f068a0d0c0c6824f148d02a6020811b02722f8c34180390d420a8c99480e710361dcc96381cb0306208c3b080a90c56095c0ac858315f623bc85e8dd482b300e459690bd157502a65a38a47253a063459b858302b218ec28180a883072c746988a9d253a344c2c1915e82af0c8c94f824f068504e65a9811b8d06010408d831d01ea00e435088250f16206c98b8cdd03ba146a08dc11b00821a0c02d803917c60a8c09c82b302ae4ca209cc04117c60a8c08d868300724ca409c815795f603c46f3413997c6393401c84710a660a8c341932901ce1a8440d85b10306204a08dc0410d0603d401c86a11036046c4449317063a20943c581e90365046e34180390d42206c3b9804117c604e408d868301ea00e4350881b0ee601045f1930d01ce0d54444894d15f600e434186a110361dcc98693171c1a360c27d884719b9046e01c804117c61a0c350881b0ee6046c09cc15711de04e208dc889008203d401c8be308e2072c34186a110361dcc98680e702b2046c00e868301ea00e4350881b262e01045f18471039620943c581b38a3633720abc04115f5046e6da8afb1c7e1a0c01c86a110461d840c68d691a6a360a07acd45008301040d9823903ca046c0fe80f502ae15b434180390d422064954881b0fba081c98b84d5091618949bb83270a9a45b449893b70c66184c87e854b164e12646a4850102ca13020abc68300721a8440d931702ad03d611c8683036600e435088250f16206c98b862501ea122a11cc05b05fe00e402081b303ca046c0fe86830d42206495482b509aa08e408c853884731a0c35088190ef64aa440d8773261a23bc0768b0122da08e475742b589aa2b2c34186a110321dec954881b0ee637b45db916d1d5e0aa411cc6330471079634181b300721a8440c92a910364c5c3108b5f199e4a7c30a916c8367016c17f8041023600e47f381fd0569046e80280410d0600e400e866f0d42206c41293170f16222408d81e90a36108208dc68300721a8440d87730082046c0d9868300721a8440d877307020d520d9c62303ca106a08dd0050632016c1c781b30236218a1c7c3190366188c6d180390d061a8440d87730632010431185031112355c75f838181ce4c3420d43198cde4a94412878b0c46368c55e9313064e36ea187c621083d0a2607f811d8732342a08dc0ff023503ae3118c94808312ec02d8289008203ac08e8277176e13d45df411d883603ae02082890d0600e4350881b0ee6016c23881cb023a21cc0758237018e23bc2808aae83eb320427d8ca081d711c40e580ea823b1a0c01c86a110361dcc08e862303cb04e44778abc823b00e41448041023a1a0c350881b0ee64c34073894d0c4605be21a84fb1aad047634186a110361dcc98680e708e2072c08e85df0c46))))) (q (q (q (ReplayFast.packedGroup 6 0x15b40c991a8836b078408d81190202236c3cb857f047216f42f782eb01ca107433a80890802032411689af087210c4361831b04c201043c986a51036085c17a8753040e0c8c0488cad036a466c8d991b100860032080c8db03c2046407282490cea16b48538ea50b8e0e24114811b0876007418d858904c210cc21b81f700820ebca2c802d019207d43cb821705d608b417a8753020107d62f7863d0d161a8440c92a90efe1c0467590bb03e91dfe949923b251a08b410b8363224a49341e78c3883ef07842e3867501ca08a421d8ea511b604641b9860903ee00746c38e1109e637aa0fbcaff1cb200741758d87076207dc6e24589845218242c4822d0efd07de65981f717811dfe0f0867501ca171c21d831b0232107412480410c7a0cd4705808522e6161c886458983c208a433a80e50b8e10ec00e8ea50c12236c2c482f50edd16260f08ea505d6107412485ad045a085c17a87530efe0244000858923351dfe3bf9157035e456a0b6caff02da338a2c4c58923510406048919b236a428c080919e8f7f427c5f2443b8d8610ec13940e58cca1abc35a811903c2423431e85c70dbe019c072877c8dbf08a436f47bb83c209c2140c42d0aca0a0440783a111ee405c76d42f99fea10fc51c401b80360be23dcc01512711ea6036843e86670ccc86983cb21a90cce1e783d324410cae199832a8f3b318c32ec43f18a118ae28685608b5f16bc583433780720cda18ac18706d50556557879d0f52361c0aa85cd1aae189c3158d7d03c22c9a0aac7a91b0e0c546af80f10cba1e0c0aa90c305ea306a32ec7a90072361a18ac3151afa23d419c865c8f5f453c0cd43398fee0ce48c447a9861627a2363c6c704391e761758b9e8b4f081c3b985a689c3135c27091da87030e041e590e28f1f180c43a47798f161de43c2805a897711449f2405180ae01421dec3bd087e03be25d80ef1c090f1e1e3878e897703bc25d442f885e1b0a3cdca2b134e0c9c4e6401b89ae006a3c9d0f50792496a3c7c3d5219d1e2690c83c921a9103e009840e8f03026c521477b8a6600f2230c4610c89056646681588ed70e642e445838b0605623b1d443058d1c6e013801303d908ce11989448917158424546d982160ce478245bf880216fc38d448b877a122a29dc53b0db1042e2d2810a867319ac41e8338896b052c136438b8a5e12d419c838b09951b360fc88730d9a4622371caf517be03c46f045af967603c452545638b5e1222267c2991ed1122e31e848a874b209c1d284ce8a931524556455d8aee29ca1cbc5270ac5079672281e51b0d07160e2855482cb14cc371839680d705949d2405980d60162012c011004a0e9ca3f423b8b5a418202cc08901fa0e6c02c411b80f21572011c2eb071a1e040e9823b0236008a3a5d41f14251c5e3a58a0a8b43175c92045198a6614642d0443f8e2e01021b6c4810a620e344288f0513f2165c1b6945f087d1d262d68b5e8e5f18a458247178c420c1451a46d98a7e2b42324c3790e91057e954877b02bd188e40d88250ee64c5c3c5805a863f007418f45cd86a622222d3c0f1058e16e4916457d85d615061df8bda86d3133428a84cb11ee040a0fcc4a903f10b6e1b482da814f00fc05342138d5e15020cbc04d032d083610682128a4b14043c144558c4e36ea1dfc627175101de03b807b0a490d4e0ac8119200907d60fa84f519050b963b58b3483630efc0d841b982661ec42c8416f85ca165a0acc45502b206e4397816e837311540dc81590e5e11543248f970e2e1d8c31189e68373056422a864905d614741a9816f82de188c21a84fb1b05056622a815907261b620acc57d05d61e3c01c84550b4e06e46dd86a5104a1e2c411876110324aa440d93170ee605620dcc69d0da61a9440c92a9200a06e400e903b1b7636d43188da31e3e366a2d3c57d0c921e3c01c86a510461d8422a85a71f2e188c3c484351b062e7471f45a78d4a208c3b086231b0638fc4b48d348afb11542be835387260d4c782457d8afa0bac32484550a3a06e421a83b11aad15f63c482eb0f1e00e4352881b104a1e2c98b87730b9a188c6a28afb00b633722b7cdfb0af905663c981590ade169c3cd821d00b62ada3cdcc930f8a2ab23c9cd03157636840418c988adf1e4c55a805b1745056631181590add14767cb851c8b4f2e942d38a548f27323c3118cae8adf15bc68e449f893e528222ac2eb00721e4c22a47978afe140411c479385ea192222ac5cd0122115488b8a3a8f230e7c1c581b28b9f129475485150b9e040a3c7c2ef0c911e263118e608de71bcc582478381e232247dc869e8c930104182864882ff05fc4f4477f8b0e43940d790ee81c70f8407183b109451df611482728ed718ac5ac47639aae140c6d1475f9b3618ac5a2474b89fe28aa38cc71913d913f636884fc8e93140425f4747a4a62c623a0c099272d185e3e8873c8bdb3da430b85ed09fe37721d5c3ab07ed1cfe29981d3117e0ce239ec1bf186100361b1800d11c51cee586862b18411ce619e85968e6f38dc579818d1a751cd60d1835a8e1b1c345ab405180a209c20b9c1731b0d1cbe1c9906e8e1714bc385885080ff251444288d51126240c03f89268e27203c3e885aa8e1b18ac6dc40c7818e13d42808d6a8e174f3c0d546e3a83210f22f6c5ed0c5213fc59c42ff999e) (ReplayFast.packedGroup 6 0x694360804f0fce12a425580b9035602540a540b98636069435d86c10b0a1be404f814a809f030404686bb0d6a0c6c23a810f034a1b040f8801d0266014c28f804f0b0a0dc437c817901721aec35a86c103e2099464b81610d761b0435a81f100a6040c28f81e111ee107418d86f902120b24132825d003a19dca5380fb05e20bdc39e863f0446053207dc223083a014c08180c9061e08242f340b981f602e2027c6bb0d821ad40f8808d00a6147c18d810f0182099464b804f034a4b5405c86bb0d821ad40f88265192e4b540f093268183023435d831b034a105465187ab0d76105411180b58f420552046c6bb0d6a0c6c23a810f034a1b040f8817f011a22a42498557070a0d941368edb048e009c4ee408d842202d404686bb0d6a0c6c23a81a50d8207c40d5851f018200545d34211816a1aec35a831b034a1b040f885850a3e27e437c87270172243a05ac31b034a02d42c282b30d761b0418d86f9121e0e6411e414d8cc2198c3f3810301920c3417b82f1294e0e3c06e821102990e3e4df925d09460e3c276c3d502a9128e251801b0a7a381a21ac5f302a90c361869211061f002c51c80c724ba1532159c39301f6222205ac31b0d76069400e870a811b0c6c0d282b3016a0232159c6bb063611d4087836502f6069404482b3019e2142159c6bb0d6a1b040f8851e811b023467089f882ff0ab443580c11be904563338e631e09031e063811502fe2c4c13b843482ff13ec08e80c702aa008c05cc88911fe02e48024023871a008a063c17f09ea379c310817f09ea031c1878dda82ff031c1878e0c818f031c08e8115046e17da08ed2a705d600e408e80e702fe2f8c70684f90d024ca41528cc682ff18840bf8e0109f23eb20bfc115023a039c1758039078e072c159862502fd0ace27c86810ec62f4a0bfc43505662cfa08ec11d09da38cc0e9817e823b13b41e3811d03c22cb2276c50309f235ac0e98434823b074c08e817f8ade18842d2411589da28ec08a823d078e072c01c869d103a206c3b9817f129a039c163818385d61312011c9f90046060a2d2d33f02a9164e0cd8cc68b130bac5e945838a6e2b822b2c4a50e55153e62f8cc68a9b47fc9459295203e1ef4a37406b80d64e9a186c2eb0619152e03686a08a3f036c26943c790e60d4a06cc05504ca040c99385bd01b10e761e3839c8647004c19140b987261b62001c0b9000507de1ed81f682b322ec0ac451795621b32262c09317c907262d481c8876f13dc1db41b98e7e209a0d8c0d5037101de03b81b088270f0420944c391f23aa2259c035127e0aba245c1cb01ce22ec2c140cb83c2032c1a9436d8a4a375a1abc807198d060e1c68a3f09023c141b68357094e4ec4a2f8182887746e4933912322f649dc21d9224890739941928d4a887705ac2c944399d460f2481f43bf80da06d472c439da4360f2486c4339883a173219bd0b30da50aee15d9326862f036c335900e85e31a3c3c74193a4de473c8859171032649da155c685208d08461e983d12215053600d8d6a820307e42a740938dde04045f38039103a2064954809317923c7c9b48bd3177e0074155814c82032f8c3098100829b2f9c04983370642019c0a68211020105367b68675029a4acc36884b285570fec080cbe70cfa2df40498bc902022edc52f814f1a921f7c3f187cd0f0a1a84a30843881273db4049833906a505367b68101176e14041ce899502a9024e0808bb7029a14041ce84f502aa26645df819f012601020a6cb7d029a2da4155803917c62f9c7ec83291036147c9a1414d97ce05345e98b7d00721a9452f88250f16020c5c782f1133105365f1810116fa00e4352881b14be180410393170a5a3db4357850d0cea2edc2b68fe3171e2f9c2598cd3029a0c943198615062e120c2a5433983c21bca080c3390de60efc5ed833902010efe1df83399eda2f8c30088a1067110e60368b6883db00ac00b81ec88671c8c5f244079e5200d4a444401829e51821e1c327208d0ec610f906887131ffc50943238042009c261427b813609ec31a42cd8f1a101a130c3db275207da11cc5170ac10836286856483ef00dc03241f580e2087a0daca2d0be228e20c9c3d309ba0b3450940db820e040c06d84ca82fb0bac08141739e1a3c2c361416d807211c2080c1e106a503e603690ae81970bac0f088db0196423432f810101f21ab43b581070b9200743b7816d012246e207cc1e101961724080867501ca03e418588db023205ca0b6c373007205b20b9c01d05ea01040b941018cea03940f080cb0b924d2c2a686c281f30c6c14c843a8197032c30481191cb2236c072867501f214b408086c281f3182408c80cb1cb2236c07c8101803a361c1d88e1081f307840be80f9019604042d2860911b60464072885510f616fc38f8d6d091505f606586091471032e08085a503c20394065801d10aa21ec2df817d025201020bec5a50532200ca168247060a1cd2065c1e110e6046446d81010b7a1824072867502fa18f40c9831b21161b0c42a852d087235b42b09293250e4a5c1e180ca832718f402082eb05ea1d4c3b78091237505f611481190202236c3cb82390c5e16f42d2865f0cda07841758249036a09b4139908b0d8201042218445041a50b4123845d05ea0ba404d80ab08ea08b43a98491012204ac0be869b098a)) (q (ReplayFast.packedGroup 6 0x83c2f440b7845202da070c67707fd02de33a8673016e133c05b80e10ce618f4042907881c3038433980b71cb20ae414586750ca619640058547024e083c10d82270ff24b6c960818f084a0484274855f116a50447df85d32061063e3398e590cea151c342867908662d5c0c785d31f1a09d60e78e50831f3ecc0e782b0824f063c14b829b01c20ae4329865b0cb209d4058812705ae13bc45a945a84eb19d4339800b044e4b6a0c7c6750ce602dc7b440e1816e0ae433a86730cb20384005854704ea1fe42cf818f0aba09e20c7c29b052e063a13cc6790cea19cc219800b16ae0adc13c87b704363ecc81881cf18b50ade35e86b725921ce213ac673016e396433a80e10a8e1a1414582f50f6e50448238d4a81c3135435e86bf0d6e0adc1078fd7035e09d417a926520d23d14004902d02e6038409b8f3284eb135435e86bf0d6e096c0b9800920d1096e33b8679020d0966168843e816f19d433c80390c7a41e4162825904ea3ebc16482dd087e0b44313862117c6073c10782ef044e3f5c75182af0e9e50bca648edd04b602da16ece4d0c62394a164c67507f2392a162c0390c7a41e401c8ff30c2a19d47269433087d0ae633a8908856f086c7d742b38f6a0552158c6750ce634ec62983c31ca90a9e73f85d71d4d057e19382a3092e0b0c3b8877702be1d6c260428d88e2122c861427184aa0a32134c43f1c6909965e9836d15c5098e052881b0ee6024c62f82fe84bb088411685c4849b308c131412985d604a43794247967218a46ee40df8a02037a074c1cb01d10846298802509021102101c2eb012507fe94592950a2247fa066c54118be03320f8c5cd03961dcc2a08c5f199d079e2a08b6703c5079601c85cd039611c40f1c1e3189d03a607486f283b3189457d41c189ae0bf200cc01b1c12070400c40c181820b1429d8ad88393029421541c58a9e2f4a0e0c5d10b41057693d8571242d052e65e87210ed9048e29880e502b903a662f8746814b01b440e80a527e6152a052c0a5002e01b440e8b5901d201b440e8f7081d302940fe80a5002e01b440e82e500da20740ec40df8a06375a052c54b0cfe01b440e8e5b00da1a9440e80a505ea1c62052d3bf00da072440e81c50382052c05280df01d2079206fc1c10296007443d854b0cf6191c20c8606814b007443d854b0cf6048c8bc80a51106156c0f3802d0406037a0f3c0e90b9907963448a2e82970724036881d03821d1419182690295072608c81c0838b01b4352881d05ea1c5a0e0c06d103a4dda0dfc6570cea1e8a08fc467023d06ce03a843a814703c405141ab83c205620d1c0f1058e0b9ca21417f82fe094412a8fde82ff3e441268f9482fb1adc35f835b0ff1058601c90a8829b28e403682f882532d9c39d4125a15a0d4a084c1a3069104060e585cc81eb041c33b891e819726640cd89be817b164c5e940678e6e189c55f8d07031a3692029c22307e901460288a3f11b22222028ca3f0726222200bc4a50d32014406580171f2e014c02b80670cca05842b940678042014406580171f2e014c1c180570d32129433b81bf0c2e2124092840903820284321834a80a72d5475b86b300a6321403384a502fe2122010c2ef1f2e19dc252869900a2032c00b802105ee02f430b8ac1190a06fc91c8221034a1354111800b0e5a487c86c8465243502f6175851d034a088411186d7017a01b42a140bd844218e2010c01703be014408080bd004203d205ec101017a14cc0288f97082222fc0be83548203005c33286990412088c2f440179f2e005c51f80bd81962222033c2eb0a0d005e1778109002e0bdc2c085cd2905005e03380170b960144084835505ee0b442528677017a1acc2998f3b034a173415385430096080424481e52442488c869920524120f8c0ff40bd894a042426640678212032c00e84a5017a1acc268877d05a20404475806703ce529c36f410184920cfc14c826b04e651dc02286e70dca1c0c97182ae817b007405e822904d502f600e887b002e014464285db094a19dc4f780cb05ee042405e841106ba053205ec699024a50b4174401781960bdc3078017094a04244134017803a0144084835501961a642528677017a13443598155190a040409480170f02525c2aa40bd8212032c17b80510356002c05e41ab8d3219dc3898c84817b007425286b30c72134402580bc8253032c02886990cee32143898051190a032c34c801d094a19dc16e80bd002e0402084c109155103d62528677025203d2084c10901960bdc777817f029a14cc393417f824a05f2065c0e505ee007425281e102fe0e7c50280cb1cda1344026833681970bdc35c85330196520a0bfc01d03c221ec02880e5190a168c09481b282c30bac0948102820316ac39e8015038901463368051212604020a6c5cd05bd040615882b705720144444853328fe05342ff81030b01014602882b70572040403a802d070e19a43c8888882030ac428e82b70572040444482b7003a1eea080c4a5147e14cc45f810080a30adc00e8050829b0074252808906ba014c13840bd808a02f4039410985d603ee08384c90b9d037e34a801503923cd421040c189aa0b1429f8582808f134c023851e805312949fe802909d502e64cc87af137d00a606f84b10052004c75b85730b7a0e92046c31902a9013e04686bb0636) (q (ReplayFast.packedGroup 6 0x2ac08483c10b96195c329811b07ce40b42f492d703320a14032807901861bd4838938b0486244c828411b8006217c055411187820192084c3c10b9641a474d83e7006a40e4032835f0dea4e2c9cd83b908b241b42ee94411f9d02ae00185cb00a601d433a867702aa027c05590691d36032680583c920720e8421b8ed70512031610b8fce8157055403a86750cee028474383c51d1e0e842168437083a3a4c73384510076095475d40a187a6055204fce7b07a63ea204ac1550cee037c594407987a6115c51b4003800619d4444400380a601d433a86bf0ce602ac139826b086e025432980030c7a014c32c83c1013e139403c947700fd027e7518faf20e241e401a845b146d02560aa860f0871023e3a58308810b3a3c73d81471cfd020603a822e80ff0f0431e80530ca619cc32c83e70086139403286f5271601fc04280c71d623f3a03fd06d208241d41af87d880f318f43398e9b00f23a9a033c0750cea046c5a9400380a601d435e86750ce619dc32c845f0006025404f80a128f6046c14e82110b9a01fa001c45f00a601d40f68043000640fc75190111f5e019c06187110b0a123c1e0841d00ca1bdca17871d06123b7443c905106c20df435e86bf0d6e19e483484bd02e601f60a0819680cf01d40018ea300a63ebc0f6903f00863e1403e86fd276a019c117407d80ca07dc0a9406780ea404481688cb05223fcc12486ec8007014c0f680430cea19cc30783c10212048406280030902019c03286f70df61bf49a3942f0e424ed4088841d00ea1afc35b835b0612020403e8eb5086212ec7bb408188be1af432c90191d9210c480e846509aa08e203ec6750ce619dc33c83410522065468a84ff0e6e073c5c840678ce601d433a860f090210741e0805300863a3c73b8e7b1e3201f41af8e6708623a4c22884bb26a61e9c314837e8007014c02186750ce6183c1e08121018a01d4040800300ce3a3c73b8e8b1cf63c641af82171cfe06bc047876927ee1b74157824101920b4473781371509023e14882710492023c73340678ce619d430783c100ca1bf49da806702233e649eb8f6080cf19d4339860f0782019437a939b00ea1afc35b835b00ce3dbc10b8f65096609041688f15026e1fe2033c6750ce6183c1e080650df61c8437a93af00ce40641af82171f7e12cc61c82d101921fe409b8f25275a044449784511e920b2c80e40678cea19cc33b8341032a34542b684ff00cd03167d48e9b204a3dfc0328a370dfa116422893b520da412446588c71fd902060408fa91d3640947bf8341018a52f41198ed6810301d435f86b706b6010c33b813101023a3c73b84bd1e323452098c0750d7e1adc1ad86771f3a3e647b084bd06823452040c00909aa01d435f86b706b602047b984dd06be3c5410b818502623d92040c0650dfa4ed437b942f0102089c80c8ecd052208ce12488d2844f002426e84d50cee0d7c25e8d1506823c940c282171f7e04c62598c3905a2032409840039dda3bfc77d8ee91cd63c1c1a08261297a114412482551e02000c000412180ea1afc35b835b00a63ffc743900b1ff63e540fb86f52736085c7dd81af055e09040f993f505a23c841da87f9001204dc77b404382423a3c0218e7a821316141a48109060a108a107c2f5087d01f633b86730cea183c1e080750d7e01f418482730e0a4d1c50985ed1d3507b633a867303da0f9c30741ed80a601d475190111f5e40b401a81990e220d242c283c10c22019420e84370dee3b74a17830883333a8c01a807520221af433a86bf0d6e19dc7c2819908a241446ac8367085a3b7439280c502e506667518227146d014e11182090ce6194c32b85e900a6396431e80579a4639a2029c0530412194c111865700ae17a40cc83730cea19dc33c80390c7a41447518fd720f211441b185d70afe15441e0850103920e8498a881b083a10dc0f682071dba092425f82cd2991047e35e86b7050e061c39c811e831f175477841818ce619dc338405380a6088c0aa8439030205541ee818e8303088c0aa8e8f030240e20ccc6750cee0d9c21683a8813319cc0424079818e021203ac20f013217bc03a86750cae194c339807881330264114807502aa0664113c3d320d1066603a84ec831f0f6474d418187c60f6c81f4153a0720f748344121806e00d47ce40998452089c75140798bd2002a03ac09900f21afc1798075078219d4339820f044e08a410d8fd71d463fcc76e8faf10f608cc128838904b2223204cc229013102de33b86790121026604c8227043619cc1e080b71472054c751812100d215b437f874306721734240847920bd054e3398a390cea01b43fc829908dd04863398677076102be75189211db902b633a86732151026605b8071013202b405786730756520c063803920d10266182809905ea010204cc09913fa0c1433a86b70ce60484212819910fe0b7a090c6570ca619cc26f829f171a29cc13d808505ea382c818409981321094055c67516a5026617a830500e2086c19a80b70cea19dc04c843f08d2409433a8b1a8133026405b86770cea19cc055817b03021584705850d1d1640b47b78f491f32054c2da8266815719cc70590288133026405580b70d7a19d433986590a6a048429182ad0082382c8168f6f1f32049e2da8736824319d433983bc816f02dc32b86530452) (ReplayFast.packedGroup 6 0x34e472987730f1606dc7e68f56810b095c7c6407f8446000c03383f702a901760838ef0808719cc33a8476807700ec033815500060fc201dc03b044619d433981611d4500ee0018e9700ce19cc33b8e9b089600ec021805d00f31354338405d9ab23a4c375884a80873a6c03a80051cf639fc01280030d7a194c35f86b70ce619dc32c82731cce09546a1889d11320abc2cb84d505a210a4690403b800a019c0aa8075045e010c1538e7f0c0a39ec012805d1ab2231c4368e671d0600ec03c8767281501e60d7941d0dd202640b1405d85ea000c74b844b00ce3a4c1b180790dd6017203cce9b0d7a1adc32c84d509ba135c7378e9f02763c8c0c284670b2e0e5a021c067000a39fc73d81af004a07cc14487571cce1ecc02140678006019c74b83cb1d35019e00183cf07a6415a012c067000601d474380051f7619dc33c810705ea039c03a9007004a1bec39086bd0cea1adc3398305026e05048058f211ed6165ca4e840b103e15d41a18dd717a61e642d387730e6e4c34054406780ea3bdc33986770cf2019c3df82f5087e19d433986770cf213146ee80f115e1019e03a80b71ded0096034807507be402a002c005000619d43398679004a085c82f84330072019c13a80750006001433a8673004a085c82f82090d7e01e4135870f05ea0efa012c209004a09243768249042e19d4339804900723da2024c07520223ebc1258ff2804b085c1048025000a19d433980490e1e0bd41df8075000640447d7803513e641e446382b320a20f042248a368093085c104807500061afc13580790f6a085c03a86bf041209ac03c8049004901e6339803916ad012603a901100923eba012c209000a085c75180390ce619d403a8e8700063a5c728867908661afc73d807f27a6073c1398d591d2611249ec4005800a01e410b80750006009400285cb0d7e417c3da808f04120212024c03504ae22b2012c075000602540fd8025000a172c33a8679042e417c3da808f089622ac65d8faf006a019437a86f727161ba448990511ab21bb47f98049080e026631081d4812b001403c408f8f6a0fcc0aa408584e63ebc6ac803500ca414420b94c2804b001400180752022401c74383cf0c0a0552002c0250b96000c10084ed078202142e587fb0e9a4e2c37f8065135600143cf806681030f0404080858bf610fc2fc40818e9a11ca033c2091f4900960018e97004a014e1e68154808735644898e92804b17bc1fb8003800617bc04083f500a6010c03380252091019e03a900b1f521afc6ac842d04e63b5c2e68098804b02041e080431d36014c7d4803500ca1bd49c5802500060d8c49b81890b96019c83640438086000c2f7882b0101010e04a822b011e02140298003004a010c0558eb90062027a055c22b008600d404fc6750ce624dc2e5820505ea06d204ac08f010a014c0018081004a010c1e080750ce619dc20e848108f610dc04a8f95006a118c26a8170812b025475c8451006228da04ac03500ca1bdca178309126e172c2e886411dbd023e04280810782014c03a8095083a10b421b8fa12006023c7674095800602042f7882b0cea19dc19680530cf2356c2e6876501290266339866e812b01d435f82730ce619dc33c8fa120063b3c78082550b5d021602980851d2635642168094808717bc32b8653050a178c0214085800602042f7882b010a014c04ace7b00ea3a1c73382550d7e09cc33a8677065a19cc33c8d5b0b9a16bc735408581020d8c04a80531cf601d474380250782000c20e84371cce0c2438294011e4e244c75385cb1d850206001815507aa0d4203fce7b0b6e3a3a03dc07502fe3b1475c824b1d81019e1428460808719cc03a86bf04fa09ac01c8b57013240547d9824b1fed009600185ef00a60202001c003004a19d423d88888007021401283c10006014c02190691f520f9c81c8109018a00d40329347028e41b4464906708ae4f92021c085004a0f04001805300ce01fc1f38043015e01ec05680ab00ea4e6c04f80b100ca510437e81bb1f6d027e7c693ef1f2101ee1e080650dea4e2c9cd807b1f1a027c75882871f6502c6a208fba80f70f04a208fc306be244c485885707723f1c26a8fd308b201ec08f8fda815f014c012808500ce085c03f40ad81860e8a055c6f50221027e1e08f9d06be244c485885707723e8426a8fab08b201ec1a4811f1f6501fe1e08faf07ea00d403286f52716244c3b2905080cf009403380530b96000c1fa8faf00ea40441e086bf05c208bc38786c504d63fcc11587e10496107405740678ce619dc033817100ce02b432c80e120f60c14020406780a6000c01285cb090e019c0c3836b0cea01d435f932c80cf0094042800300a61af435b859100ce05e419e828300fd02160128085012b3a6c32b86530cb619cc32c845d08be11ec23f8e931d3e1394109811d09ae3662042c0251d460f9c0298003078218143f98ea7042e0212012c00300a619d433981550156183c2e5809f1d36127473d8e9b00ea3a1c0aa86bd0cea1afc3398677074210dc20e802504e6399c04a8255061211f424284130e0a46f49fb80b128820a0c73f409f8cea19cc02980ab0c1e172c055815500ea19d433b809f01420322055cea3014241a203cc2171d45000e0018053015601e43028fae80f302ac00180790c0a3a8a03cc0350006)))) (q (q (ReplayFast.packedGroup 6 0x38b2015c5cd039605b461e4025801e30f456e803905460a340518dca801f0bac5e44009888e31246d64007887e394a002c2d10081000e3a887148003001c00180710cee19e40838003000e01c43398677000a01e40018007001e0f0400280010d7a1afc35b80091e1e3bfc1108215045a3bb477885b302e5003e001800707d6000496b80050d7a194c35f86b70ce619dc32c8071004a13542758009020a3c3c0b992fb001d0096001800700e206040024007800a000400186530ce61964012800700560dc409e92d709d6085406380571cb100ae00080030cea195c3298673000e00ac0aa825f000900960008155000a19d4339800725ae002c1e5905e800b000400186750cae194c3398025000a41a4015c00b042a1792012c005000241b400186750ce641a496b85d11cb201c4977400f8ba23962003c0010006194c3398219037d00161168002800319cc0078a390062000c35e86bf0d6e05540158143045a000478383d102e50006007933d0056000c01780750d7e00041398305042a08b4059826f049204f40128155001e1af433a86b70ce600147bf900b1f5241a47978fcf000e40941a38591024d00be11080028003000ca2780030056050c09e802502aa003c3398677005e01ec00080331ec23ae47d4816b0c3a0022019c0030056050c012800f17ba04f401781550ce619dc33c81cf05ea0c145dc8a61172205a478e800500c9000603a8eed1dee0954000402f82aa194c33986770cf2196459d85af1e0e13cc2758b408057003c9474025801e000c33981451471003e0018025028a00ac00786750f5228ba007c003004a0514015822d001e19dc329865920d21394181402b8056010c017802b0006009411081450cea19cc33b86790f5200cc01d807d029a3c1a01dc0750d7e09cc03a867520163b5c12a89788067000c1108fa8805f18bc01592ad0642000c0128221028a02ec0aa813f00e60114009802f009608b410a803306b210fc02485f500763ea403a805d1ffe3c8477b8fbb06ea029a02ec05d1f863af41bb80d080bb06bc0f9874f0dd2222a024c0751dba40447d78fd71aee3cca019c00300ea194c32d82d100da018c174402b801e000c01281450ca619cc33b865909ca19c2007c62f0a6a003c01c90a0801f01d435f8003004a088405d817b001e09ac0a28675145e1ea44bf822d0091009633b862f0cf2009429a802b00ba428465a80310065019603a902520160d047bf405d80660094001807505e601b4037834700e205f2019c02b004a14d4317867502aa00cc02e83ad0de1017601581550066010e001822d20d100ce27d80088057000c35e86bf0d6e00ac0aa803302863c1c280803b045a05ca01dc6750cee4de2019c00300ea0114110833900863bdc00080d11dd900ae01285350cee18bc00186bd0d7e1adc0218f07005600e40b990a107da165c38b402b8086017400140258066000c3298659004a010c01583ed09ca00ec032907120d2135c0044065808619dc00186750ce619e40a6805d827a41da01dc0030ce619dc0fa8f068057009401986770c5e01d433c802b007601748058f7f20ce415c2268f811bae2f4c0788aeb02964ab202ec677097a0dea01dc043000601c478386530ce619dc32c84e5043d00ae01d802a8087000c33b86790286041a01dc6770006194c339865909ca07d2015c0030cea415c81c8f8107d641a40368268804b00cc33b80030d7a19d432986790cb2055406f802520ce415c01d8f812072375c5e9804b081e0e9c6ad802b09ca3c1c03b80f1018100ee33b80df0cea19e482b8f8107ae375c1bc8264804b009400140338d7a1adc2c8403180e2000a012c0bf0f5900162798008800700ec033802500060cfc1498769268e01a2001c02500060014033803b00ba00c401987f905a212cc021807f00ca275203fcf6104463e14036928e80cb1b6c1a0928f01f228ea021c2d10ce63dec7d2937104463cac82f82e300da40841a08d4a8067009400180670076017417a80690dfa4d1c9da828f00ca010c7bd93d7006609249f2845b20c6095c7d281bd049e3fa2021c02500ce00ec03486fd276a0a3c37f8743008601fc22685fc80ff0bd403486fd276a0a3c03280690dfa4ed414782930cea219c7b840438076009403380690dfa4ed414782f50db64f5c02180658cea12ba021c03b004a019c019c0690dfa4ed414780430ce619e4262807500760094002806700d21bf49da828f05260bd40aa86750066072c0e7822f23de394a019c6730cf2131433a93b908e2394c2f8808080633f2c7b2803300ca00dc0188fc31d7a35640348fcf1f8e1bfc2ba84491615019603286f50dfa1bfc9d793b50e864f5c3d28fbf1fa601fc17a88091fb6113c51b407f8ce619e426286770ff20b441718f1b0766045c51c8a07022613d434080d310a500ce19f83050065017601d8067004a001433a867300fe0cfc1778305069a1e740428249011e00ce1498769268e0194019805c811f19d433c82930ed24d1c4d580650066096c7768efb0e360b542e18ee2810b1af435f86b7052a1da49a389ab00ca00cc02e80f704b63bb4111818f02e5017633b867900b901fe0c580750076019c0aa8025000a01fc11785ef0c0a02144568679006600c401a8eed00fa3ae2042c085008619cc33c84c50cea0724314881b104a) (q (ReplayFast.packedGroup 6 0x9fc1354077800a01e40118021109a01fc1cd8387075e0214100808300ee1aec01780a510364c5c29982eb074a109c31d84ab204608a41188273019e021c9088321133220a44df408782aa001c01587b1025605dc19985950e5101de002807900fe0e6c35d80770046021a042c00500fe0e6c35d8077005e01e40118085010f0bd40394085810600140118079004201b40aa841d049200ac34e81390c1e05543d09123019e161c8bd4083800a0bd403c407f800a01e429982eb1dde134c39382f501b500e6253800e805f145c002400d85d603a42e6400785de0d3c0028007005e0034002860b1d7e070c1dd80d5038d0036017800d000a001c0638159039601e4094400d85de0026002800d00f20bac2e681cb00110016041807f007206ac0aa80050406281c292896a810700140158a2c800b01fc0428305000a00ac041408585ea003203fd3770072207440d87731b7e080c03f81cb058e03c4042407f807236fc03f820302b20554292808583b2292203fc247010e021403f4087840603c40158af0810b00f434e85ed08de14040aa802b033e0014041c2f518a101fe87d8202801b06ac00640718056029441187610e5201fc00b86e101de15e4038407f80561ca4007859900fd02060158e5280ff28bc770807080f3008c003404980561a7457884c50c4634e2004c03900562f64004940701d63332015c43f05d6029440d8773005616b408080cc805701e43108203087e029440d802b0092005c2d38de680931884706804900f316b48394049887e029440d820700fe055485a82030ee618846f3804901ce01e2024c2030c4210fc052881b0ee6012403cc19b19b9012621f806d04061d24052881b00f2025c1b985bb0b6207340e8862100fe05543b982a90d022064954882500560afc32884a119ba1de411d831b009238fc55683b70dba082a03cc203087e029440d87731032003c55c8c5f010216c403c4081810210fc015801709cd020621f80a51036003c103807f02aa19241b7407f841e01fc011843f014a206c10185eb0ee6066c161864d0c9e192c2dc85e1194d01fe0118203057a0242015c02b05de10fa03ec521001d01ee249800e805718a42d6868d005610fa03cc681093d00ae05285ad05d6188413182ff0e5e00ac5ac4077810e173203ac2a102a901c669783571c7101be116922480d703c46ff4069935e0fc40aa40678c4e283a032c1570b2d0006000858a80c700042c6405d80020aea02bc00101b10136000842e8093000427e404380021b0a011c2eb004500ee6ff8cc68047008c185803a80470bac02e8043147e008c02b843f06223bcc02686e1001e0e3429983bd0d46206c3ee804880bb01341c6853309960c5c0e940579472013602e80430046015c21f838d03a603f4026816507f614cc265849501ce3bcc0078a3f0a2e0ef428987df2602477a02ec05703a603fc04940578a2e3da4026c533071a51fc28c810b03a6039c07f8043147e42a4063865d212e1312025c2eb0f7101263708a21218e11ac21e83fb2536283a021c2f505d600ee1c685330076004c28f403b85d6074c299838d0206013418091e5088500ce29982eb05ea147a006c1e10019001e0198517000d00ce006832f000d007e24489af02a9003600383c7001a01041828a06801b001c45d803902aa14041a9841d05d64e4434f88210eb2206c400869d098a1e0c57d8a7715ee2c0415184712186167431885d9003e00fc0768fd1035e126c24c86dd001a1d7431282350c3d00c6296800e800f10fc003800518a1001e003830508dd00be21f8706800f10fc17d81550062001c01785031c6900be2e681cb087e079a003c2fb005e00c400381550532037c34e843f06361e745b3909717f64c840e5881b04d61dcc98b82311dd60932003c43f006238d4299841d005e0554003803b0066003a01dc0070d3a10fc3ce81550a064c8440c8453199d00ce281932110461d8440d87dd0ee6092421f869d096e11b4578879d261a4fd4073806b0c5a3aa482a40318da20c6c017843f05f600e40198c5505461a0c23893290396039c37180310b9900ce00080390da20c6c017843f05f600cc01d92b509fa003c021881d2186206c3b993170802039c3f3824c808700040178033063600ec27e800f0a623f8c496843f00722fe40a78655045a3d6a01dc43f03c900ce01c843f14e22bbc151881d103620649548001262e19f418d84fd150e003c7e88b2306523bac30d850e805f10fc17d8bda80570a940214025864e1dc43b992a90f3224c44168344801f003c716830b1435003e50d800f005602940128add005e206c71085a71b9500be0158add004a372c036800f00664a640d18501039605542e68125132a19ac32f85a310fa031a015c033005e003c0128dcb00562b7494c8501046e0552012ccbf001e00ec21f80a510361dcc62f82a50c4200947178d29008720943c5881b262e4d743eb941680770bac5e48add0076010c44a8043006617340f581db12460e2c50d40438ebe09dc50d403b805e029441280251a4a32e43bc8e2e8067386c1758bc9197e0a940128d2915ba06347178083064a1b1c41d87990eea37cc07380f1262e072c18f8dcb282e3adc118825322fa2d14112839f0aa90096177802480634ad43f34025860e0094716802f887e3882012c307004a) (ReplayFast.packedGroup 6 0x2662017c2f7000100ae3068000804b1824000402186e202fc2b1401f8062022a009c013012a027c8834013a4d202848814011801a04b49ce84cc801b14cc29780110026003401e40138002004c0088533003e02d416d803c803f000435c80130d5a14cc32f825d002200f2009c0010c12004a00ec30b00010056301800080271dec008c0010a660c2c00886090a710046000830b0a661ae4356865f120e14e2007c22d00d1003600082db091100163548001800a029c00040098d0e1b2c29a854500f5001e01c80248003001c002818300fa010400a80090056053c000806a80130024006801d01ca01f40188e6d00560214020801500021b4c0358089001d002601580090066012400a82eb098a01c4202400980221894024803500260104015802f00021a1c00486c90c2a0bac26280710f5d00260238831106e1dcc98b878b0012007c02d84c4803f0c740f4851b05da008200bc017003e0012014d105014249c200fc017003e3b1c003401f802e007c1cc8006803f2d5401484c90a6614bc02882eb026a007a014c0610a6600a2030d1930992424a028c051004600a603780178616018475486b92766130c34880170051018618586910aca005e17b801703fa018200bc01700dd018617582f7015214cc03040a99d522d547cb80fa80c3005c03040a7801209dc003408781263a4203fc30700fb0c14004406da24e106c865405380a6488c27690d280a7026402990d8804f17bc005806d0d1e21d4055802700462222013c02708be17bc036800b0d1e21d435680f305021ae42b4807f021a130a013c5ef00da002c3478875004e0c1c0d34027804e01b403e830b00d901f618385ef00da002c34788751ae1009e03690e7004e01b4043807b041a01f2043c30b06e101f605384ed217e144486840278bde01b4005868f10ea1224079807d010e247401380d70371029e27690d6810f17bc036800b0d1e21d4079939505023f94012407d8bde01b4005868f10ea0e541cd848880db00141cc800b023201ba012c08700f9002e0538025015601b400540a7860e009405784890a6603cc05580a905a217bc05b80b1014e3f94482801b016502de01280ab015e02dc0548327231902de69f84351a7102ce70484351c0102c69f3858f092102be01280ab0152008c057830b145902be18385ef05a21d04308833b014e0c2c7f2812f015a27541938454815b006c50840a9804a0bdc05580a918a102ae1c982b481530bdc05484350046138a054c2f718b1029e18584c30d221592052c0e7012f00e404384cc804b025c1c980a5004a008c2be40258bde01b402f80e7060e1b3c198852f004a34e40b38e52804b0c1c012830b13a900962f7805f01ce0c1c367852f261a00947098e5b0b360c2c073930d0ee24aa42978391014e164429a89311475029604b8393014a0bdc036c02300d9029601184e303c5025e052830b1466029418385ef00be1b3c29784350152243c04b85850df102a61cc8a2c812f1b3c0b789d3091a15dc04b85d109da4492053c58501860b3c03d40a5801600241cf82f30bde4c8c1c5400f8292003a032c3c100c901661e0805881470f2c0aa409f8792055204cc3cf02a9025e1e88154812b0f140aa409389ee0552047c50d0ad5003e291800e8117149c00740898aa6003a043c52b001d0216256800e81071abc007408189e2152203fc5691f4e159a03cd27709ba473a03bc1c10ba2138203ac39d02a901ce1f7807480cf019c4f8403b80762f4a000c001090501c600087be80df0004386406d80020b7a030c00100c10196000850480b30004285404d80021422024c0011c21011e0008d4a8083000457f403580022d5a019c0011c8900be0008e648057000467140218002318a00ac0011bd5004e0008007024642a2008c0011cbd003600093748013000451c40078002520a002d0a90003001c02080050012145c00380a500020bac040804905fd0026052881b0ee60034000c2eb005600042e681e1001202940f8881a800300440f080050046055403c80210056020c09c81df03ae01b4168853305d6082410d8223044200049258917062606cc2134001800a01e4036801103c2008c0aa80210056020c09c82210446448c83580070116013c0004011802a00140098079006600bc17a8010805f001403c82d1004605543d08381042e08a419582d90805004600285330026004403b802f00f201b40118007005601cc05d85970e5201ba019c013000a01e4036802302aa020c019841f045a45ea019c2eb000a0044299851f002601dc01780790046001c03288eb02b601c2009c011000a00bc03c80a510421d5403682d1004600840aa8249005611ac0098373019e020c09c83e5006645ec8ab8217006a456c0d785c1055d00ce002802302aa01e403680110042004c1b9846b014a20843aa802f0056020c09c83e5083a09242c34015800a01e40118021018d004e002803300f1004600281f900ee00bc03c802300420554299800705d600ac00a8011002601641cd80890a2a04e402384450886134c398831908ba01340278789042e08a439484b5090a06c42c8831511e101de0028079010a080434b884d00fe0e6c1c383af0d761ac4017806d004600840aa82eb0056020c09c8077122e03d49088321010e001c015828b05a6273a043c2012422))) (q (ReplayFast.packedGroup 5 0x22c426984cd07ce021200dc023002e35ec00d404380860022029c45f1fca08fc11c4043802e00fc02c801d0022244400d403f80b200fc013804300a30074012823c800b0f9c175800500b2002c297816f022a039c00e80250452088c05c805d046210dc72e826d12f5010e00b8001116201e201fc059001627e4782866100e200ac010c9d30025002602c800900420056021800100e6005400f40218012016400b8077004200cc00d80290af600ee0a286188043003400b84cb007218ac00d4009808a16240228cc700b212e415e8bf7007600840288053029e05447238545001249d490a927310621dcc0e280bd007e2d0c40f4053a3f247eca5a854509b2136c3c393051899014600b8f2300350086022807b012e05240738020808b002ca4a403b802e18ac29a82bd1c8e1a1c36588310ee6029405e400b80160074206402d80460644294862701510086474803a80171ae4035801d00160114010800b003a085400b802f002201bc03580730c32026c04e857b0c86031400c400b801601ac00e805100de02c4029400b80160074028806f00d601a499c802d016201d2016c06b0d72122445f81f9002e03cc7f2806f0736009c216802d084e001c06b806c8017005c017801d002201bc03580b508d6077407984891fca0234005842d086e001c0368193029202fc0438a1080a3007404c404f8c62007451a4043805608b40144033803a00f400ac015001a1334330802b011500560a0801507d202ec02f803300f605ec0284015803e008c1c181910056404c0a0802300860184047801705d6005431e8141026602ac3dc82050031010e04580c0803f007c1cc813f05d6050405981ad006602d4041800500ad007e00a813f003e02d400282eb00aa0504021808300c5010e00f81410067005c01e8033015d007e051813f098e050400680c3085a009c047805f003e01b43ca806f0086013c23740a385d6131c0a0800d06d101b60ff80a100d9005600a80a2818b016c82740a3803a016c038809980d600f203bc00d002e177a00cc059003100a601480a30132441a00cc01907fa02dc03b905280ff01fc07140c180fe06a205fc07f0f3502de03f83e0816701fc087405f80fe0b3a000c05f000102c603f8d70815f268400040ab80fe11d2054c07f1635029e03f80dc812b01fc46b408f80fe1cca045c875000102264538000810b4db4000407da1d60002038c6ad000101be355800080d71b3c00040698d4e0002030c6930001016e347800080b301fc19a405180fe0682024c07f138d011e03f89ce808301fc4ea403d80fe069201ac1111ebe0162019c07f021e05ec0474031803a) (q (ReplayFast.packedGroup 4 0x14015800a800b00140068001002e02dc29b803900f6001c122801d0096025a002c00900020164002800d0ada005c25c88e924ea0044884800b07ce134c93588b1006e006c01a400b91d200340058071001e198401384ca8023003400583ed07d24fac0384009800215b40058017001a0024038866100b613344588011016a050c10a9491013602742bd864500310046005800900e2016c0068661099600042b68059002e014c013807f001f057493b4009802e00042b6805900120014007862b003a005c00880ac801f0034000856d00b2005c01c8097045a00a4029807b000e08fc0864009801a00042b68059002e132c01c822d0c56004c05b80930a6e448404f928280030004002c01d014d000602c8009001e000401984b90a5e01dc00a80c30b0a001404b84d30fce0834010803f0076007a01fd26d24ea14448fc402182ea4e5200fc04d0faa4ebc05091092162219484d4005803e0082000c00f00b200fc01980010042274c01380052216028493b400180a2000201fc0450067005c0048dfc801f005c0048191004600fc00780450339003e006800b0066132c330800f00e100fe0048059005600340058017097201c433084cd099622c401383e924ee473c88580650faa00d49d794ac801301640058017001200fc021800d0036) (ReplayFast.packedGroup 3 0x2eb00020014017801d006201044d68a2d147602440014005804a00740178001000a02245088a07147601041758999135a02440af40058daa00045138a0714760bac4cc8041047a00bc4d6807d02320784151832706e628cc9d18a35055602042ac828b14223fe40f782c111b61c22001d30d0ee24aa48b68931009e116c0018636800300bc00e8001000a15b401e4005801200b400480230322007400280470c4e0122002c001000a005c2b6862b012e001c00e80e7137e0bac06587710ee64aa43cc821d012a0d12003c009002e008c0c8801d00cd0016004800100b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38112 : (runProg 6 (evenMask 217) (s38112,get4 s38112 0) p38112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h12 h15 h23 h28 h30 h35 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s38112 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z6504,(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R Z4861 u12 12),(R Z7394 u108 108),(R u84 Z952 84)⟩,⟨Z1883,(R Z5429 u93 93),Z1883,Z1883⟩,⟨(R u84 Z2696 84),(R (R Z5804 u56 56) u120 120),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z4110 u56 56) u78 78) u120 120),Z6715,(R (R Z268 u5 5) u8 8)⟩,⟨(R u71 Z1171 71),(R (R Z4968 u78 78) u93 93),Z7810,(R u71 Z1171 71)⟩,⟨Z2067,(R Z5522 u93 93),Z2067,Z2067⟩,⟨(R u57 Z3021 57),Z5980,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z486,Z4546,Z6837,Z486⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2256,Z5603,Z2256,Z2256⟩,⟨Z3372,Z6146,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),(R Z4784 u12 12),Z7041,(R u71 Z746 71)⟩,⟨Z1739,Z5340,Z1739,Z1739⟩,⟨Z2482,(R (R Z5699 u56 56) u120 120),Z2482,Z2482⟩,⟨Z3579,Z6338,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,Z6582,(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4883 u12 12),(R Z7479 u108 108),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1928,(R (R Z5461 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z5825 u56 56) u120 120),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4304 u56 56) u120 120),Z6743,(R u71 Z325 71)⟩,⟨Z1235,(R Z4989 u78 78),Z1235,Z1235⟩,⟨(R u57 Z2097 57),(R Z5542 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6020,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z526,Z4624,(R Z6878 u108 108),Z526⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨Z2342,(R Z5624 u127 127),Z2342,Z2342⟩,⟨Z3425,Z6190,Z3425,Z3425⟩⟩,⟨⟨(R Z805 u78 78),(R Z4800 u12 12),Z7107,(R Z805 u78 78)⟩,⟨Z1759,Z5361,Z1759,Z1759⟩,⟨(R u121 Z2535 121),(R Z5734 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z6378,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3986 u12 12),Z6626,(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R Z4925 u78 78),Z7603,(R Z1072 u117 117)⟩,⟨(R Z1974 u118 118),(R Z5487 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z5848 u117 117),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4372 u93 93),Z6768,(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5011 u78 78) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5564 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z6054,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u92 Z584 92),Z4702,Z6898,(R u92 Z584 92)⟩,⟨Z1614,Z5283,Z1614,Z1614⟩,⟨Z2409,Z5645,Z2409,Z2409⟩,⟨Z3471,Z6242,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4824 u12 12) u93 93),(R Z7198 u108 108),(R u65 Z847 65)⟩,⟨Z1818,Z5388,Z1818,Z1818⟩,⟨Z2602,Z5755,Z2602,Z2602⟩,⟨Z3670,Z6416,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4038 u12 12) u56 56) u120 120),Z6684,Z141⟩,⟨Z1110,(R Z4950 u78 78),(R Z7719 u108 108),Z1110⟩,⟨(R u71 Z2013 71),(R (R Z5505 u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4440,Z6800,(R u65 Z428 65)⟩,⟨(R u92 Z1372 92),(R (R Z5035 u78 78) u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u35 Z2207 35),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3323,Z6100,Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4743 u12 12) u78 78),Z6976,(R (R Z650 u78 78) u93 93)⟩,⟨(R u1 Z1666 1),Z5317,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2448 u127 127),Z5670,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3524,Z6294,Z3524,Z3524⟩⟩,⟨⟨(R u84 Z903 84),(R Z4841 u12 12),Z7298,(R u84 Z903 84)⟩,⟨Z1837,(R (R Z5409 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2657,(R Z5778 u127 127),Z2657,Z2657⟩,⟨Z3739,Z6452,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z6516,(R u1 Z16 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4866 u12 12),Z7418,(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1894 u5 5),Z5433,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u84 Z2707 84),(R (R Z5808 u56 56) u120 120),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z292,Z4194,Z6720,Z292⟩,⟨Z1177,(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R Z7837 u108 108),Z1177⟩,⟨(R Z2077 u120 120),(R (R (R Z5529 u56 56) u93 93) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3031 57),Z5988,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z490,Z4560,Z6853,Z490⟩,⟨(R u92 Z1439 92),(R Z5208 u93 93),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2265 u12 12),(R Z5607 u127 127),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3378,Z6160,Z3378,Z3378⟩⟩,⟨⟨Z754,(R Z4788 u12 12),Z7054,Z754⟩,⟨Z1744,Z5345,Z1744,Z1744⟩,⟨Z2495,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2495,Z2495⟩,⟨Z3595,Z6346,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z6590,(R u65 Z32 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4887 u12 12),Z7503,(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1937,(R Z5469 u117 117),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4320,Z6748,(R u71 Z329 71)⟩,⟨(R u57 Z1245 57),(R Z4994 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),(R Z5549 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u92 Z3106 92),Z6028,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z540,(R Z4646 u127 127),Z6884,Z540⟩,⟨Z1566,Z5256,Z1566,Z1566⟩,⟨(R u126 Z2377 126),(R (R Z5629 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,Z6212,Z3441,Z3441⟩⟩,⟨⟨Z809,(R Z4808 u12 12),(R Z7124 u108 108),Z809⟩,⟨Z1763,(R (R Z5370 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R (R Z5740 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z6386 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3996 u12 12) u93 93),(R Z6658 u108 108),(R u65 Z64 65)⟩,⟨Z1076,(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z7627 u108 108),Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5491 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z5852 u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,(R Z4392 u93 93),(R Z6775 u108 108),Z387⟩,⟨Z1322,(R Z5015 u78 78),Z1322,Z1322⟩,⟨Z2180,(R Z5570 u93 93),Z2180,Z2180⟩,⟨(R (R Z3233 u61 61) u64 64),Z6066,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4720 u117 117) u127 127),Z6920,Z599⟩,⟨(R u92 Z1633 92),(R (R Z5295 u56 56) u120 120),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2418,(R (R Z5649 u117 117) u127 127),Z2418,Z2418⟩,⟨Z3491,Z6258,Z3491,Z3491⟩⟩,⟨⟨Z859,(R Z4828 u12 12),(R Z7244 u108 108),Z859⟩,⟨(R u35 Z1822 35),(R (R Z5394 u56 56) u120 120),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2612 u118 118),Z5761,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3696,Z6428,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z4058 u78 78),(R Z6694 u108 108),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1119,(R Z4954 u78 78),(R Z7772 u108 108),Z1119⟩,⟨(R Z2024 u99 99),(R Z5509 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2960 121),Z5956,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z446,Z4462,Z6807,Z446⟩,⟨Z1393,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z5587,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3327,Z6110,Z3327,Z3327⟩⟩,⟨⟨Z657,(R (R (R Z4747 u12 12) u78 78) u117 117),(R Z6988 u108 108),Z657⟩,⟨(R u65 Z1694 65),(R (R Z5324 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u127 127),(R Z5676 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3547,Z6304,Z3547,Z3547⟩⟩,⟨⟨Z908,(R (R (R Z4846 u12 12) u56 56) u120 120),Z7320,Z908⟩,⟨Z1857,(R Z5417 u127 127),Z1857,Z1857⟩,⟨(R Z2663 u99 99),(R Z5784 u117 117),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3756,Z6474,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,Z6526,(R u65 Z20 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z4873 u12 12) u56 56) u120 120),Z7456,(R u84 Z1002 84)⟩,⟨Z1902,Z5438,Z1902,Z1902⟩,⟨(R u54 Z2720 54),(R (R Z5814 u56 56) u120 120),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4244 u56 56) u120 120),Z6729,(R Z297 u78 78)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u56 56),(R Z4981 u78 78),(R Z7844 u108 108),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨(R Z2081 u120 120),(R Z5534 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3047 121),Z6000,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z509,(R Z4586 u127 127),Z6858,Z509⟩,⟨Z1464,(R Z5222 u93 93),Z1464,Z1464⟩,⟨Z2310,Z5611,Z2310,Z2310⟩,⟨Z3386,Z6168,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z4792 u12 12),(R Z7064 u108 108),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1751,Z5350,Z1751,Z1751⟩,⟨(R Z2503 u108 108),Z5715,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3610,Z6354,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,Z6598,(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4894 u12 12) u117 117),Z7520,Z1023⟩,⟨Z1954,Z5473,Z1954,Z1954⟩,⟨Z2836,(R Z5837 u127 127),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),Z4338,Z6755,(R u71 Z333 71)⟩,⟨(R u121 Z1265 121),(R Z5000 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3195 126),Z6038,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z545,Z4666,Z6888,Z545⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5265 u56 56) u120 120),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u126 Z2388 126),(R Z5634 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,Z6224,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4813 u12 12) u93 93),(R Z7148 u108 108),(R u1 Z817 1)⟩,⟨(R u35 Z1773 35),Z5375,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u54 Z2567 54),(R (R Z5744 u56 56) u120 120),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3649,Z6396,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4010 u12 12),Z6666,(R u65 Z68 65)⟩,⟨Z1082,(R Z4939 u78 78),Z7631,Z1082⟩,⟨(R u35 (R u7 Z1990 7) 35),(R (R Z5496 u56 56) u120 120),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5860 u56 56) u120 120),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4412 u56 56) u93 93) u120 120),Z6787,(R u1 Z398 1)⟩,⟨Z1341,(R Z5021 u78 78),Z1341,Z1341⟩,⟨Z2187,(R Z5575 u93 93),Z2187,Z2187⟩,⟨(R u126 Z3306 126),Z6080,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z618,(R Z4730 u127 127),Z6937,Z618⟩,⟨(R u92 Z1643 92),(R (R Z5304 u56 56) u120 120),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2427 u15 15),Z5654,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3501,Z6270,Z3501,Z3501⟩⟩,⟨⟨Z884,(R Z4833 u12 12),(R Z7268 u108 108),Z884⟩,⟨(R u35 Z1826 35),Z5398,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u35 Z2619 35),Z5768,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3713,(R Z6436 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4074 u78 78),Z6702,(R u84 Z187 84)⟩,⟨(R Z1127 u118 118),(R Z4960 u78 78),(R Z7787 u108 108),(R Z1127 u118 118)⟩,⟨(R Z2052 u8 8),(R Z5513 u93 93),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2964 121),Z5964,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z459,Z4486,Z6817,Z459⟩,⟨(R u92 Z1426 92),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2243,Z5591,Z2243,Z2243⟩,⟨Z3339,Z6118,Z3339,Z3339⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4772 u12 12),Z7007,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1706 u99 99),(R Z5328 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2461,Z5680,Z2461,Z2461⟩,⟨Z3563,Z6316,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z4850 u12 12),(R Z7339 u108 108),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5421 u93 93),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2668,Z5790,Z2668,Z2668⟩,⟨Z3762,Z6484,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,Z6570,(R u65 Z24 65)⟩,⟨(R u84 Z1006 84),(R (R Z4879 u12 12) u117 117),(R Z7464 u108 108),(R u84 Z1006 84)⟩,⟨(R Z1922 u117 117),(R Z5442 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u54 Z2729 54),(R Z5819 u117 117),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z320 71),Z4254,Z6734,(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),(R Z4985 u78 78),Z7852,(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),(R (R Z5538 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z6012,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4602,(R Z6870 u108 108),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5616 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,Z6180,Z3413,Z3413⟩⟩,⟨⟨Z791,(R (R (R Z4796 u12 12) u56 56) u120 120),Z7083,Z791⟩,⟨Z1755,Z5355,Z1755,Z1755⟩,⟨Z2507,Z5723,Z2507,Z2507⟩,⟨Z3615,Z6366,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3974 u12 12) u78 78),(R Z6614 u108 108),(R u1 Z40 1)⟩,⟨(R (R Z1047 u5 5) u23 23),(R (R (R Z4901 u12 12) u56 56) u120 120),(R Z7562 u108 108),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1965,Z5483,Z1965,Z1965⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z5842 u127 127),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4358 u56 56) u120 120),(R Z6760 u108 108),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5006 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R Z5560 u93 93),Z2136,Z2136⟩,⟨(R u126 Z3202 126),Z6046,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z577,Z4686,Z6893,Z577⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5274 u56 56) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2403,(R (R Z5640 u56 56) u120 120),Z2403,Z2403⟩,⟨Z3456,Z6234,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4819 u12 12) u93 93),(R Z7168 u108 108),(R u1 Z827 1)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5380,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u54 Z2579 54),(R (R Z5750 u56 56) u120 120),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3663,Z6404,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z87,(R Z4020 u12 12),(R Z6676 u108 108),Z87⟩,⟨Z1103,(R Z4944 u78 78),(R Z7656 u108 108),Z1103⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R Z5500 u56 56) u120 120),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u121 Z2952 121),(R (R Z5866 u56 56) u120 120),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4426,Z6791,(R u65 Z421 65)⟩,⟨Z1360,(R (R Z5028 u78 78) u127 127),Z1360,Z1360⟩,⟨Z2195,(R Z5579 u93 93),Z2195,Z2195⟩,⟨Z3319,(R Z6088 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z4738 u12 12) u78 78),Z6957,(R (R Z625 u5 5) u15 15)⟩,⟨(R u92 Z1651 92),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2432,Z5663,Z2432,Z2432⟩,⟨Z3517,Z6284,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4837 u12 12) u127 127),(R Z7287 u108 108),(R u84 Z894 84)⟩,⟨Z1832,(R Z5404 u117 117),Z1832,Z1832⟩,⟨Z2635,Z5772,Z2635,Z2635⟩,⟨Z3732,Z6444,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4086 u78 78),Z6710,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4964 u78 78),(R Z7793 u108 108),(R u71 Z1163 71)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5517 u93 93) u117 117),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5972,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z470,(R Z4510 u127 127),Z6831,Z470⟩,⟨(R u92 Z1430 92),(R (R Z5050 u78 78) u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2248,Z5598,Z2248,Z2248⟩,⟨Z3353,Z6128,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),(R Z4778 u12 12),(R Z7031 u108 108),(R u71 Z739 71)⟩,⟨Z1726,(R Z5333 u93 93),Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5692 u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3570,Z6328,Z3570,Z3570⟩⟩,⟨⟨(R u84 Z945 84),(R Z4857 u12 12),(R Z7366 u108 108),(R u84 Z945 84)⟩,⟨(R Z1870 u108 108),(R Z5425 u93 93),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2689 u20 20) u56 56),Z5796,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3789,Z6492,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,Z6510,(R u1 Z6 1)⟩,⟨Z958,(R Z4862 u12 12),Z7397,Z958⟩,⟨Z1885,(R (R Z5430 u93 93) u127 127),Z1885,Z1885⟩,⟨(R u84 Z2701 84),Z5805,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R Z4114 u78 78),Z6716,(R (R Z269 u5 5) u8 8)⟩,⟨(R u71 Z1172 71),(R (R Z4969 u78 78) u93 93),(R Z7812 u108 108),(R u71 Z1172 71)⟩,⟨Z2069,(R Z5523 u93 93),Z2069,Z2069⟩,⟨(R u57 Z3022 57),Z5982,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4548,Z6848,(R Z487 u78 78)⟩,⟨(R u92 Z1436 92),(R (R Z5056 u78 78) u127 127),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2259,(R Z5604 u117 117),Z2259,Z2259⟩,⟨Z3373,Z6148,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4785 u12 12) u93 93),Z7044,(R u71 Z748 71)⟩,⟨Z1740,Z5341,Z1740,Z1740⟩,⟨Z2488,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2488,Z2488⟩,⟨Z3589,Z6340,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,Z6584,(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4884 u12 12),Z7481,(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u54 Z1930 54),(R Z5463 u127 127),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5827 u127 127),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4306,(R Z6744 u108 108),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R (R Z4990 u78 78) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),(R Z5543 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6022,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4640 u56 56) u120 120),(R Z6879 u108 108),Z529⟩,⟨Z1554,Z5253,Z1554,Z1554⟩,⟨Z2344,Z5625,Z2344,Z2344⟩,⟨Z3427,Z6192,Z3427,Z3427⟩⟩,⟨⟨(R Z806 u78 78),(R Z4801 u12 12),Z7109,(R Z806 u78 78)⟩,⟨Z1760,Z5364,Z1760,Z1760⟩,⟨(R u121 Z2541 121),(R (R Z5735 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z6380,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3988 u12 12),Z6628,(R u1 Z45 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4928 u78 78),Z7604,(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1975 u118 118),Z5488,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5849 u117 117) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4376 u93 93),Z6770,(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5012 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5565 u93 93) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6056,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u92 Z586 92),(R (R (R Z4712 u56 56) u117 117) u120 120),Z6899,(R u92 Z586 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5284 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2412,(R Z5646 u127 127),Z2412,Z2412⟩,⟨Z3472,Z6244,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4825 u12 12) u93 93) u127 127),Z7199,(R u65 Z849 65)⟩,⟨(R u35 Z1819 35),Z5390,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R Z2607 u118 118),(R (R Z5758 u56 56) u120 120),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3689,Z6418,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z4042 u12 12),Z6686,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1113,(R (R Z4951 u78 78) u127 127),(R Z7723 u108 108),Z1113⟩,⟨(R u71 Z2018 71),(R (R Z5506 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4446,Z6801,(R u65 Z431 65)⟩,⟨(R u92 Z1373 92),(R Z5036 u78 78),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u35 Z2209 35),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3324,Z6102,Z3324,Z3324⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4744 u12 12) u78 78),(R Z6978 u108 108),(R Z651 u93 93)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5319,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2449,(R Z5671 u127 127),Z2449,Z2449⟩,⟨Z3525,Z6296,Z3525,Z3525⟩⟩,⟨⟨(R u84 Z905 84),(R Z4842 u12 12),(R Z7303 u108 108),(R u84 Z905 84)⟩,⟨Z1838,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1838,Z1838⟩,⟨(R Z2660 u99 99),(R (R Z5780 u56 56) u120 120),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3741,Z6460,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R Z6518 u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),(R (R Z4867 u12 12) u127 127),(R Z7419 u108 108),(R u84 Z999 84)⟩,⟨(R Z1895 u5 5),Z5434,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u84 Z2708 84),(R Z5810 u127 127),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R Z294 u78 78),Z4202,Z6723,(R Z294 u78 78)⟩,⟨Z1182,(R (R (R Z4978 u78 78) u93 93) u127 127),(R Z7838 u108 108),Z1182⟩,⟨Z2078,(R (R Z5531 u93 93) u127 127),Z2078,Z2078⟩,⟨(R u57 Z3032 57),Z5994,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4562,Z6854,(R Z491 u78 78)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5218 u117 117),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2266 u12 12),Z5608,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3382,Z6162,Z3382,Z3382⟩⟩,⟨⟨Z758,(R Z4789 u12 12),Z7056,Z758⟩,⟨Z1746,Z5346,Z1746,Z1746⟩,⟨Z2500,Z5708,Z2500,Z2500⟩,⟨Z3596,Z6348,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z6592,(R u65 Z33 65)⟩,⟨(R u84 Z1015 84),(R (R Z4888 u12 12) u127 127),Z7510,(R u84 Z1015 84)⟩,⟨(R u54 Z1940 54),(R (R Z5470 u56 56) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z5834 u117 117) u127 127),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4322,Z6749,(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z4995 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R (R Z5550 u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u92 Z3115 92),Z6030,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z541,(R Z4648 u127 127),Z6885,Z541⟩,⟨(R (R Z1574 u15 15) u23 23),Z5260,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u126 Z2380 126),Z5630,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z6214,Z3443,Z3443⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4809 u12 12) u117 117),Z7139,(R Z810 u78 78)⟩,⟨Z1764,Z5371,Z1764,Z1764⟩,⟨(R Z2556 u117 117),Z5741,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,Z6390,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u12 12),(R Z6660 u108 108),(R u65 Z65 65)⟩,⟨Z1077,(R Z4935 u78 78),(R Z7628 u108 108),Z1077⟩,⟨(R u35 (R u7 Z1984 7) 35),Z5492,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u57 Z2941 57),(R (R Z5854 u56 56) u120 120),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4400 u93 93),Z6777,(R u1 Z389 1)⟩,⟨(R u92 Z1326 92),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2183 u108 108),(R (R Z5571 u93 93) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6068,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4722 u56 56) u120 120),Z6923,Z605⟩,⟨(R u92 Z1637 92),Z5296,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2423 u15 15),(R (R Z5650 u56 56) u120 120),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3495,Z6260,Z3495,Z3495⟩⟩,⟨⟨Z864,(R Z4830 u12 12),(R Z7261 u108 108),Z864⟩,⟨(R u35 Z1823 35),Z5395,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2613,(R (R Z5765 u56 56) u120 120),Z2613,Z2613⟩,⟨Z3707,Z6430,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4062 u78 78),(R Z6696 u108 108),(R u84 Z181 84)⟩,⟨(R Z1124 u118 118),(R Z4956 u78 78),Z7773,(R Z1124 u118 118)⟩,⟨Z2030,(R Z5510 u93 93),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z5958,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z447,(R Z4466 u127 127),Z6810,Z447⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5041 u78 78) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5588,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3328,Z6112,Z3328,Z3328⟩⟩,⟨⟨Z663,(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120),Z6990,Z663⟩,⟨(R u65 Z1695 65),Z5325,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2453 u127 127),(R (R Z5677 u56 56) u120 120),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3548,Z6306,Z3548,Z3548⟩⟩,⟨⟨Z909,(R Z4847 u12 12),(R Z7328 u108 108),Z909⟩,⟨Z1860,(R Z5418 u93 93),Z1860,Z1860⟩,⟨(R Z2664 u99 99),(R (R Z5786 u56 56) u120 120),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3757,Z6476,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,Z6528,(R u65 Z21 65)⟩,⟨(R u84 Z1003 84),(R Z4874 u12 12),(R Z7457 u108 108),(R u84 Z1003 84)⟩,⟨Z1919,(R Z5439 u117 117),Z1919,Z1919⟩,⟨(R u54 Z2722 54),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z4248,Z6731,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R Z4982 u78 78),(R Z7845 u108 108),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R Z2082 u120 120),(R Z5535 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3048 121),Z6006,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4590,(R Z6859 u108 108),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5224 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5613 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,Z6172,Z3388,Z3388⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z4793 u12 12),Z7070,(R (R Z782 u8 8) u15 15)⟩,⟨Z1752,(R Z5351 u127 127),Z1752,Z1752⟩,⟨Z2504,(R Z5716 u127 127),Z2504,Z2504⟩,⟨Z3611,Z6356,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,Z6600,(R u1 Z37 1)⟩,⟨Z1032,(R (R (R Z4895 u12 12) u56 56) u120 120),(R Z7535 u108 108),Z1032⟩,⟨Z1957,Z5475,Z1957,Z1957⟩,⟨Z2839,(R Z5839 u117 117),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),Z4340,Z6756,(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R Z5002 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z5557 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),Z6040,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z573,(R Z4670 u127 127),Z6889,Z573⟩,⟨(R Z1600 u93 93),Z5266,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2391 126),(R (R Z5635 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,Z6226,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4814 u12 12) u93 93),(R Z7159 u108 108),(R u1 Z821 1)⟩,⟨(R u35 Z1779 35),Z5376,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u54 Z2572 54),(R Z5746 u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3651,Z6398,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4012 u12 12),Z6668,(R u65 Z69 65)⟩,⟨(R u54 Z1083 54),(R Z4940 u78 78),Z7634,(R u54 Z1083 54)⟩,⟨(R u7 Z1992 7),Z5497,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4414 u93 93),Z6788,(R u1 Z401 1)⟩,⟨Z1353,(R Z5022 u78 78),Z1353,Z1353⟩,⟨(R Z2188 u108 108),(R (R Z5576 u93 93) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6082,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z4735 u12 12) u78 78),(R Z6942 u108 108),(R (R Z620 u5 5) u15 15)⟩,⟨(R u92 Z1644 92),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2428,Z5656,Z2428,Z2428⟩,⟨Z3503,Z6272,Z3503,Z3503⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4834 u12 12) u117 117),(R Z7279 u108 108),(R Z885 u20 20)⟩,⟨(R u35 Z1827 35),(R (R Z5400 u56 56) u120 120),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2620,Z5769,Z2620,Z2620⟩,⟨Z3715,Z6438,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z189,(R Z4078 u78 78),Z6704,Z189⟩,⟨(R Z1128 u118 118),(R Z4961 u78 78),Z7788,(R Z1128 u118 118)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5514 u93 93),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5966,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z460,(R (R Z4502 u56 56) u120 120),Z6818,Z460⟩,⟨(R u92 Z1427 92),(R Z5045 u78 78),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2244,(R (R Z5595 u56 56) u120 120),Z2244,Z2244⟩,⟨Z3341,Z6120,Z3341,Z3341⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4774 u12 12),Z7008,(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,(R Z5329 u93 93),Z1712,Z1712⟩,⟨Z2463,(R Z5686 u127 127),Z2463,Z2463⟩,⟨Z3564,Z6318,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z4852 u12 12),(R Z7349 u108 108),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1867 u99 99),(R Z5422 u93 93),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2669,(R (R Z5793 u56 56) u120 120),Z2669,Z2669⟩,⟨Z3763,Z6486,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,Z6572,(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R (R Z4880 u12 12) u56 56) u120 120),Z7466,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1923 u117 117),(R (R Z5451 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2732,(R (R Z5820 u56 56) u120 120),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z321 71),Z4262,Z6739,(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),(R Z4986 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2091 57),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3069 u127 127),(R Z6014 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z522,(R (R Z4610 u56 56) u120 120),Z6872,Z522⟩,⟨(R u126 Z1541 126),(R (R Z5234 u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z5618,Z2332,Z2332⟩,⟨Z3415,Z6182,Z3415,Z3415⟩⟩,⟨⟨Z794,(R Z4797 u12 12),(R Z7091 u108 108),Z794⟩,⟨Z1756,Z5356,Z1756,Z1756⟩,⟨(R u57 Z2509 57),(R (R Z5729 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z6368,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3976 u12 12) u78 78),(R Z6616 u108 108),(R u1 Z41 1)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),(R Z7563 u108 108),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1968,(R Z5484 u117 117),Z1968,Z1968⟩,⟨(R (R Z2850 u23 23) u56 56),(R (R Z5844 u56 56) u120 120),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4362,Z6761,(R u71 Z365 71)⟩,⟨(R Z1282 u93 93),(R (R Z5008 u78 78) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2140,(R Z5561 u93 93),Z2140,Z2140⟩,⟨(R u126 Z3203 126),Z6048,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4690 u127 127),Z6895,(R u92 Z578 92)⟩,⟨(R Z1604 u127 127),Z5275,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2404,Z5641,Z2404,Z2404⟩,⟨Z3458,Z6236,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4820 u12 12) u93 93),(R Z7169 u108 108),(R u65 Z840 65)⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5381 u127 127),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R Z2584 u58 58),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3665,Z6406,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4022 u12 12),Z6678,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z4945 u78 78),(R Z7663 u108 108),Z1105⟩,⟨(R u7 Z1997 7),(R Z5502 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4430,Z6794,(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5029 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,(R (R Z5580 u93 93) u127 127),Z2196,Z2196⟩,⟨Z3320,Z6092,Z3320,Z3320⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4739 u12 12) u78 78),(R Z6967 u108 108),(R (R Z646 u78 78) u93 93)⟩,⟨Z1656,(R Z5313 u93 93),Z1656,Z1656⟩,⟨Z2434,Z5665,Z2434,Z2434⟩,⟨Z3519,Z6288,Z3519,Z3519⟩⟩,⟨⟨Z897,(R Z4838 u12 12),(R Z7288 u108 108),Z897⟩,⟨Z1833,(R (R Z5405 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2643,(R Z5775 u117 117),Z2643,Z2643⟩,⟨Z3733,Z6446,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4092 u78 78),Z6712,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z4965 u78 78) u127 127),Z7794,(R u71 Z1165 71)⟩,⟨Z2057,(R (R (R Z5518 u56 56) u93 93) u120 120),Z2057,Z2057⟩,⟨Z3018,Z5974,Z3018,Z3018⟩⟩,⟨⟨Z476,Z4518,Z6833,Z476⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2250,Z5599,Z2250,Z2250⟩,⟨Z3355,Z6134,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4781 u12 12) u56 56) u120 120),(R Z7032 u108 108),(R u71 Z740 71)⟩,⟨Z1729,(R Z5334 u93 93),Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),Z5693,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3572,Z6330,Z3572,Z3572⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z4858 u12 12) u127 127),Z7367,(R u84 Z947 84)⟩,⟨Z1871,(R Z5426 u93 93),Z1871,Z1871⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z5798 u117 117),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3793,Z6498,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,Z6512,(R u1 Z7 1)⟩,⟨Z969,(R Z4863 u12 12),Z7406,Z969⟩,⟨Z1888,Z5431,Z1888,Z1888⟩,⟨(R u84 Z2702 84),(R Z5806 u127 127),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4116 u78 78),Z6717,(R (R Z270 u5 5) u8 8)⟩,⟨(R u71 Z1174 71),(R (R Z4971 u78 78) u93 93),(R Z7813 u108 108),(R u71 Z1174 71)⟩,⟨Z2071,(R Z5524 u93 93),Z2071,Z2071⟩,⟨(R u57 Z3029 57),Z5984,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4550 u127 127),Z6851,(R Z488 u78 78)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5205 u56 56) u120 120),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2263,(R (R Z5605 u56 56) u120 120),Z2263,Z2263⟩,⟨Z3375,Z6152,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),(R Z4786 u12 12),(R Z7049 u108 108),(R u71 Z749 71)⟩,⟨Z1741,Z5342,Z1741,Z1741⟩,⟨Z2489,(R (R Z5704 u117 117) u127 127),Z2489,Z2489⟩,⟨Z3591,Z6342,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R Z6586 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z1012 84),(R (R Z4885 u12 12) u117 117),(R Z7484 u108 108),(R u84 Z1012 84)⟩,⟨Z1931,Z5465,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z5829 u56 56) u120 120),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4310 u127 127),Z6745,(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R Z4992 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),(R Z5545 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6024,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z535,Z4642,(R Z6880 u108 108),Z535⟩,⟨Z1557,(R Z5254 u117 117),Z1557,Z1557⟩,⟨Z2345,Z5626,Z2345,Z2345⟩,⟨Z3428,Z6198,Z3428,Z3428⟩⟩,⟨⟨(R Z807 u78 78),(R Z4805 u12 12),(R Z7114 u108 108),(R Z807 u78 78)⟩,⟨Z1761,Z5366,Z1761,Z1761⟩,⟨(R u121 Z2542 121),Z5736,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z6382,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u12 12),Z6654,(R u65 Z62 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4929 u78 78),(R Z7608 u108 108),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1976 u118 118),Z5489,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z5850 u56 56) u120 120),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4380 u93 93),Z6771,(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5013 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5568 u93 93) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3231,Z6058,Z3231,Z3231⟩⟩,⟨⟨(R u92 Z589 92),(R Z4716 u117 117),Z6900,(R u92 Z589 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5289 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2413,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2413,Z2413⟩,⟨Z3475,Z6248,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z854 65),(R Z4826 u12 12),(R Z7211 u108 108),(R u65 Z854 65)⟩,⟨(R u35 Z1820 35),Z5391,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R Z2608 u118 118),Z5759,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3690,Z6420,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z4046 u12 12) u127 127),Z6688,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1114,(R (R Z4952 u78 78) u93 93),(R Z7727 u108 108),Z1114⟩,⟨(R u71 Z2019 71),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,Z4452,(R Z6802 u108 108),Z436⟩,⟨(R u92 Z1375 92),(R Z5037 u78 78),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3325,Z6104,Z3325,Z3325⟩⟩,⟨⟨Z653,(R (R Z4745 u12 12) u78 78),Z6980,Z653⟩,⟨(R u1 Z1678 1),Z5320,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2450 u127 127),Z5672,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3545,Z6298,Z3545,Z3545⟩⟩,⟨⟨(R u84 Z906 84),(R Z4843 u12 12),Z7308,(R u84 Z906 84)⟩,⟨Z1844,(R (R Z5415 u56 56) u120 120),Z1844,Z1844⟩,⟨Z2661,Z5781,Z2661,Z2661⟩,⟨Z3750,Z6464,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3825,(R Z6520 u108 108),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1000 84),(R Z4869 u12 12),(R Z7430 u108 108),(R u84 Z1000 84)⟩,⟨(R Z1897 u5 5),Z5435,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u84 Z2712 84),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R Z295 u78 78),Z4232,Z6725,(R Z295 u78 78)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z4979 u78 78),(R Z7839 u108 108),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2079 u120 120),(R Z5532 u93 93),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3033 57),Z5996,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4578 u56 56) u120 120),Z6855,(R Z492 u78 78)⟩,⟨(R u92 Z1443 92),(R (R Z5219 u56 56) u120 120),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2295,Z5609,Z2295,Z2295⟩,⟨Z3384,Z6164,Z3384,Z3384⟩⟩,⟨⟨Z774,(R Z4790 u12 12),Z7057,Z774⟩,⟨Z1749,(R Z5348 u117 117),Z1749,Z1749⟩,⟨(R Z2501 u108 108),Z5710,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3608,Z6350,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z6594,(R u65 Z34 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R (R Z4891 u12 12) u56 56) u120 120),Z7513,(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1951,Z5471,Z1951,Z1951⟩,⟨(R (R u54 Z2795 54) u56 56),(R (R Z5835 u56 56) u120 120),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4326,Z6751,(R u71 Z331 71)⟩,⟨(R u57 Z1253 57),(R Z4996 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2121 121),(R Z5551 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3118 u108 108),Z6032,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z543,Z4654,Z6886,Z543⟩,⟨(R (R Z1577 u15 15) u23 23),Z5261,(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R u126 Z2382 126),(R Z5631 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,Z6216,Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R (R Z4810 u12 12) u56 56) u120 120),(R Z7141 u108 108),Z811⟩,⟨(R u35 Z1770 35),(R Z5372 u127 127),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2560,(R Z5742 u127 127),Z2560,Z2560⟩,⟨Z3645,Z6392,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4000 u12 12),Z6662,(R u65 Z66 65)⟩,⟨Z1079,(R Z4937 u78 78),(R Z7629 u108 108),Z1079⟩,⟨(R u7 Z1986 7),(R Z5493 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4406 u93 93) u117 117),Z6779,(R u1 Z392 1)⟩,⟨(R u92 Z1328 92),(R Z5019 u78 78),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2185 u108 108),(R (R Z5573 u93 93) u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6070,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4724 u56 56) u120 120),(R Z6928 u108 108),Z606⟩,⟨(R u92 Z1638 92),(R (R Z5300 u56 56) u120 120),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2425 u15 15),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3498,Z6262,Z3498,Z3498⟩⟩,⟨⟨Z873,(R Z4831 u12 12),Z7262,Z873⟩,⟨(R u35 Z1824 35),(R Z5396 u127 127),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2614,Z5766,Z2614,Z2614⟩,⟨Z3708,Z6432,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4064 u78 78),(R Z6698 u108 108),(R u84 Z183 84)⟩,⟨(R Z1125 u118 118),(R Z4958 u78 78),(R Z7783 u108 108),(R Z1125 u118 118)⟩,⟨Z2035,(R Z5511 u93 93),Z2035,Z2035⟩,⟨(R u121 Z2962 121),Z5960,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z450,(R Z4468 u127 127),Z6813,Z450⟩,⟨(R u92 Z1423 92),(R Z5042 u78 78),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5589,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3333,Z6114,Z3333,Z3333⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4749 u12 12) u78 78),Z7003,(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5326 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z5678,Z2454,Z2454⟩,⟨Z3550,Z6308,Z3550,Z3550⟩⟩,⟨⟨Z915,(R (R Z4848 u12 12) u127 127),Z7332,Z915⟩,⟨Z1863,(R Z5419 u93 93),Z1863,Z1863⟩,⟨(R Z2665 u99 99),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3759,(R Z6478 u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,Z6530,(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4875 u12 12) u127 127),Z7458,(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1920 u117 117),(R (R Z5440 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u54 Z2723 54),(R Z5816 u127 127),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4250 u127 127),Z6732,(R u71 Z318 71)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),(R Z4983 u78 78),(R Z7849 u108 108),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨Z2083,(R Z5536 u93 93),Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z6008,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4594,Z6861,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5227 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5614 u56 56) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,Z6174,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z4794 u12 12),Z7073,(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1753,Z5353,Z1753,Z1753⟩,⟨(R Z2505 u108 108),Z5718,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3613,Z6358,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,Z6606,(R u1 Z38 1)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R (R (R Z4898 u12 12) u56 56) u117 117) u120 120),(R Z7557 u108 108),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1961,(R (R Z5478 u56 56) u120 120),Z1961,Z1961⟩,⟨Z2842,(R (R Z5840 u56 56) u120 120),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),Z4342,Z6758,(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z5003 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),(R (R Z5558 u93 93) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3199 126),Z6042,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z574,(R (R Z4682 u56 56) u120 120),Z6890,Z574⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5267 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2401,Z5636,Z2401,Z2401⟩,⟨Z3452,Z6228,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4815 u12 12) u93 93),(R Z7163 u108 108),(R u1 Z823 1)⟩,⟨(R u35 Z1782 35),Z5377,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u54 Z2573 54),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3656,Z6400,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4014 u12 12),Z6672,(R u65 Z70 65)⟩,⟨Z1088,(R Z4941 u78 78),(R Z7639 u108 108),Z1088⟩,⟨(R u7 Z1993 7),(R Z5498 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),(R Z5862 u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4416 u93 93),(R Z6789 u108 108),(R u65 Z415 65)⟩,⟨Z1358,(R Z5023 u78 78),Z1358,Z1358⟩,⟨Z2189,(R (R Z5577 u93 93) u117 117),Z2189,Z2189⟩,⟨Z3317,Z6084,Z3317,Z3317⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z4736 u12 12) u78 78),Z6950,(R (R Z621 u5 5) u15 15)⟩,⟨(R u92 Z1649 92),(R (R Z5309 u117 117) u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2429,(R Z5659 u117 117),Z2429,Z2429⟩,⟨Z3505,Z6276,Z3505,Z3505⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4835 u12 12) u56 56) u120 120),(R Z7283 u108 108),(R Z887 u20 20)⟩,⟨(R u35 Z1828 35),Z5401,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u35 Z2623 35),(R Z5770 u117 117),(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3725,Z6440,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4082 u78 78),Z6706,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z4962 u78 78) u117 117),(R Z7791 u108 108),(R u71 Z1158 71)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5515 u93 93),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5968,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4504 u56 56) u120 120),(R Z6825 u108 108),(R Z462 u12 12)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5046 u78 78) u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2245,Z5596,Z2245,Z2245⟩,⟨Z3351,Z6124,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),(R Z4775 u12 12),(R Z7023 u108 108),(R u71 Z733 71)⟩,⟨Z1714,(R Z5330 u93 93),Z1714,Z1714⟩,⟨Z2472,(R Z5689 u117 117),Z2472,Z2472⟩,⟨Z3566,Z6320,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z4853 u12 12),Z7362,(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5423 u93 93),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2674,Z5794,Z2674,Z2674⟩,⟨Z3764,Z6488,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,Z6578,(R u65 Z26 65)⟩,⟨(R u84 Z1008 84),(R Z4881 u12 12),(R Z7475 u108 108),(R u84 Z1008 84)⟩,⟨Z1924,(R Z5453 u127 127),Z1924,Z1924⟩,⟨Z2735,Z5821,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),Z4278,Z6740,(R u71 Z322 71)⟩,⟨Z1222,(R (R Z4987 u78 78) u117 117),Z1222,Z1222⟩,⟨(R u57 Z2093 57),(R Z5540 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,(R Z6016 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z523,Z4614,(R Z6874 u108 108),Z523⟩,⟨(R u126 Z1544 126),(R Z5243 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,(R Z5621 u117 117),Z2334,Z2334⟩,⟨Z3422,Z6184,Z3422,Z3422⟩⟩,⟨⟨Z802,(R (R Z4798 u12 12) u127 127),Z7095,Z802⟩,⟨Z1757,Z5357,Z1757,Z1757⟩,⟨(R u57 Z2518 57),(R Z5731 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z6370,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3982 u12 12),Z6620,(R u1 Z42 1)⟩,⟨Z1050,(R (R Z4923 u78 78) u93 93),(R Z7574 u108 108),Z1050⟩,⟨(R Z1971 u118 118),(R (R Z5485 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z5845,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4366 u127 127),Z6762,(R u71 Z366 71)⟩,⟨Z1288,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1288,Z1288⟩,⟨Z2151,(R (R Z5562 u93 93) u117 117),Z2151,Z2151⟩,⟨(R u126 Z3205 126),Z6050,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4692 u127 127),Z6896,(R u92 Z580 92)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5281 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2406,(R Z5642 u127 127),Z2406,Z2406⟩,⟨Z3469,Z6238,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4822 u12 12) u93 93) u117 117),Z7176,(R u65 Z843 65)⟩,⟨(R u35 (R Z1790 u3 3) 35),Z5384,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2589,(R Z5752 u127 127),Z2589,Z2589⟩,⟨Z3666,Z6408,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u12 12),Z6680,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R Z4946 u78 78),(R Z7683 u108 108),Z1107⟩,⟨(R u71 Z2007 71),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2954 121),(R Z5868 u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4432,Z6795,(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u35 Z2198 35),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3321,Z6094,Z3321,Z3321⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4741 u12 12) u78 78),Z6971,(R Z647 u78 78)⟩,⟨Z1659,Z5314,Z1659,Z1659⟩,⟨Z2438,Z5666,Z2438,Z2438⟩,⟨Z3521,Z6290,Z3521,Z3521⟩⟩,⟨⟨(R u84 Z901 84),(R Z4839 u12 12),(R Z7289 u108 108),(R u84 Z901 84)⟩,⟨Z1834,Z5406,Z1834,Z1834⟩,⟨Z2646,(R (R Z5776 u56 56) u120 120),Z2646,Z2646⟩,⟨Z3735,Z6448,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z247,(R Z4098 u78 78),Z6713,Z247⟩,⟨(R u71 Z1167 71),(R (R Z4966 u78 78) u93 93),Z7796,(R u71 Z1167 71)⟩,⟨Z2058,(R Z5519 u93 93),Z2058,Z2058⟩,⟨(R u57 Z3019 57),Z5976,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z481,(R (R Z4542 u56 56) u120 120),Z6834,Z481⟩,⟨(R u92 Z1432 92),(R (R Z5052 u78 78) u117 117),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2253,Z5601,Z2253,Z2253⟩,⟨Z3357,Z6136,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),(R Z4782 u12 12),Z7037,(R u71 Z742 71)⟩,⟨Z1734,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1734,Z1734⟩,⟨(R Z2479 u64 64),(R (R Z5695 u56 56) u120 120),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3574,Z6332,Z3574,Z3574⟩⟩,⟨⟨(R u84 Z948 84),(R Z4859 u12 12),(R Z7384 u108 108),(R u84 Z948 84)⟩,⟨Z1876,(R (R Z5427 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2694,(R (R Z5799 u56 56) u120 120),Z2694,Z2694⟩,⟨Z3795,Z6500,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3821,Z6514,(R u1 Z15 1)⟩,⟨(R u84 Z997 84),(R (R (R Z4865 u12 12) u56 56) u120 120),(R Z7407 u108 108),(R u84 Z997 84)⟩,⟨(R Z1893 u5 5),Z5432,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2706,(R Z5807 u117 117),Z2706,Z2706⟩⟩,⟨⟨Z289,(R (R Z4118 u78 78) u127 127),Z6719,Z289⟩,⟨(R u71 Z1175 71),(R (R Z4973 u78 78) u93 93),(R Z7814 u108 108),(R u71 Z1175 71)⟩,⟨Z2074,(R Z5526 u93 93),Z2074,Z2074⟩,⟨(R u57 Z3030 57),Z5986,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z489 u78 78),Z4554,(R Z6852 u108 108),(R Z489 u78 78)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5206,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2264 u12 12),Z5606,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3376,(R Z6154 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),(R Z4787 u12 12),Z7053,(R u71 Z751 71)⟩,⟨Z1743,Z5344,Z1743,Z1743⟩,⟨Z2490,(R (R Z5705 u56 56) u120 120),Z2490,Z2490⟩,⟨Z3593,Z6344,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z6588 u108 108),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R (R Z4886 u12 12) u56 56) u120 120),(R Z7485 u108 108),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u54 Z1934 54),Z5467,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5831 u127 127),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4318,Z6746,(R u71 Z328 71)⟩,⟨(R u57 Z1244 57),(R Z4993 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u92 Z3104 92),Z6026,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z538,Z4644,Z6881,Z538⟩,⟨Z1560,(R (R Z5255 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2346,(R Z5628 u117 117),Z2346,Z2346⟩,⟨Z3430,Z6200,Z3430,Z3430⟩⟩,⟨⟨(R Z808 u78 78),(R Z4806 u12 12),Z7119,(R Z808 u78 78)⟩,⟨Z1762,Z5367,Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R Z5737 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,Z6384,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3992 u12 12),Z6656,(R u65 Z63 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4933 u78 78) u117 117),(R Z7623 u108 108),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1977,(R Z5490 u117 117),Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z386,(R Z4386 u93 93),Z6774,Z386⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5014 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2171,(R (R (R Z5569 u56 56) u93 93) u120 120),Z2171,Z2171⟩,⟨(R (R Z3232 u61 61) u64 64),Z6060,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4718 u117 117) u127 127),(R Z6913 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5294 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2415,(R Z5648 u117 117),Z2415,Z2415⟩,⟨Z3489,Z6252,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z856 65),(R Z4827 u12 12),(R Z7223 u108 108),(R u65 Z856 65)⟩,⟨(R u35 Z1821 35),Z5392,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2611 u118 118),(R Z5760 u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3691,Z6426,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z4048 u12 12) u127 127),(R Z6690 u108 108),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1116,(R Z4953 u78 78),(R Z7728 u108 108),Z1116⟩,⟨(R u71 Z2023 71),(R Z5508 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),Z5954,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,(R Z4456 u117 117),Z6804,Z440⟩,⟨Z1384,(R (R Z5038 u78 78) u117 117),Z1384,Z1384⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5586 u93 93) u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3326,Z6108,Z3326,Z3326⟩⟩,⟨⟨Z654,(R (R Z4746 u12 12) u78 78),Z6983,Z654⟩,⟨(R u65 Z1692 65),(R Z5323 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u127 127),Z5673,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3546,Z6300,Z3546,Z3546⟩⟩,⟨⟨Z907,(R (R Z4845 u12 12) u117 117),(R Z7316 u108 108),Z907⟩,⟨Z1856,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1856,Z1856⟩,⟨(R Z2662 u99 99),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3754,Z6472,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z6524,(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4870 u12 12),(R Z7440 u108 108),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1899,Z5437,Z1899,Z1899⟩,⟨(R Z2713 u120 120),(R Z5812 u117 117),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z296,(R Z4240 u117 117),(R Z6727 u108 108),Z296⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R Z4980 u78 78),(R Z7843 u108 108),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R Z2080 u120 120),(R Z5533 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3046 121),Z5998,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4582,Z6857,Z493⟩,⟨Z1461,(R Z5221 u127 127),Z1461,Z1461⟩,⟨Z2308,Z5610,Z2308,Z2308⟩,⟨Z3385,Z6166,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z4791 u12 12),Z7059,(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1750,(R (R Z5349 u56 56) u120 120),Z1750,Z1750⟩,⟨(R Z2502 u108 108),(R (R Z5714 u56 56) u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3609,Z6352,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z6596,Z35⟩,⟨(R u84 Z1019 84),(R (R Z4893 u12 12) u127 127),(R Z7518 u108 108),(R u84 Z1019 84)⟩,⟨Z1952,(R Z5472 u127 127),Z1952,Z1952⟩,⟨Z2825,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4334,Z6753,(R u71 Z332 71)⟩,⟨(R u57 Z1254 57),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),(R (R Z5555 u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6036,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z544,(R (R Z4662 u56 56) u120 120),Z6887,Z544⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z5264 u117 117),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u126 Z2386 126),Z5632,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R Z6218 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4812 u12 12) u127 127),Z7142,(R u1 Z814 1)⟩,⟨(R u35 Z1771 35),Z5374,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2564,(R Z5743 u117 117),Z2564,Z2564⟩,⟨Z3647,Z6394,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u12 12),Z6664,(R u65 Z67 65)⟩,⟨(R u54 Z1080 54),(R (R Z4938 u78 78) u93 93),Z7630,(R u54 Z1080 54)⟩,⟨(R u7 Z1987 7),(R Z5495 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4408 u93 93) u117 117),Z6785,(R u1 Z396 1)⟩,⟨Z1339,(R (R Z5020 u78 78) u127 127),Z1339,Z1339⟩,⟨(R Z2186 u108 108),(R (R (R Z5574 u56 56) u93 93) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3302 126),Z6078,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z609,(R (R (R Z4726 u56 56) u120 120) u127 127),Z6934,Z609⟩,⟨Z1640,Z5301,Z1640,Z1640⟩,⟨(R Z2426 u15 15),(R Z5652 u127 127),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3500,Z6264,Z3500,Z3500⟩⟩,⟨⟨Z882,(R Z4832 u12 12),Z7263,Z882⟩,⟨(R u35 Z1825 35),Z5397,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2617,(R Z5767 u127 127),Z2617,Z2617⟩,⟨Z3710,(R Z6434 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4072 u78 78),(R Z6700 u108 108),(R u84 Z186 84)⟩,⟨(R Z1126 u118 118),(R Z4959 u78 78),Z7785,(R Z1126 u118 118)⟩,⟨Z2041,(R Z5512 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z5962,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z458,Z4478,(R Z6814 u108 108),Z458⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5043 u78 78) u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2241 u99 99),Z5590,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3337,Z6116,Z3337,Z3337⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4750 u12 12) u78 78) u127 127),(R Z7005 u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5327 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,(R Z5679 u127 127),Z2459,Z2459⟩,⟨Z3551,Z6314,Z3551,Z3551⟩⟩,⟨⟨Z917,(R Z4849 u12 12),Z7334,Z917⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5420 u93 93),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2666,(R Z5788 u127 127),Z2666,Z2666⟩,⟨Z3760,(R Z6480 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z6532,(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4876 u12 12),Z7459,(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z1921 u117 117),Z5441,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u54 Z2726 54),Z5817,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4252 u127 127),Z6733,(R u71 Z319 71)⟩,⟨(R u84 Z1209 84),(R Z4984 u78 78),(R Z7850 u108 108),(R u84 Z1209 84)⟩,⟨(R u57 Z2086 57),(R Z5537 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z6010,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4598,Z6862,(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5231 u93 93) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5615,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3412,Z6176,Z3412,Z3412⟩⟩,⟨⟨Z790,(R (R Z4795 u12 12) u117 117),(R Z7078 u108 108),Z790⟩,⟨Z1754,Z5354,Z1754,Z1754⟩,⟨(R Z2506 u108 108),(R (R Z5722 u56 56) u120 120),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3614,Z6360,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,Z6612,(R u1 Z39 1)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R (R Z4900 u12 12) u117 117) u127 127),(R Z7561 u108 108),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1963,(R Z5480 u127 127),Z1963,Z1963⟩,⟨(R (R Z2848 u23 23) u56 56),Z5841,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4346,Z6759,(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5005 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,(R Z5559 u93 93),Z2131,Z2131⟩,⟨(R u126 Z3200 126),Z6044,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4684 u56 56) u120 120),Z6892,(R u92 Z575 92)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5273 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2402,(R Z5639 u117 117),Z2402,Z2402⟩,⟨Z3454,Z6232,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4816 u12 12) u93 93),(R Z7167 u108 108),(R u1 Z825 1)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R (R Z5379 u56 56) u120 120),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2576,(R (R Z5749 u117 117) u127 127),Z2576,Z2576⟩,⟨Z3661,Z6402,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4018 u12 12),(R Z6674 u108 108),(R u65 Z71 65)⟩,⟨(R u54 Z1089 54),(R Z4942 u78 78),Z7641,(R u54 Z1089 54)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5499 u117 117),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u121 Z2951 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4422,Z6790,(R u65 Z418 65)⟩,⟨Z1359,(R (R (R Z5026 u56 56) u78 78) u120 120),Z1359,Z1359⟩,⟨(R u35 Z2194 35),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3318,(R Z6086 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R (R Z4737 u12 12) u78 78) u93 93),(R Z6955 u108 108),(R (R Z623 u5 5) u15 15)⟩,⟨(R u92 Z1650 92),(R (R Z5310 u56 56) u120 120),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2431,(R (R Z5660 u56 56) u120 120),Z2431,Z2431⟩,⟨Z3506,(R Z6280 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u84 Z891 84),(R Z4836 u12 12),Z7284,(R u84 Z891 84)⟩,⟨Z1830,Z5403,Z1830,Z1830⟩,⟨(R u35 Z2632 35),(R (R Z5771 u56 56) u120 120),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3729,Z6442,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4084 u78 78),Z6708,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z7792 u108 108),(R u71 Z1161 71)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5516 u93 93),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5970,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z463 u12 12),Z4506,Z6830,(R Z463 u12 12)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2247,(R Z5597 u127 127),Z2247,Z2247⟩,⟨Z3352,Z6126,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),(R Z4777 u12 12),(R Z7027 u108 108),(R u71 Z736 71)⟩,⟨Z1723,(R Z5332 u93 93),Z1723,Z1723⟩,⟨(R (R Z2475 u46 46) u64 64),Z5691,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3569,Z6326,Z3569,Z3569⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R (R Z4856 u12 12) u56 56) u120 120),Z7364,(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5424 u93 93),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2680,(R Z5795 u127 127),Z2680,Z2680⟩,⟨Z3776,Z6490,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,Z6580,(R u65 Z27 65)⟩,⟨(R u84 Z1009 84),(R (R Z4882 u12 12) u127 127),Z7477,(R u84 Z1009 84)⟩,⟨(R u54 Z1927 54),Z5458,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2745 u61 61),(R Z5822 u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4302 u56 56) u120 120),Z6742,(R u71 Z324 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z4988 u56 56) u78 78) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2095 57),(R (R Z5541 u93 93) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6018,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z525,(R Z4618 u127 127),Z6876,Z525⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5244 u56 56) u120 120),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2336,(R (R Z5622 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3424,Z6188,Z3424,Z3424⟩⟩,⟨⟨Z803,(R (R Z4799 u12 12) u93 93),(R Z7103 u108 108),Z803⟩,⟨Z1758,(R (R Z5360 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u57 Z2522 57),Z5732,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3619,Z6372,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3984 u12 12),Z6622,(R u1 Z43 1)⟩,⟨(R Z1070 u93 93),(R Z4924 u78 78),(R Z7601 u108 108),(R Z1070 u93 93)⟩,⟨(R Z1973 u118 118),Z5486,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4368 u127 127),Z6764,(R u71 Z367 71)⟩,⟨Z1296,(R Z5010 u78 78),Z1296,Z1296⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5563 u56 56) u93 93) u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6052,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z583,(R (R Z4700 u56 56) u120 120),(R Z6897 u108 108),Z583⟩,⟨Z1606,(R (R Z5282 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2407,(R (R Z5644 u56 56) u120 120),Z2407,Z2407⟩,⟨Z3470,Z6240,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4823 u12 12) u56 56) u93 93) u120 120),(R Z7184 u108 108),(R u65 Z845 65)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R Z5387 u56 56) u120 120),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2590,Z5754,Z2590,Z2590⟩,⟨Z3668,Z6414,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4036 u12 12) u117 117),Z6682,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R (R Z4949 u56 56) u78 78) u120 120),(R Z7708 u108 108),Z1108⟩,⟨(R u71 Z2012 71),(R Z5504 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4434,Z6798,(R u65 Z427 65)⟩,⟨(R u92 Z1370 92),(R Z5034 u78 78),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u35 Z2200 35),(R (R Z5582 u93 93) u117 117),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3322,Z6098,Z3322,Z3322⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4742 u12 12) u78 78),Z6973,(R (R Z649 u78 78) u93 93)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z5316,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2440,(R (R Z5669 u56 56) u120 120),Z2440,Z2440⟩,⟨Z3522,Z6292,Z3522,Z3522⟩⟩,⟨⟨(R u84 Z902 84),(R Z4840 u12 12),Z7295,(R u84 Z902 84)⟩,⟨Z1836,(R Z5407 u127 127),Z1836,Z1836⟩,⟨Z2652,Z5777,Z2652,Z2652⟩,⟨Z3737,Z6450,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4108 u78 78) u117 117),Z6714,Z267⟩,⟨(R u71 Z1169 71),(R (R Z4967 u78 78) u93 93),(R Z7808 u108 108),(R u71 Z1169 71)⟩,⟨Z2061,(R (R Z5520 u93 93) u127 127),Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z5978,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z482,(R (R Z4544 u56 56) u120 120),(R Z6835 u108 108),Z482⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2254,Z5602,Z2254,Z2254⟩,⟨Z3359,Z6138,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4783 u12 12) u127 127),Z7038,(R u71 Z745 71)⟩,⟨Z1735,(R (R Z5339 u93 93) u127 127),Z1735,Z1735⟩,⟨(R (R Z2480 u46 46) u64 64),Z5696,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3575,(R Z6334 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z950 84),(R Z4860 u12 12),(R Z7393 u108 108),(R u84 Z950 84)⟩,⟨Z1879,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1879,Z1879⟩,⟨Z2695,Z5800,Z2695,Z2695⟩,⟨Z3800,Z6502,Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38112 ok38112)
