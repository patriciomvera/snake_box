import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34579 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008926172627337306) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 918828889097732140) (lf 99517413499043) (lf 99517413499043)) (node (lf 53331750412361) (lf 8855473106447699329120) (lf 53331750412361) (lf 53331750412361)) (node (lf 1126035161941164210) (lf 7231799293808627335180) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1663115) (lf 1080947480969412632) (lf 1663115) (lf 1663115)) (node (lf 102266058326154) (lf 98964503035956) (lf 102266058326154) (lf 102266058326154)) (node (lf 8191327264458147414166) (lf 1130525562327777302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211553) (lf 999907978860281876) (lf 3211553) (lf 3211553))) (node (node (lf 46732801187861) (lf 837755301054070812) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362412057) (lf 126458467762266) (lf 4362412057) (lf 4362412057)) (node (lf 123710025162911) (lf 1130534361507938372) (lf 123710025162911) (lf 123710025162911)) (node (lf 3539291) (lf 972886382169751588) (lf 3539291) (lf 3539291))) (node (node (lf 50029725442067) (lf 8855301938875533361192) (lf 50029725442067) (lf 50029725442067)) (node (lf 126457193447558) (lf 1035933474525855808) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449960523) (lf 7231871349203642138632) (lf 7449960523) (lf 7449960523)) (node (lf 1008898684568207400) (lf 8191264192615101841456) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 1204363) (lf 6346382606463792283672) (lf 1204363) (lf 1204363)) (node (lf 126455112851590) (lf 1008900881645305900) (lf 126455112851590) (lf 126455112851590)) (node (lf 131956429430988) (lf 1130493675550572552) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056413) (lf 891803995080015884) (lf 2056413) (lf 2056413))) (node (node (lf 7527046286980976582794) (lf 8855446045267516456984) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96768634470564) (lf 131953878499386) (lf 96768634470564) (lf 96768634470564)) (node (lf 123709622509781) (lf 1130496975964553252) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195179) (lf 7453340372176197894166) (lf 3195179) (lf 3195179))) (node (node (lf 117110136348821) (lf 1008892085149630492) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956091) (lf 16107044970) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764496) (lf 1130531064717836382) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244399) (lf 8191147093527231856678) (lf 3244399) (lf 3244399))) (node (node (lf 1946329101) (lf 8043744278822639026216) (lf 1946329101) (lf 1946329101)) (node (lf 12101532535098123517960) (lf 7114358856) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129856929895) (lf 7453277314084833198088) (lf 62129856929895) (lf 62129856929895)) (node (lf 12483387450) (lf 972886383914582078) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 4630814725) (lf 94568200896536) (lf 4630814725) (lf 4630814725)) (node (lf 2751766537) (lf 119858847760436) (lf 2751766537) (lf 2751766537)) (node (lf 8043744303020015894674) (lf 1130493675819008012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211529) (lf 909835985775837196) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 6641602571436743295004) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 14630469704) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350171) (lf 1130525563401519142) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359035) (lf 7453232287984164061210) (lf 3359035) (lf 3359035))) (node (node (lf 711652314142883974) (lf 774711501595705384) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953567408) (lf 8265105217603160948794) (lf 12953567408) (lf 12953567408)) (node (lf 13208400238713586335782) (lf 7969660047360073564168) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3441023) (lf 7674755353052736733222) (lf 3441023) (lf 3441023))) (node (node (lf 999903581552459926) (lf 1080956277062713384) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112163810721930) (lf 8265105231896812109908) (lf 112163810721930) (lf 112163810721930)) (node (lf 1974385) (lf 936857583271673864) (lf 1974385) (lf 1974385)) (node (lf 1138794) (lf 7969930296323065118788) (lf 1138794) (lf 1138794)))) (node (node (node (lf 40134926082057) (lf 117657945423896) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 8855355988668131672116) (lf 128104984289417) (lf 128104984289417)) (node (lf 990909030104334484) (lf 1130500273425743892) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178773) (lf 891797398547021844) (lf 3178773) (lf 3178773))) (node (node (lf 3422773267) (lf 10469572636) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 119860995244116) (lf 12148170899) (lf 12148170899)) (node (lf 14832738461) (lf 1130514568956166192) (lf 14832738461) (lf 14832738461)) (node (lf 3342673) (lf 7453232293481722200100) (lf 3342673) (lf 3342673))) (node (node (lf 204821) (lf 123156577386536) (lf 204821) (lf 204821)) (node (lf 1613893) (lf 918839883811356736) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 8191047997842755108872) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 981868290710913048) (lf 909835987789103146) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 12013838499) (lf 11543543852) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 1080981566769725526) (lf 121510062301325) (lf 121510062301325)) (node (lf 1085498367650955440) (lf 8781695088973470040072) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 9060728904) (lf 1071978770393317470) (lf 9060728904) (lf 9060728904))))) (node (node (node (node (lf 548883) (lf 123154362826848) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 8486457131592242069548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 62127843418185) (lf 1080987064327864416) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 6125012663782550487052) (lf 7986798679) (lf 7986798679))) (node (node (lf 9887652997286160605188) (lf 8855355973274968883224) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3288703019) (lf 98964503085108) (lf 3288703019) (lf 3288703019)) (node (lf 9076798001593970114710) (lf 1130494776270176282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178789) (lf 8560226080294565445652) (lf 3178789) (lf 3178789))) (node (node (lf 86321931657363) (lf 864776897476165660) (lf 86321931657363) (lf 86321931657363)) (node (lf 171528109228056) (lf 15033204832) (lf 171528109228056) (lf 171528109228056)) (node (lf 123160269373598) (lf 138003609075806) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375457) (lf 7969903257133114802212) (lf 3375457) (lf 3375457))) (node (node (lf 1270064574820999186) (lf 963862685005971496) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 48933703852101) (lf 1080969472141819968) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 7969741112153366380552) (lf 58830516477995) (lf 58830516477995)) (node (lf 92368305733672) (lf 8191291214212866113584) (lf 92368305733672) (lf 92368305733672)))) (node (node (node (lf 1597587) (lf 7526974227183351070744) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1080958476085919788) (lf 2751782949) (lf 2751782949)) (node (lf 131956429430928) (lf 1130507969201946632) (lf 131956429430928) (lf 131956429430928)) (node (lf 1720444884563640382) (lf 8191102043237306908684) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187979) (lf 1035911484293300248) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (node (lf 123709622509721) (lf 1130514568150859812) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178801) (lf 7674728322658879438870) (lf 3178801) (lf 3178801))) (node (node (lf 7822230220957885309074) (lf 85769021325340) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115691405471) (lf 7527136375461634375738) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709823844560) (lf 5534653800828964536328) (lf 123709823844560) (lf 123709823844560)) (node (lf 3482023) (lf 7969849215037097885734) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 963862687690440744) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829174317131) (lf 131948912394312) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826572574799) (lf 891817188951310344) (lf 69826572574799) (lf 69826572574799)) (node (lf 1138760) (lf 7969903271426765963326) (lf 1138760) (lf 1138760)))) (node (node (node (lf 13221568645) (lf 774702705502683160) (lf 13221568645) (lf 13221568645)) (node (lf 7046832169) (lf 12080463924) (lf 7046832169) (lf 7046832169)) (node (lf 12544182333624451366932) (lf 1130507969470382092) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326217) (lf 8560199054298754662412) (lf 3326217) (lf 3326217))) (node (node (lf 5436219409) (lf 7895981168451274506268) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607913) (lf 16107044936) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956933029609626) (lf 1130507971483648042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244351) (lf 7453340374375221149722) (lf 3244351) (lf 3244351))) (node (node (lf 963857191810515078) (lf 7527082322370501181480) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 981886980462428218) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 7010438362724686807048) (lf 131407277777095) (lf 131407277777095)) (node (lf 702645113813434392) (lf 8781559997477323096102) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 6510092317) (lf 8264952087519248678956) (lf 6510092317) (lf 6510092317)) (node (lf 44535388921925) (lf 1080980466318475348) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 1071965572093034504) (lf 62129856913457) (lf 62129856913457)) (node (lf 981886982408585274) (lf 8560262135479863541828) (lf 981886982408585274) (lf 981886982408585274)))) (node (node (node (lf 9740205152083657228297) (lf 126454038577176) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 1044931881915957384) (lf 8043744285419708792884) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 103367511432038939215151126) (lf 1130525562193559572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293461) (lf 7453223277486374420500) (lf 3293461) (lf 3293461))) (node (node (lf 12013707411) (lf 119857237147676) (lf 12013707411) (lf 12013707411)) (node (lf 3557187621) (lf 14227947604) (lf 3557187621) (lf 3557187621)) (node (lf 53332690034767) (lf 1130531061630828592) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473749) (lf 8560036937906308562980) (lf 3473749) (lf 3473749))) (node (node (lf 5972893705) (lf 131952670539816) (lf 5972893705) (lf 5972893705)) (node (lf 55531042054213) (lf 8265123235300205346880) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 6493992579054663139336) (lf 57731273498665) (lf 57731273498665)) (node (lf 1080947482513244184) (lf 8191264189316566958122) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 15235080355) (lf 11543756844) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989769868) (lf 1035947767908565082) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987)) (node (lf 112159246549068) (lf 8191327257303536304202) (lf 112159246549068) (lf 112159246549068))))) (node (node (node (node (lf 1138821) (lf 126452897726564) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 963864884968865836) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 101553310987325458780586000) (lf 8456585316) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577798361) (lf 7453178237092054122508) (lf 16577798361) (lf 16577798361))) (node (node (lf 112711552868493) (lf 8043744270026546003992) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 112162668904506) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106603545) (lf 138001998102554) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309861) (lf 6125057705276382412822) (lf 3309861) (lf 3309861))) (node (node (lf 117110136283283) (lf 1035913683047874588) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 15033417824) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018385) (lf 1130522267282505802) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375461) (lf 8191291207615796346916) (lf 3375461) (lf 3375461))) (node (node (lf 8043492070650799079562) (lf 92367433039912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933166948361) (lf 981902372551442504) (lf 48933166948361) (lf 48933166948361)) (node (lf 876589) (lf 7231889363602151653384) (lf 876589) (lf 876589)) (node (lf 954857688062918700) (lf 8560289146082511536176) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 872488965) (lf 6641584554839210524696) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 94566456573996) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430150867) (lf 1130517864806744072) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 7453277316283856453644) (lf 3195139) (lf 3195139))) (node (node (lf 1302663) (lf 756690504137375772) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 12885721152) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564368537) (lf 1130534359360454692) (lf 14564368537) (lf 14564368537)) (node (lf 3309873) (lf 7674755344256643710998) (lf 3309873) (lf 3309873))) (node (node (lf 1237015) (lf 8855473069064303984668) (lf 1237015) (lf 1237015)) (node (lf 12886466718) (lf 8486367067296275890234) (lf 12886466718) (lf 12886466718)) (node (lf 15504007331) (lf 7453115184498247565320) (lf 15504007331) (lf 15504007331)) (node (lf 3252619) (lf 7674728331454972461094) (lf 3252619) (lf 3252619))) (node (node (lf 990878240020267148) (lf 8855446054063609479208) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979639883) (lf 8043744298613848326220) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 891820487486242824) (lf 69826438291535) (lf 69826438291535)) (node (lf 14362402902) (lf 7969930293024530235454) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 11074183301) (lf 810731500642664472) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 864790091615698996) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510330785989) (lf 1130525561656688652) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260685) (lf 8781587004781436207116) (lf 3260685) (lf 3260685))) (node (node (lf 11879456905) (lf 774704904928591900) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564863656) (lf 119860458373196) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832853205) (lf 1130517867088445482) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 8191264180520473935898) (lf 3547567) (lf 3547567))) (node (node (lf 1677910037) (lf 810740300359565352) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 102263037919290) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 7674521149379438624776) (lf 128108608413863) (lf 128108608413863)) (node (lf 774702708119928856) (lf 8560262118987189125158) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 1297089473536032784) (lf 102266124582956) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 44535388872717) (lf 981902373222563926) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 8781559980984648679432) (lf 62129454063665) (lf 62129454063665)) (node (lf 102263642112058) (lf 972891882009591888) (lf 102263642112058) (lf 102263642112058)))) (node (node (node (lf 6198790635083801870468) (lf 8043645190834743672856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342104577746755618) (lf 8486484157588052852788) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 122610110881991) (lf 1130494776001740822) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277079) (lf 7453277320681902964756) (lf 3277079) (lf 3277079))) (node (node (lf 14161207443) (lf 131951865233436) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 123159664394326) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909938767) (lf 1130514569895690302) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408215) (lf 8560081973902582349860) (lf 3408215) (lf 3408215))) (node (node (lf 119307280507017) (lf 837761898123837480) (lf 119307280507017) (lf 119307280507017)) (node (lf 116561924366530) (lf 981890280339488832) (lf 116561924366530) (lf 116561924366530)) (node (lf 57731139051561) (lf 7674584199774221926408) (lf 57731139051561) (lf 57731139051561)) (node (lf 85771235688476) (lf 7453340386469849055280) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 29140078370853) (lf 864785691287486508) (lf 29140078370853) (lf 29140078370853)) (node (lf 6376005711) (lf 8855473103149164445786) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635)) (node (lf 116557293060180) (lf 8781650092559614853200) (lf 116557293060180) (lf 116557293060180))))) (node (node (node (node (lf 1138823) (lf 9060728932) (lf 1138823) (lf 1138823)) (node (lf 161635054714919) (lf 981879283478380588) (lf 161635054714919) (lf 161635054714919)) (node (lf 132506252353741) (lf 1130480481410842632) (lf 132506252353741) (lf 132506252353741)) (node (lf 16510681304) (lf 6272631652368769122316) (lf 16510681304) (lf 16510681304))) (node (node (lf 112711552966797) (lf 981868288362102808) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 123157785346106) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287332425) (lf 1130525562596212762) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 8191102048734865047574) (lf 3260711) (lf 3260711))) (node (node (lf 99516071190661) (lf 963856088875843612) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998078634) (lf 1032292) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457315920) (lf 1130525566220091472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408231) (lf 7231916401692590342182) (lf 3408231) (lf 3408231))) (node (node (lf 1286173) (lf 8855355982071061905448) (lf 1286173) (lf 1286173)) (node (lf 57729796874249) (lf 1008926169741606984) (lf 57729796874249) (lf 57729796874249)) (node (lf 827469) (lf 7969759126551875895304) (lf 827469) (lf 827469)) (node (lf 12080701492) (lf 7674728344649111994430) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1409392645) (lf 7822176175558769311768) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 12080185396) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698602707) (lf 1130534357481406472) (lf 14698602707) (lf 14698602707)) (node (lf 3260675) (lf 7453367388276404027404) (lf 3260675) (lf 3260675))) (node (node (lf 139277) (lf 8264898035527627112476) (lf 139277) (lf 139277)) (node (lf 11216124835161333628944) (lf 12885934144) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 52232909840411) (lf 138001998200870) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211577) (lf 8191291199919214952470) (lf 3211577) (lf 3211577))) (node (node (lf 1252047977019793426) (lf 94569274638376) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 532543) (lf 981886979388538938) (lf 532543) (lf 532543)) (node (lf 13134550210374361710628) (lf 7010429355525432049672) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3416479) (lf 936857585284939814) (lf 3416479) (lf 3416479))) (node (node (lf 14966579355) (lf 1080956277062664232) (lf 14966579355) (lf 14966579355)) (node (lf 12175328519692063703115) (lf 1080976068271964236) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16108085478) (lf 8191237149027105013768) (lf 16108085478) (lf 16108085478)) (node (lf 1138788) (lf 936857587298205764) (lf 1138788) (lf 1138788)))) (node (node (node (lf 1237127) (lf 105563317338136) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 98963160629300) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510330671253) (lf 1130488178797658132) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 6051225691885624573972) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 810733701947621404) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 13691076684) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 1130534359763107882) (lf 15101305037) (lf 15101305037)) (node (lf 3260747) (lf 6272640672762163413028) (lf 3260747) (lf 3260747))) (node (node (lf 1677910025) (lf 112161460944936) (lf 1677910025) (lf 1677910025)) (node (lf 15235342531) (lf 1080966172667363386) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 6051225685288554807304) (lf 131407143297191) (lf 131407143297191)) (node (lf 83571943997464) (lf 7453277332776530870314) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 2885984291) (lf 116559775957036) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 117654858530902) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 8781587002582412951560) (lf 132506789224625) (lf 132506789224625)) (node (lf 123154362794056) (lf 999917877820375128) (lf 123154362794056) (lf 123154362794056)))) (node (node (node (lf 756688309946753158) (lf 954846689523990552) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 102815948431523) (lf 1008905279691817012) (lf 102815948431523) (lf 102815948431523)) (node (lf 122609976631495) (lf 138001998069782) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244315) (lf 8191237155624174780436) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 8043618171436002656284) (lf 1220629) (lf 1220629)) (node (lf 12148048020) (lf 131955757547606) (lf 12148048020) (lf 12148048020)) (node (lf 12913288357932669026382) (lf 1130531062570352702) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3359067) (lf 7453367401470543560740) (lf 3359067) (lf 3359067))) (node (node (lf 118757524684948) (lf 7896071247040891846696) (lf 118757524684948) (lf 118757524684948)) (node (lf 954875284410613892) (lf 1035933474257403968) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132506789404841) (lf 8781388844198808289288) (lf 132506789404841) (lf 132506789404841)) (node (lf 864783496492089384) (lf 909835988191756336) (lf 864783496492089384) (lf 864783496492089384))) (node (node (lf 88253503491431971867082756) (lf 94564711465004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449862223) (lf 1080983765792981082) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 7969660049559096819724) (lf 2056371) (lf 2056371)) (lf 1008923973335646294))))) (node (node (node (node (node (lf 286725) (lf 119856096428122) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 8855355984270085161004) (lf 99517413531813) (lf 99517413531813)) (node (lf 62127843434569) (lf 1035951068054077536) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 8265060162915189489688) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1035926877456089140) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 1130531059885998102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244321) (lf 1044943975134068756) (lf 3244321) (lf 3244321))) (node (node (lf 83417800140907063963435012) (lf 8043645193033766928412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1405158271601672216) (lf 14630600794) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 122610245099679) (lf 138002266898506) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244383) (lf 999907979934023716) (lf 3244383) (lf 3244383))) (node (node (lf 50031738724379) (lf 864783495888109608) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035945575395639430) (lf 8855473088855513284672) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960491) (lf 891803994811580424) (lf 7449960491) (lf 7449960491)) (node (lf 92368037249064) (lf 8560199074089963962416) (lf 92368037249064) (lf 92368037249064)))) (node (node (node (lf 1335435) (lf 6641530511643681980440) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 8855446056262632734764) (lf 126455045701766) (lf 126455045701766)) (node (lf 123159329734800) (lf 1130494775062216712) (lf 123159329734800) (lf 123159329734800)) (node (lf 2048220) (lf 7453232280287582666764) (lf 2048220) (lf 2048220))) (node (node (lf 7527046286980775231620) (lf 1008889887871205400) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96768634470540) (lf 12483280954) (lf 96768634470540) (lf 96768634470540)) (node (lf 14564384981) (lf 1130500274499485732) (lf 14564384981) (lf 14564384981)) (node (lf 3244331) (lf 7969849206241004863510) (lf 3244331) (lf 3244331))) (node (node (lf 117110136283269) (lf 1008892085552283676) (lf 117110136283269) (lf 117110136283269)) (node (lf 174826644299834) (lf 1032298) (lf 174826644299834) (lf 174826644299834)) (node (lf 123709958095064) (lf 1130534363252768862) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260783) (lf 8560081975002093977638) (lf 3260783) (lf 3260783))) (node (node (lf 86322065875085) (lf 8265105207707556298792) (lf 86322065875085) (lf 86322065875085)) (node (lf 99135754527527676485861384) (lf 126450951569480) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574827) (lf 7969786148149640167432) (lf 69826572574827) (lf 69826572574827)) (node (lf 12886007872) (lf 999907981678854206) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 9463472261) (lf 7527046284777389129752) (lf 9463472261) (lf 9463472261)) (node (lf 7046766629) (lf 123157382692916) (lf 7046766629) (lf 7046766629)) (node (lf 48933972254741) (lf 1130494775330652172) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 936857583540109324) (lf 3227913) (lf 3227913))) (node (node (lf 5435957257) (lf 6862963500321660567580) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 15033172040) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510733439179) (lf 1130531060959739942) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522875) (lf 7969741122048971030554) (lf 3522875) (lf 3522875))) (node (node (lf 7895918115861830975622) (lf 774711501998358568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581246) (lf 8855401027962940342330) (lf 1581246) (lf 1581246)) (node (lf 128108608643271) (lf 8191020976244990836744) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473791) (lf 7969903258232626429990) (lf 3473791) (lf 3473791))) (node (node (lf 4362313753) (lf 1080956278002286632) (lf 4362313753) (lf 4362313753)) (node (lf 119860459298954) (lf 981901273710936148) (lf 119860459298954) (lf 119860459298954)) (node (lf 7584211025) (lf 972886380290703368) (lf 7584211025) (lf 7584211025)) (node (lf 16107233392) (lf 8191291225207982391364) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 9740061028098951421956) (lf 119856968712216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 792726454291169416) (lf 8043735278220454035508) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1761367) (lf 1130507970007253012) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 7453178241490100633620) (lf 3195157) (lf 3195157))) (node (node (lf 5570256915) (lf 112160655638556) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 123159530176596) (lf 12550824099) (lf 12550824099)) (node (lf 8265136760400524181660) (lf 1130517867491098672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375445) (lf 7674593222366639472676) (lf 3375445) (lf 3375445))) (node (node (lf 1677893641) (lf 11275108392) (lf 1677893641) (lf 1677893641)) (node (lf 55531042021443) (lf 8855355995265201438784) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 8559982879317617229832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1008889888475185176) (lf 1044943976610463786) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 121509793800333) (lf 1008926170412744794) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506722107568) (lf 5534689831825006821388) (lf 132506722107568) (lf 132506722107568)) (node (lf 963882479503720524) (lf 1071984267951456360) (lf 963882479503720524) (lf 963882479503720524))))) (node (node (node (node (lf 548899) (lf 1035951068658057312) (lf 548899) (lf 548899)) (node (lf 810742502202319010) (lf 8855392013067104190508) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 62128917192781) (lf 126450951569508) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 7010456379322219577356) (lf 2023655) (lf 2023655))) (node (node (lf 9887797112474236461060) (lf 7896161310237346398232) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 24741897609229) (lf 1080962875072053300) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 1130496975293464602) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 8781650059574266019860) (lf 3195173) (lf 3195173))) (node (node (lf 99516071190675) (lf 864776898818342940) (lf 99516071190675) (lf 99516071190675)) (node (lf 1405158271601672216) (lf 126458870415456) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 123160269340830) (lf 138004280164456) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408225) (lf 8191264186018032074788) (lf 3408225) (lf 3408225))) (node (node (lf 1270064576834273307) (lf 1008898681950765096) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 57729796874309) (lf 963886874261880904) (lf 57729796874309) (lf 57729796874309)) (node (lf 925803) (lf 8191102041038283653128) (lf 925803) (lf 925803)) (node (lf 1080956278606266408) (lf 8560226095687728234544) (lf 1080956278606266408) (lf 1080956278606266408)))) (node (node (node (lf 1597603) (lf 702645111464624152) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 94566456524844) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 1130511267736879112) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563509310) (lf 7231889365801174908940) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187975) (lf 6641584557038233780252) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 117660629778496) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384921) (lf 1130517866685792292) (lf 14564384921) (lf 14564384921)) (node (lf 3211569) (lf 8191237156723686408214) (lf 3211569) (lf 3211569))) (node (node (lf 7822230218758660702340) (lf 1080949679992897564) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105565935583390) (lf 7896071256936496496698) (lf 105565935583390) (lf 105565935583390)) (node (lf 6913040483) (lf 5682227753418909384712) (lf 6913040483) (lf 6913040483)) (node (lf 3391859) (lf 8560145025396877279270) (lf 3391859) (lf 3391859))) (node (node (lf 86321998758028) (lf 981877084857778216) (lf 86321998758028) (lf 86321998758028)) (node (lf 50032947060803) (lf 8456585288) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 7453340364479616499720) (lf 69826438324327) (lf 69826438324327)) (node (lf 13691314252) (lf 8191264200311683235902) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 10000375941) (lf 774702705905336344) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 131953475846196) (lf 57727649128457) (lf 57727649128457)) (node (lf 1531270608053633044) (lf 138001997987852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 8781559983183671934988) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 8043555121041219354652) (lf 9731940489) (lf 9731940489)) (node (lf 132503030800529) (lf 1032264) (lf 132503030800529) (lf 132503030800529)) (node (lf 9224362949183415074970) (lf 1130511270018580522) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277119) (lf 7969849208440028119066) (lf 3277119) (lf 3277119))) (node (node (lf 1253401) (lf 7822230227550390878248) (lf 1253401) (lf 1253401)) (node (lf 5033730115) (lf 8855419042361449857082) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 7231799291609604079624) (lf 131407277777063) (lf 131407277777063)) (node (lf 702645114081869848) (lf 7969930279830390702118) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 6510092313) (lf 810742497637990444) (lf 6510092313) (lf 6510092313)) (node (lf 5436448843) (lf 116556689080404) (lf 5436448843) (lf 5436448843)) (node (lf 62129856716849) (lf 7674755336560062316552) (lf 62129856716849) (lf 62129856716849)) (node (lf 981886982677020730) (lf 936859786455679050) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 84122371432581) (lf 10201415704) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915941000) (lf 963869283015376948) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12618104419557713788950) (lf 1130534358286712852) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162391) (lf 7969732111551181389844) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 10469802012) (lf 14161191059) (lf 14161191059)) (node (lf 3557187605) (lf 131955623329876) (lf 3557187605) (lf 3557187605)) (node (lf 69825498701915) (lf 1130534360165761072) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490133) (lf 8781397866791225835556) (lf 3490133) (lf 3490133))) (node (node (lf 729113) (lf 11275321384) (lf 729113) (lf 729113)) (node (lf 55531042086981) (lf 981890278594658368) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 7231862342004387381256) (lf 62129454243913) (lf 62129454243913)) (node (lf 83571944439832) (lf 8560199070791429079082) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 12013887651) (lf 7084387488397454164012) (lf 12013887651) (lf 12013887651)) (node (lf 990904631520952460) (lf 119853881786458) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1080976069815566412) (lf 8191327260602071187536) (lf 1080976069815566412) (lf 1080976069815566412))))) (node (node (node (node (lf 1204357) (lf 9329000548) (lf 1204357) (lf 1204357)) (node (lf 810742502202318980) (lf 963864885371519020) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 101553901283135817486237712) (lf 131949851967588) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510681304) (lf 7674539165976971395084) (lf 16510681304) (lf 16510681304))) (node (node (lf 95118293049477) (lf 8265105198911463276568) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288703013) (lf 116560715481146) (lf 3288703013) (lf 3288703013)) (node (lf 53332287348809) (lf 1130514567479771162) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 7453223278585886048278) (lf 3162407) (lf 3162407))) (node (node (lf 86321931657349) (lf 85769021095964) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015911276715) (lf 15435874404) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338137) (lf 1130525565817438282) (lf 6510338137) (lf 6510338137)) (node (lf 3457381) (lf 8560289139485441769508) (lf 3457381) (lf 3457381))) (node (node (lf 8043618172539944263818) (lf 7822338313941447966760) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 57729259970569) (lf 1008923970718318664) (lf 57729259970569) (lf 57729259970569)) (node (lf 925797) (lf 891806193834868744) (lf 925797) (lf 925797)) (node (lf 963864887317676076) (lf 8781695110963702595632) (lf 963864887317676076) (lf 963864887317676076)))) (node (node (node (lf 1409359877) (lf 92369177608216) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128487) (lf 1080958477025542188) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698586323) (lf 1130522262853320712) (lf 14698586323) (lf 14698586323)) (node (lf 3219847) (lf 891817189219745804) (lf 3219847) (lf 3219847))) (node (node (lf 86871083401350) (lf 7822176177757792567324) (lf 86871083401350) (lf 86871083401350)) (node (lf 11215908654132547092496) (lf 126456722931776) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101272217) (lf 1130496976098770982) (lf 15101272217) (lf 15101272217)) (node (lf 3326257) (lf 8191264178321450680342) (lf 3326257) (lf 3326257))) (node (node (lf 152833727062034) (lf 1080949679992946716) (lf 152833727062034) (lf 152833727062034)) (node (lf 12819316894) (lf 864793390150582330) (lf 12819316894) (lf 12819316894)) (node (lf 126459072495778) (lf 7674476113383164837896) (lf 126459072495778) (lf 126459072495778)) (node (lf 3449251) (lf 7969876236634862157862) (lf 3449251) (lf 3449251))) (node (node (lf 120956816359564) (lf 1008898683964227624) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829979607107) (lf 963882478899740748) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503521126143666995278) (lf 7453367386077380771848) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 14630871130) (lf 8191291221909447508030) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 13221666949) (lf 7527082313574408159256) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 918833285130944564) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510599237829) (lf 1130531059214909452) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293453) (lf 7010438369321756573716) (lf 3293453) (lf 3293453))) (node (node (lf 14026940553) (lf 98966515908636) (lf 14026940553) (lf 14026940553)) (node (lf 1080961228892078224) (lf 123158993305676) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14832853197) (lf 1130522265135022122) (lf 14832853197) (lf 14832853197)) (node (lf 3408201) (lf 8560199061995336056858) (lf 3408201) (lf 3408201))) (node (node (lf 1677910025) (lf 102265856147496) (lf 1677910025) (lf 1677910025)) (node (lf 15235326147) (lf 1035930175990972474) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 7969669054559328321544) (lf 131407143526599) (lf 131407143526599)) (node (lf 810731504870522904) (lf 8781623047872106397734) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 1297089473536000016) (lf 105564659515436) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 114912724082885) (lf 981902373625217110) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074449) (lf 7969930263337716285448) (lf 132507192074449) (lf 132507192074449)) (node (lf 102263910547514) (lf 999913479773864016) (lf 102263910547514) (lf 102263910547514)))) (node (node (node (lf 684626317392527492) (lf 8486367048604578218008) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1342130966025822242) (lf 981883681927544884) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 122610110881943) (lf 1130496975025029142) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293463) (lf 7453340371076686266388) (lf 3293463) (lf 3293463))) (node (node (lf 12013756563) (lf 10470015004) (lf 12013756563) (lf 12013756563)) (node (lf 12148162724) (lf 14362116182) (lf 12148162724) (lf 12148162724)) (node (lf 69825364451415) (lf 1130517868430622782) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424599) (lf 7453340379872779288612) (lf 3424599) (lf 3424599))) (node (node (lf 119307280490633) (lf 864783492264230952) (lf 119307280490633) (lf 119307280490633)) (node (lf 954875284410613892) (lf 1008911876358930496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129453998121) (lf 7969732104954111623176) (lf 62129453998121) (lf 62129453998121)) (node (lf 954848891969896476) (lf 7969849220534656024624) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 55528357437477) (lf 7896071249239915102252) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 1035947769519194202) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 891794099475218444) (lf 2023603) (lf 2023603)) (lf 1035944471588290644)))) (node (node (node (node (lf 1204359) (lf 1080990363466727526) (lf 1204359) (lf 1204359)) (node (lf 161635054706722) (lf 981879283881033772) (lf 161635054706722) (lf 161635054706722)) (node (lf 123709085556881) (lf 1130484879457419272) (lf 123709085556881) (lf 123709085556881)) (node (lf 1900760) (lf 7231862344203410636812) (lf 1900760) (lf 1900760))) (node (node (lf 6346382602072256233604) (lf 8486484142194890063896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 12483067962) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332377) (lf 1130531060154433562) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309863) (lf 7453250300183650320406) (lf 3309863) (lf 3309863))) (node (node (lf 117108257235077) (lf 8855401011470265925660) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998078618) (lf 15435907174) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212121) (lf 1130531063778312272) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457383) (lf 891809494383067174) (lf 3457383) (lf 3457383))) (node (node (lf 1946378261) (lf 954855486690852904) (lf 1946378261) (lf 1946378261)) (node (lf 57730333745161) (lf 119855223881800) (lf 57730333745161) (lf 57730333745161)) (node (lf 827437) (lf 8560054936911655288840) (lf 827437) (lf 827437)) (node (lf 98965106786356) (lf 8191237178713918963774) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 2483134469) (lf 8264898033328603856920) (lf 2483134469) (lf 2483134469)) (node (lf 3288670245) (lf 112162266251316) (lf 3288670245) (lf 3288670245)) (node (lf 14430134467) (lf 1130484879725854732) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 7674728317161321299980) (lf 3318163) (lf 3318163))) (node (node (lf 3288473613) (lf 756690506016423964) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766697) (lf 13690830920) (lf 106114751766697) (lf 106114751766697)) (node (lf 1558297154224275530) (lf 1130514568285077542) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227961) (lf 6125057707475405668378) (lf 3227961) (lf 3227961))) (node (node (lf 152837887819799) (lf 7527046293573482151976) (lf 152837887819799) (lf 152837887819799)) (node (lf 4362592305) (lf 8043699252721969889338) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 891794099206782984) (lf 1892455) (lf 1892455)) (node (lf 3359103) (lf 972886382303969318) (lf 3359103) (lf 3359103))) (node (node (lf 12819095703) (lf 92367433269288) (lf 12819095703) (lf 12819095703)) (node (lf 12175328519692063694914) (lf 112158642569292) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1966319) (lf 8560172030501967134728) (lf 1966319) (lf 1966319)) (node (lf 15436144742) (lf 972886384317235268) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1368199) (lf 10201137176) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 7822338320538517733428) (lf 97318121808009) (lf 97318121808009)) (node (lf 990910679573217476) (lf 1130493676355878932) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3260687) (lf 6125012668180596998164) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 8855247889082935050268) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 131955086458956) (lf 3959857203) (lf 3959857203)) (node (lf 15101304989) (lf 1130507971886301232) (lf 15101304989) (lf 15101304989)) (node (lf 3178833) (lf 6494001601647080685604) (lf 3178833) (lf 3178833))) (node (node (lf 48929945346057) (lf 116559507521576) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161633475) (lf 102263037968442) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 7453178234893030866952) (lf 135805189808295) (lf 135805189808295)) (node (lf 918817895927611416) (lf 7453340383171314171946) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 2886000675) (lf 117659287601196) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 1080981565830103126) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124957392) (lf 8191327221019652587528) (lf 132507124957392) (lf 132507124957392)) (node (lf 9060515912) (lf 1044953874094162008) (lf 9060515912) (lf 9060515912)))) (node (node (node (lf 1155211) (lf 963853888912949272) (lf 1155211) (lf 1155211)) (node (lf 94569476931722) (lf 1035926877187637300) (lf 94569476931722) (lf 94569476931722)) (node (lf 135804653068487) (lf 1130514567211335702) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277083) (lf 8781532965983954173972) (lf 3277083) (lf 3277083))) (node (node (lf 29139004497941) (lf 8264979100320919928860) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362510377) (lf 14362329174) (lf 4362510377) (lf 4362510377)) (node (lf 12913288357932668993614) (lf 1130534361105285182) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3391835) (lf 7674728330355460833316) (lf 3391835) (lf 3391835))) (node (node (lf 118757524684936) (lf 8265006128515753967656) (lf 118757524684936) (lf 118757524684936)) (node (lf 116561924366468) (lf 105560230625344) (lf 116561924366468) (lf 116561924366468)) (node (lf 15638257833) (lf 6272640657369000624136) (lf 15638257833) (lf 15638257833)) (node (lf 92368037019688) (lf 972886382975057968) (lf 92368037019688) (lf 92368037019688))) (node (node (lf 88255274378863047984037892) (lf 94565114118188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 123152416669792) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795)) (lf 117656804687958))))) (node (node (node (node (node (lf 548869) (lf 119855828156506) (lf 548869) (lf 548869)) (node (lf 99517145063557) (lf 7896161321232462676012) (lf 99517145063557) (lf 99517145063557)) (node (lf 62128917192783) (lf 1080987063388291168) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 7674521151578461880332) (lf 8523800679) (lf 8523800679))) (node (node (lf 24740152582149) (lf 918817893578801176) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055131685) (lf 8855473082258443518004) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076770979996205891734) (lf 1130534358420930582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277089) (lf 7674755343157132083220) (lf 3277089) (lf 3277089))) (node (node (lf 83418980732527781374738436) (lf 8265006121918684200988) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 171528109326360) (lf 131956025983066) (lf 171528109326360) (lf 171528109326360)) (node (lf 123160269373654) (lf 138002669551696) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277151) (lf 1071965573972082724) (lf 3277151) (lf 3277151))) (node (node (lf 50031738707987) (lf 918826688061177896) (lf 50031738707987) (lf 50031738707987)) (node (lf 126458200121478) (lf 1080969471202246720) (lf 126458200121478) (lf 126458200121478)) (node (lf 7181262891) (lf 7453232278088559411208) (lf 7181262891) (lf 7181262891)) (node (lf 1035920282332479528) (lf 8781560002974881234992) (lf 1035920282332479528) (lf 1035920282332479528)))) (node (node (node (lf 1597579) (lf 85772107743256) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 1035922479141126188) (lf 1384489) (lf 1384489)) (node (lf 131955422757008) (lf 1130496974085505032) (lf 131955422757008) (lf 131955422757008)) (node (lf 69826438225983) (lf 7674593209172499939340) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647185) (lf 83569998069784) (lf 647185) (lf 647185)) (node (lf 95119165653132) (lf 12885491776) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441764505) (lf 1130507971080994852) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260715) (lf 891820488425766934) (lf 3260715) (lf 3260715))) (node (node (lf 6641530511650192507012) (lf 8855446047466539712540) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1432213955031851066) (lf 16107159664) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 123709958095056) (lf 1130534363923857512) (lf 123709958095056) (lf 123709958095056)) (node (lf 3285391) (lf 891817190964576294) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 963862686348263464) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 1080990361923141704) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 8560081958509419560968) (lf 62129856929871) (lf 62129856929871)) (node (lf 12886040640) (lf 1044943977952641086) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 10000343173) (lf 7822194189957278826520) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 12080414772) (lf 57727112224777) (lf 57727112224777)) (node (lf 1531272257522516036) (lf 1130496974353940492) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260681) (lf 7674755338759085572108) (lf 3260681) (lf 3260681))) (node (node (lf 401425) (lf 774704902646890524) (lf 401425) (lf 401425)) (node (lf 132503030833297) (lf 819272) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675210) (lf 1130534359494672422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162431) (lf 7453250302382673575962) (lf 3162431) (lf 3162431))) (node (node (lf 963853893275631750) (lf 774711503340535848) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953567408) (lf 8265123232001670463546) (lf 12953567408) (lf 12953567408)) (node (lf 128108608643239) (lf 6051207670890045292552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506559) (lf 8191264187117543702566) (lf 3506559) (lf 3506559))) (node (node (lf 6509797401) (lf 98967589650476) (lf 6509797401) (lf 6509797401)) (node (lf 119860392116362) (lf 1008922871877861460) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584210993) (lf 999907978054975496) (lf 7584210993) (lf 7584210993)) (node (lf 1106046) (lf 8560226106682844512324) (lf 1106046) (lf 1106046)))) (node (node (node (lf 9740205143287027277828) (lf 123155503644696) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1044931881915957412) (lf 954862083760619572) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 52232775720983) (lf 138001998053396) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 7969687075554907602964) (lf 3227925) (lf 3227925))) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 837768498751226002) (lf 14227898452) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1826911) (lf 1130522265537675312) (lf 1826911) (lf 1826911)) (node (lf 3391829) (lf 7969741127546529169444) (lf 3391829) (lf 3391829))) (node (node (lf 5972893717) (lf 126455112319016) (lf 5972893717) (lf 5972893717)) (node (lf 46734412161093) (lf 954868681233039424) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841)) (node (lf 83571944226840) (lf 7674755355251759988778) (lf 83571944226840) (lf 83571944226840))) (node (node (lf 11476983971) (lf 11543593004) (lf 11476983971) (lf 11476983971)) (node (lf 990906280989769924) (lf 8855446081551400173658) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899)) (node (lf 981896878281670732) (lf 8191291228506517274698) (lf 981896878281670732) (lf 981896878281670732))))) (node (node (node (node (lf 1161964990027153412) (lf 1080987064931844192) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 774711505958748292) (lf 954857687458938924) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 62128917192777) (lf 1080990361923141732) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023639) (lf 7231817308207136849932) (lf 2023639) (lf 2023639))) (node (node (lf 9887797121270329483268) (lf 8265096191712208519192) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3020251173) (lf 105565599039546) (lf 3020251173) (lf 3020251173)) (node (lf 53332287348821) (lf 1130500273828397082) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227941) (lf 8781695095570539806740) (lf 3227941) (lf 3227941))) (node (node (lf 117108257235091) (lf 954848888547246108) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 15033253984) (lf 1531963) (lf 1531963)) (node (lf 122610177982622) (lf 138004682817646) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490145) (lf 8560199067492894195748) (lf 3490145) (lf 3490145))) (node (node (lf 1270064576834265106) (lf 92365688209448) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 44535120437257) (lf 1008922871206674504) (lf 44535120437257) (lf 44535120437257)) (node (lf 876645) (lf 8560036922513145774088) (lf 876645) (lf 876645)) (node (lf 837764098019508268) (lf 8560262124484747264048) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 7158066364012550996100) (lf 702645111867277336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1035922479409578028) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107603027) (lf 138001997955080) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 92369446043676) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 119859653066816) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272277) (lf 1130525563267301412) (lf 15101272277) (lf 15101272277)) (node (lf 3244337) (lf 909835986446925846) (lf 3244337) (lf 3244337))) (node (node (lf 7822230220957683957892) (lf 85770363502620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12886466746) (lf 8043645209526441345082) (lf 12886466746) (lf 12886466746)) (node (lf 7181492323) (lf 7231754255613330292744) (lf 7181492323) (lf 7181492323)) (node (lf 3473779) (lf 891820489499508774) (lf 3473779) (lf 3473779))) (node (node (lf 120956816408724) (lf 1008898682219397160) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829040083011) (lf 131949851967560) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076833871) (lf 7969849198544423469064) (lf 61030076833871) (lf 61030076833871)) (node (lf 13691347020) (lf 8560199081786545356862) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 11074117765) (lf 8855211858086892765208) (lf 11074117765) (lf 11074117765)) (node (lf 7046766601) (lf 12080627764) (lf 7046766601) (lf 7046766601)) (node (lf 1531272257522401300) (lf 1130514566540247052) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 8191291194421656813580) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 774704904525938716) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 116561923440716) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956382669815962) (lf 138001998233642) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309887) (lf 909835986715361306) (lf 3309887) (lf 3309887))) (node (node (lf 1677910037) (lf 8264952085320225423400) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 981886981804605498) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 891795198718427144) (lf 135805324288199) (lf 135805324288199)) (node (lf 756688309341978648) (lf 8191291208715307974694) (lf 756688309341978648) (lf 756688309341978648))) (node (node (lf 1297071878934036496) (lf 810742498040643628) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 44535388921869) (lf 1080980466318524500) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161873) (lf 8191264170624869285896) (lf 7584161873) (lf 7584161873)) (node (lf 1008908580441292858) (lf 999910181238980682) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 92918464454789) (lf 131951596797976) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 8855401024664405458996) (lf 1400875) (lf 1400875)) (node (lf 12618104422856315822102) (lf 1130488178931875862) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3211543) (lf 7453232284685629177876) (lf 3211543) (lf 3211543))) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 14228111444) (lf 3557072917) (lf 3557072917)) (node (lf 53332690001999) (lf 1130511271360757822) (lf 53332690001999) (lf 53332690001999)) (node (lf 3539285) (lf 7453250307880231714852) (lf 3539285) (lf 3539285))) (node (node (lf 84122774184073) (lf 7084387486198430908456) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747289283) (lf 981890278997311552) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273269289) (lf 891802895299936264) (lf 57731273269289) (lf 57731273269289)) (node (lf 756690508633669660) (lf 7231979457584931782704) (lf 756690508633669660) (lf 756690508633669660))) (node (node (lf 15235113123) (lf 837764095804915756) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989720716) (lf 1080983764853358682) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056439) (lf 6493920523659648335884) (lf 2056439) (lf 2056439)) (node (lf 112159246762060) (lf 8560262142076933308496) (lf 112159246762060) (lf 112159246762060))))) (node (node (node (node (lf 1335429) (lf 131950455947364) (lf 1335429) (lf 1335429)) (node (lf 161630893957154) (lf 8855401020266358947884) (lf 161630893957154) (lf 161630893957154)) (node (lf 101553901350691461298487312) (lf 1080990362862747750) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2015464) (lf 7969687071156861091852) (lf 2015464) (lf 2015464))) (node (node (lf 112710479093893) (lf 963853891597418520) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288702989) (lf 117660227125306) (lf 3288702989) (lf 3288702989)) (node (lf 53332287348761) (lf 1130517866014703642) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211559) (lf 7453232285785140805654) (lf 3211559) (lf 3211559))) (node (node (lf 99516339658901) (lf 918820093004709916) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015911276699) (lf 868452) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338129) (lf 1130531063375659082) (lf 6510338129) (lf 6510338129)) (node (lf 3506533) (lf 7453250308979743342630) (lf 3506533) (lf 3506533))) (node (node (lf 8043618171440365453450) (lf 8265060171711282511912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57730333810761) (lf 117654858416200) (lf 57730333810761) (lf 57730333810761)) (node (lf 925773) (lf 7453250292487068925960) (lf 925773) (lf 925773)) (node (lf 1035922481355735084) (lf 891820491110121534) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 2483101701) (lf 7084306412609045069848) (lf 2483101701) (lf 2483101701)) (node (lf 2751782921) (lf 102266661453876) (lf 2751782921) (lf 2751782921)) (node (lf 14295916739) (lf 1130525561388253192) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 7453340366678639755276) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 7895963154052764991516) (lf 1187857) (lf 1187857)) (node (lf 11216124826914660876304) (lf 12885770304) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1008925627905638552) (lf 1130500274633703462) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522869) (lf 8560199059796312801302) (lf 3522869) (lf 3522869))) (node (node (lf 1252047977019793426) (lf 85770363551772) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1581121) (lf 8855301948771138011194) (lf 1581121) (lf 1581121)) (node (lf 6778806341) (lf 5534689829625983565832) (lf 6778806341) (lf 6778806341)) (node (lf 3187075) (lf 8191237165519779430438) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 1035920280117870632) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500821782594) (lf 981896877409255500) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 13503584177088541540430) (lf 7674728314962298044424) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 15033491552) (lf 8191327250706466537534) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 13221798021) (lf 8855247886883911794712) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 954862082686779444) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510599237781) (lf 1130534357749841932) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162383) (lf 7453160227091591118868) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 810733699665920028) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564863632) (lf 13691027532) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832853149) (lf 1130525563669954602) (lf 14832853149) (lf 14832853149)) (node (lf 3457353) (lf 8781559990880253329434) (lf 3457353) (lf 3457353))) (node (node (lf 204823) (lf 105564391079976) (lf 204823) (lf 204823)) (node (lf 13624729795) (lf 8855473085556978401338) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 8191029983444245594120) (lf 127008828350631) (lf 127008828350631)) (node (lf 10201653272) (lf 8560289140584953397286) (lf 10201653272) (lf 10201653272))) (node (node (lf 1335331) (lf 11543314476) (lf 1335331) (lf 1335331)) (node (lf 121510062301387) (lf 8855419057754612645974) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192074417) (lf 8191291192222633558024) (lf 132507192074417) (lf 132507192074417)) (node (lf 117656804573256) (lf 1044949476047650896) (lf 117656804573256) (lf 117656804573256)))) (node (node (node (lf 756683911430455428) (lf 864774699795087384) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1342130966965354539) (lf 8855419039062914973748) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 135804250415303) (lf 1130500273559961622) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162395) (lf 891820488291549204) (lf 3162395) (lf 3162395))) (node (node (lf 14161240211) (lf 7084387479601361141788) (lf 14161240211) (lf 14161240211)) (node (lf 12148162708) (lf 126458199326806) (lf 12148162708) (lf 12148162708)) (node (lf 69825364451407) (lf 1130522266477199422) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473751) (lf 7969849213937586257956) (lf 3473751) (lf 3473751))) (node (node (lf 84122707067016) (lf 7527136365566029725736) (lf 84122707067016) (lf 84122707067016)) (node (lf 112163408068740) (lf 1008911876761583680) (lf 112163408068740) (lf 112163408068740)) (node (lf 13282128667113555558440) (lf 8191093033839028895752) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 11275395112) (lf 8191210149419573297200) (lf 11275395112) (lf 11275395112))) (node (node (lf 55528894308389) (lf 864785693569187884) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 1080983764853407834) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 7453151215494289850380) (lf 2056419) (lf 2056419)) (lf 1080980467862077524)))) (node (node (node (node (lf 1335431) (lf 131950724382826) (lf 1335431) (lf 1335431)) (node (lf 92370185240710) (lf 981879285223211052) (lf 92370185240710) (lf 92370185240710)) (node (lf 132505178579089) (lf 1130485978969063432) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056411) (lf 7453223273088327909388) (lf 2056411) (lf 2056411))) (node (node (lf 7526974222789667537028) (lf 8855419023669752184856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972287513) (lf 1130534358689366042) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326247) (lf 7453277321781414592534) (lf 3326247) (lf 3326247))) (node (node (lf 117110136316053) (lf 981870487788011548) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126002723126591642) (lf 131956831289446) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179345) (lf 1130534362313244752) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342697) (lf 7453277330577507614758) (lf 3342697) (lf 3342697))) (node (node (lf 1946378253) (lf 8486457129393218813992) (lf 1946378253) (lf 1946378253)) (node (lf 12101532535098593321028) (lf 123152416637000) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 630829) (lf 7231916385199915925512) (lf 630829) (lf 630829)) (node (lf 954862086109429812) (lf 909835989131280446) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 4630618117) (lf 756688306993168408) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 116560312827956) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430134419) (lf 1130485979237498892) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 8560172032700990390284) (lf 3350935) (lf 3350935))) (node (node (lf 5435957261) (lf 756690506419077148) (lf 5435957261) (lf 5435957261)) (node (lf 97318390276241) (lf 14227767368) (lf 97318390276241) (lf 97318390276241)) (node (lf 1558297154224275482) (lf 1130517866820010022) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277113) (lf 7453223280784909303834) (lf 3277113) (lf 3277113))) (node (node (lf 152837887811602) (lf 7895981175048344272936) (lf 152837887811602) (lf 152837887811602)) (node (lf 532529) (lf 918836585679126586) (lf 532529) (lf 532529)) (node (lf 61029942616103) (lf 7453151213295266594824) (lf 61029942616103) (lf 61029942616103)) (node (lf 3383707) (lf 999907980068241446) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 1035920280386322472) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 1080976068272013388) (lf 120410282221763) (lf 120410282221763)) (node (lf 16108085478) (lf 8781532959386884407304) (lf 16108085478) (lf 16108085478)) (node (lf 15436177510) (lf 999907982081507396) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1630343) (lf 112160387203096) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 918833286741590068) (lf 128104984289445) (lf 128104984289445)) (node (lf 990910679573217428) (lf 1130494775867523092) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293455) (lf 7010456383720266088468) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 13691240524) (lf 12550840499) (lf 12550840499)) (node (lf 14832804045) (lf 1130511270421233712) (lf 14832804045) (lf 14832804045)) (node (lf 3244369) (lf 7231871364596804927524) (lf 3244369) (lf 3244369))) (node (node (lf 5972893719) (lf 117659019165736) (lf 5972893719) (lf 5972893719)) (node (lf 15235375299) (lf 1080966173606936634) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 7674539163777948139528) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 954846692946640920) (lf 7969849217236121141290) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301381) (lf 117656200708182) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507124957360) (lf 8560262102494514708488) (lf 132507124957360) (lf 132507124957360)) (node (lf 126452897726536) (lf 1071975471858434136) (lf 126452897726536) (lf 126452897726536)))) (node (node (node (lf 1269899) (lf 1008889885857742872) (lf 1269899) (lf 1269899)) (node (lf 102266125508746) (lf 98963160858676) (lf 102266125508746) (lf 102266125508746)) (node (lf 122609976533143) (lf 1130517865746268182) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293467) (lf 936857584076980244) (lf 3293467) (lf 3293467))) (node (node (lf 46731190542357) (lf 837755299711893532) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362510361) (lf 123159932829786) (lf 4362510361) (lf 4362510361)) (node (lf 12913288357382577635406) (lf 138001998446660) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3440987) (lf 909835987386449956) (lf 3440987) (lf 3440987))) (node (node (lf 118757524668552) (lf 864783494143279144) (lf 118757524668552) (lf 118757524668552)) (node (lf 127008023044291) (lf 1080969471202197568) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145129) (lf 6494001586253917896712) (lf 16175145129) (lf 16175145129)) (node (lf 954855489039663144) (lf 7674755358550294872112) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 88255274414891845003001860) (lf 7896125292435443646508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535523156041) (lf 1080987063388242016) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859763) (lf 8559955859918876213260) (lf 1859763) (lf 1859763)) (lf 1080981567373705302))))) (node (node (node (node (node (lf 286739) (lf 119856096591962) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 954857685714108460) (lf 99517413499013) (lf 99517413499013)) (node (lf 53331750395977) (lf 123153758896224) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800663) (lf 6051225687487578062860) (lf 8523800663) (lf 8523800663))) (node (node (lf 42334217805837) (lf 918817893981454360) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 1080962874132480052) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061472918) (lf 1130493676758532122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293473) (lf 8191291198819703324692) (lf 3293473) (lf 3293473))) (node (node (lf 83418980840614172431630340) (lf 864776897073512476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 171527303921688) (lf 14630764634) (lf 171527303921688) (lf 171527303921688)) (node (lf 1008928926708973726) (lf 138003206422616) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3318163) (lf 7674755351953225105444) (lf 3318163) (lf 3318163))) (node (node (lf 1270046982634954770) (lf 954855485617012776) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1035945575395639430) (lf 105561572851776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076604459) (lf 7674593206973476683784) (lf 61030076604459) (lf 61030076604459)) (node (lf 1035920282600914984) (lf 7969930285327948841008) (lf 1035920282600914984) (lf 1035920282600914984)))) (node (node (node (lf 1335443) (lf 702645109585575960) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 94565114347564) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080987069898653840) (lf 1130500272620437512) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1720444884563640414) (lf 7969741114352389636108) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18120032272) (lf 1080947480969642008) (lf 18120032272) (lf 18120032272)) (node (lf 96768634421388) (lf 112163071557696) (lf 96768634421388) (lf 96768634421388)) (node (lf 15101272279) (lf 138001998184484) (lf 15101272279) (lf 15101272279)) (node (lf 3309867) (lf 7453367393773962166294) (lf 3309867) (lf 3309867))) (node (node (lf 7822122132367603810436) (lf 1035913683048103964) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 174830805057599) (lf 864793387868880954) (lf 174830805057599) (lf 174830805057599)) (node (lf 123709958062288) (lf 5460866824533992112136) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309935) (lf 7453340380972290916390) (lf 3309935) (lf 3309935))) (node (node (lf 121506572230797) (lf 8855401018067335692328) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 126452293746760) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574823) (lf 7231979435594699227144) (lf 69826572574823) (lf 69826572574823)) (node (lf 1105992) (lf 7674755366246876266558) (lf 1105992) (lf 1105992)))) (node (node (node (lf 11074084997) (lf 8043555118842196099096) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 126455917625396) (lf 3288670217) (lf 3288670217)) (node (lf 1531272257522515988) (lf 1130500272888872972) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 7969903243938975268876) (lf 3293449) (lf 3293449))) (node (node (lf 663569) (lf 7822194192156302082076) (lf 663569) (lf 663569)) (node (lf 106114751733905) (lf 868424) (lf 106114751733905) (lf 106114751733905)) (node (lf 9224371956933029675162) (lf 1130500274902138922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211583) (lf 7453277323980437848090) (lf 3211583) (lf 3211583))) (node (node (lf 963857191877664902) (lf 98967321215016) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1581232) (lf 8486484160886587736122) (lf 1581232) (lf 1581232)) (node (lf 135805726957799) (lf 6493929528659879837704) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539327) (lf 8560199068592405823526) (lf 3539327) (lf 3539327))) (node (node (lf 6509797393) (lf 7822230229749414133804) (lf 6509797393) (lf 6509797393)) (node (lf 1679437) (lf 116555346903124) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 1044943974328762376) (lf 62129856913489) (lf 62129856913489)) (node (lf 1138814) (lf 8191327254005001420868) (lf 1138814) (lf 1138814)))) (node (node (node (lf 9740205152083120300036) (lf 10201366552) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1044928033423917192) (lf 8855392017465150701620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12618104422856315822162) (lf 1130514567077117972) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3277077) (lf 7231862348601457147924) (lf 3277077) (lf 3277077))) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 126458065109076) (lf 1482805) (lf 1482805)) (node (lf 53332690034775) (lf 1130525564072607792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424597) (lf 8191102056431446442020) (lf 3424597) (lf 3424597))) (node (node (lf 204809) (lf 11275157544) (lf 204809) (lf 204809)) (node (lf 55530505183301) (lf 8855401031261475225664) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 6272631650169745866760) (lf 57731273498697) (lf 57731273498697)) (node (lf 1035911486239457304) (lf 7969903260431649685546) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 12013854883) (lf 131952938975276) (lf 12013854883) (lf 12013854883)) (node (lf 936861435992506508) (lf 1008926171754922074) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059)) (node (lf 1008918476045942860) (lf 8781587038866296668234) (lf 1008918476045942860) (lf 1008918476045942860))))) (node (node (node (node (lf 1106053) (lf 123154363039840) (lf 1106053) (lf 1106053)) (node (lf 810740302977712260) (lf 8043744281021662281772) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 53331750363153) (lf 131948912394340) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 891797398010150924) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479126669) (lf 8855392002071987912728) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251149) (lf 12482838586) (lf 3020251149) (lf 3020251149)) (node (lf 48934106603593) (lf 1130507970409906202) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260709) (lf 7453178242589612261398) (lf 3260709) (lf 3260709))) (node (node (lf 99516339626131) (lf 981870486714122268) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 131956428636256) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1130517869235929162) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 8781559996377811468324) (lf 3514795) (lf 3514795))) (node (node (lf 6862900449933387776138) (lf 1080956277062434856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 57730333745221) (lf 116555346772040) (lf 57730333745221) (lf 57730333745221)) (node (lf 876621) (lf 8781397851398063046664) (lf 876621) (lf 876621)) (node (lf 94567060275244) (lf 8781623053369664536624) (lf 94567060275244) (lf 94567060275244)))) (node (node (node (lf 1089541) (lf 8855139800492854706200) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 1080958476085968940) (lf 3288670247) (lf 3288670247)) (node (lf 6107619411) (lf 1130514566271811592) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 7674611223571009454092) (lf 3187075) (lf 3187075))) (node (node (lf 1302667) (lf 7084306414808068325404) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622493337) (lf 1130531060825522212) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260721) (lf 936857584211197974) (lf 3260721) (lf 3260721))) (node (node (lf 7822230220957885309060) (lf 1035913683316555804) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105565935583390) (lf 8265006138411358617658) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504007363) (lf 891789701160206344) (lf 15504007363) (lf 15504007363)) (node (lf 3506547) (lf 7453367402570055188518) (lf 3506547) (lf 3506547))) (node (node (lf 120956816408716) (lf 1008898682622050344) (lf 120956816408716) (lf 120956816408716)) (node (lf 58829979623499) (lf 954875277900152908) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 8560145008904202862600) (lf 69826438324303) (lf 69826438324303)) (node (lf 14228185172) (lf 8781560010671462629438) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 864790091213045812) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311307530389) (lf 1130517865075179532) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 8560226075896518934540) (lf 3244301) (lf 3244301))) (node (node (lf 14026940557) (lf 8486276978811053899804) (lf 14026940557) (lf 14026940557)) (node (lf 864788446778294416) (lf 117661435084876) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101305051) (lf 1130514568553513002) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 7674755346455666966554) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 810740298614734888) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 1008908579568877626) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 7453160220494521352200) (lf 135805324288167) (lf 135805324288167)) (node (lf 774702707851493400) (lf 8560226090190170095654) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 1297089471120080912) (lf 810742499382820908) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 42336231399437) (lf 1080980467258097748) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583965233) (lf 8560199052099731406856) (lf 7583965233) (lf 7583965233)) (node (lf 102263910383674) (lf 1044946177512767562) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 92919001391241) (lf 10201579544) (lf 92919001391241) (lf 92919001391241)) (node (lf 58827831877675) (lf 981883681524891700) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311441748167) (lf 1130493676490096662) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227927) (lf 7453250299084138692628) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 10469851164) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 119861129461846) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701911) (lf 138001998397502) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359063) (lf 7453277329477995986980) (lf 3359063) (lf 3359063))) (node (node (lf 119307280507029) (lf 8264979106917989695528) (lf 119307280507029) (lf 119307280507029)) (node (lf 117111747289221) (lf 8855419045659984740416) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454227529) (lf 7453223270889304653832) (lf 62129454227529) (lf 62129454227529)) (node (lf 810733703893778460) (lf 891817191635664944) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 1351717) (lf 837764097147093036) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 1035947768177016922) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7010429357724455305228) (lf 2023651) (lf 2023651)) (node (lf 1008922873824018516) (lf 8560289163674697580624) (lf 1008922873824018516) (lf 1008922873824018516))))) (node (node (node (node (lf 1597573) (lf 131950724382820) (lf 1597573) (lf 1597573)) (node (lf 1324114368224616482) (lf 8265123224305089069100) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 101553901350691461298454544) (lf 131949851967594) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2015448) (lf 6125057699778824273932) (lf 2015448) (lf 2015448))) (node (node (lf 112711552835717) (lf 8265123213309972791320) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 119859250413626) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106505241) (lf 1130522264061280282) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227943) (lf 7969741119849947774998) (lf 3227943) (lf 3227943))) (node (node (lf 117108525703317) (lf 8855392004271011168284) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911211163) (lf 16107044964) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288977) (lf 1130534361910591562) (lf 6510288977) (lf 6510288977)) (node (lf 3539301) (lf 8560054953404329705510) (lf 3539301) (lf 3539301))) (node (node (lf 8043618172539877081226) (lf 918826689671823400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933703852041) (lf 117656200593480) (lf 48933703852041) (lf 48933703852041)) (node (lf 925741) (lf 7674611221371986198536) (lf 925741) (lf 925741)) (node (lf 94567328989228) (lf 7453367415764194721854) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 4630585349) (lf 756688305114120216) (lf 4630585349) (lf 4630585349)) (node (lf 7046766631) (lf 105565196386356) (lf 7046766631) (lf 7046766631)) (node (lf 14295916691) (lf 1130531058946473992) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 7969849200743446724620) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 8043537106642709839900) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 131954281152576) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1794139) (lf 1130507971215212582) (lf 1794139) (lf 1794139)) (node (lf 3178809) (lf 8781559988681230073878) (lf 3178809) (lf 3178809))) (node (node (lf 1252047977019793426) (lf 1080949680932519964) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 4362592305) (lf 864793391492759610) (lf 4362592305) (lf 4362592305)) (node (lf 57731139018789) (lf 6051198663690790535176) (lf 57731139018789) (lf 57731139018789)) (node (lf 3219847) (lf 909835987520667686) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 92366091092008) (lf 12819095707) (lf 12819095707)) (node (lf 12175328513094859710530) (lf 112157300392012) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 16108085478) (lf 7969876220142187741192) (lf 16108085478) (lf 16108085478)) (node (lf 1106020) (lf 8781650082664010203198) (lf 1106020) (lf 1106020)))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 98962757976116) (lf 128104984289447) (lf 128104984289447)) (node (lf 119311307415701) (lf 1130485979774369812) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 7674521155976508391444) (lf 3211535) (lf 3211535))) (node (node (lf 936845489248239752) (lf 8486313007608072929308) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1080969475564830864) (lf 126457528238156) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101305045) (lf 1130531061228175402) (lf 15101305045) (lf 15101305045)) (node (lf 3195211) (lf 8781650062872800903194) (lf 3195211) (lf 3195211))) (node (node (lf 5972893719) (lf 11274879016) (lf 5972893719) (lf 5972893719)) (node (lf 14161600707) (lf 1035930177333149754) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 8559964864919107715080) (lf 135805726941383) (lf 135805726941383)) (node (lf 10201686040) (lf 8781695105466144456742) (lf 10201686040) (lf 10201686040))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 8855446079352376918102) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191877809) (lf 8560226073697495678984) (lf 132507191877809) (lf 132507191877809)) (node (lf 119855827861576) (lf 1071971073811923024) (lf 119855827861576) (lf 119855827861576)))) (node (node (node (lf 756688309476966532) (lf 918817891968155672) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1342130966965346338) (lf 1008905279289163828) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 119311441649815) (lf 1130507970141470742) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195163) (lf 7674728321559367811092) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 7527109337371195686940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 14362165334) (lf 99517749035156) (lf 99517749035156)) (node (lf 12913153249393756520526) (lf 1130525565012131902) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3490135) (lf 891820489365291044) (lf 3490135) (lf 3490135))) (node (node (lf 972861642219094152) (lf 7822284270745919422504) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 116561454579844) (lf 8855446067257749012544) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175145191) (lf 8560027915313891016712) (lf 16175145191) (lf 16175145191)) (node (lf 837761898727817256) (lf 7453367408067613327408) (lf 837761898727817256) (lf 837761898727817256))) (node (node (lf 55528894341157) (lf 864785694911365164) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 119855224012890) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 7674512144379207122956) (lf 2056403) (lf 2056403)) (lf 981902375571374166)))) (node (node (node (node (lf 1597575) (lf 6198808653873847435288) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 1008900881242652716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 132506252353681) (lf 1130488177992351752) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056379) (lf 7231871351402665394188) (lf 2056379) (lf 2056379))) (node (node (lf 7527046280383705464964) (lf 981868290106933272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 12483117114) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287234073) (lf 1130494776941264932) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162411) (lf 7969786155846221561878) (lf 3162411) (lf 3162411))) (node (node (lf 99516339626117) (lf 981870489130188828) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 15436071014) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1130534362850115672) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162479) (lf 7969786164642314584102) (lf 3162479) (lf 3162479))) (node (node (lf 15944730714125) (lf 954855488435683368) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039078920) (lf 123153758814280) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 891809492369801224) (lf 1957999) (lf 1957999)) (node (lf 963869285364187188) (lf 936857586895552574) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 2483200005) (lf 6641602569237720039448) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 117659824472116) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698569923) (lf 1130488178260787212) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 8781532961585907662860) (lf 3178761) (lf 3178761))) (node (node (lf 139273) (lf 756690507761254428) (lf 139273) (lf 139273)) (node (lf 132503030833321) (lf 14362001480) (lf 132503030833321) (lf 132503030833321)) (node (lf 1558295504352788506) (lf 1130522264866586662) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309881) (lf 891803996019539994) (lf 3309881) (lf 3309881))) (node (node (lf 118208171548823) (lf 8264916056523206393896) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953567408) (lf 8043744288718243676218) (lf 12953567408) (lf 12953567408)) (node (lf 13208400242012188368994) (lf 7674512142180183867400) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3408255) (lf 1044943976342028326) (lf 3408255) (lf 3408255))) (node (node (lf 14966841503) (lf 8855473075661373751336) (lf 14966841503) (lf 14966841503)) (node (lf 981896882577490058) (lf 112158642618444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958118) (lf 909835985507401736) (lf 1958118) (lf 1958118)) (node (lf 1106026) (lf 1044943978355294276) (lf 1106026) (lf 1106026)))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 8486421107193269551156) (lf 128104447385737) (lf 128104447385737)) (node (lf 972894631594852500) (lf 1130496974890811412) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326223) (lf 7231817312605183361044) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 117661971955796) (lf 12148170915) (lf 12148170915)) (node (lf 14832803997) (lf 138001998282800) (lf 14832803997) (lf 14832803997)) (node (lf 3293521) (lf 891803996690628644) (lf 3293521) (lf 3293521))) (node (node (lf 1677893641) (lf 119858042454056) (lf 1677893641) (lf 1677893641)) (node (lf 8338874188302428700867) (lf 105560230395968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 7969687068957837836296) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 963853892201398296) (lf 7453367404769078444074) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 11476967587) (lf 123156845821996) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 1080981565830152278) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124760752) (lf 8560289124092278980616) (lf 132507124760752) (lf 132507124760752)) (node (lf 131950455947336) (lf 1044957172629045342) (lf 131950455947336) (lf 131950455947336)))) (node (node (node (lf 1400971) (lf 83569595187224) (lf 1400971) (lf 1400971)) (node (lf 837764100167843978) (lf 1080962874132430900) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9076798002144061571270) (lf 1130522263792844822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178785) (lf 972886381096009748) (lf 3178785) (lf 3178785))) (node (node (lf 46732801155093) (lf 8855274910680699322396) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557105689) (lf 14630551642) (lf 3557105689) (lf 3557105689)) (node (lf 123710025195679) (lf 1130514570298343492) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490139) (lf 936857585150722084) (lf 3490139) (lf 3490139))) (node (node (lf 1269787) (lf 864783494545932328) (lf 1269787) (lf 1269787)) (node (lf 117661100425350) (lf 105561572802624) (lf 117661100425350) (lf 117661100425350)) (node (lf 131957033582760) (lf 7010510420318724866056) (lf 131957033582760) (lf 131957033582760)) (node (lf 963862688294420520) (lf 7969903263730184568880) (lf 963862688294420520) (lf 963862688294420520))) (node (node (lf 99517145063587) (lf 918828888695078956) (lf 99517145063587) (lf 99517145063587)) (node (lf 53331750412365) (lf 1035951066711900256) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 8781316788803793485836) (lf 1728691) (lf 1728691)) (lf 117656804900950))))))
set_option maxRecDepth 524288 in
private def p34579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c89ec6550e6a192a89dc07b0086026a46bc8cf11ae07dc49351398c3e2d5c2d18b52a1a3016431090d1226f188402180450361197e1fb8d028c7b029c31e865ea26b1964053513383aa0a02898c1db042d42d603d861d216944be0a58072a2571874895512d804e0a02895c47d0a1944a630e83f7224f338481f8cdea14b01f48525125a07e3422891cc91207e324a890c063000204ca88fc04720210ade15b80a6a23b011c03a511b81120acc32687370d5544660228070a22f02040595115a21e029a885d10b014d444e398866ea2232e245c285ab17052606062833d214525fe4bf89830b462602887c66f221b1cc432c510b8cb640c40994c37848e092461b42b78cba0adc31dc63b0d6144262c38c7aa20f1cd4335510580f606640cd809b0096316a881c035017e44060a990ff80c64276053909d0c7d1b6630f86d8a1c71c9433d46d9868e0cb2319c61f21fd18be30f86d90c6601ec31790ef21c60a8487fc1e50501438e877805b0c6601ec36c861f0c3a0a6466c90e3065a0ccc15d81bf036e08746918c9d00560f1468b84b90b0a26aa020c1d907be0f5c6808d1700820d2c00650fd866a0732871c62f21de016c658863321c6089412090cf187143be3178cb1198a08a487750fba0720aca877ccc50c3e43bc67590fb06661b64319829919b206fc6919093014e196431bc6370d2e429a87dc6d90c6643bc67590e30c3e02fc61c805700860cb415d8074a1df18bc36c828305520a8487d80c521dd43ee30f863300f60a0400e90e3212602cc0df8d22a1df187c87d462f8c661b64141861f053a33ac87781bf1a46424c062862f198a08bc87dd0a321570cd4196462fa1de18cc36c829d19d606fc6919093018a029c32a862f0d5202c414181dd21560acc87cc225043942ae31986d9053a42aa85ed0bd0d2543de02b8072a1eb094403a50f3867a0aca878c7350d2543be31986d9053a43b630f907ea1d3015c03846338c6602bc858463398aa1b6487480b90c660a9485881bf037606dc6918c85193a0674877814b02a6053487650efa1264322876cc6b1872014482150eb8e6e19da319cc550db243a405c82830c3e187414b828119620054013802b03ca00ec66290c7193a0674044864b0c5e19d4319832f037e06ec1e28d23190a345c06f84b9031118ce8638cb10db243a414185f9066a0aec179822918aa00ec05c8621193a06bc0ce808911561934176863318d61a04092814b039943a630f82a3054e439603f90e4a1cf0a9c872c1df0501438e36c861f015a0cbc1608346a1c3187481f8d0ca1bf029c33b87370cad1b6685880ad015e06fc0dd81b71a46321464e909302aa425c06f90c9017202fc0638c5518723474021809f078e0f5c1ef8d171a0212e41a58189076a19ec39286d8a1bb19fc0e750db867a031486b50d9845e0cf410a81cd0d261cd433f50d7839a435605390d3a13a19fa868c1ad02da01ca867c04300e9433630f861d219701f40c95097a12e067403d8c54a193037c05386550cae196431786330c6e19fc33b866f039e06242738134a18f06dc83c50c5842a430e33887250d3143060998063217f19ac85ec7350c7d198e39b8662a177029c32a862f0d6e0c1285cc61f216f01fc13e50b587ae0f0a859c63b0d3542c630f8332a15f1a6c856c0a70c761972855c33d19d5429630f861d2149084e30f827c8417082c00a8212a15301f485250a783b60852852c0ed032d428e15990a1814e427e354909d8e6a195284dc61d01920acc354862f0caa029c1f79090a13309741a350978332066c0ce8c6b18aa4256025809aa12718741fa90919a1a40fc68b508f8c3e02c4199508d8c3e422e0568332a113016c843c1dd0439420602b9080a10b015c03b50838bda1852840c61f00ea02b4068907f868e0cba83ec049200d41ee0658074a0f3187c30e907780fa065a83ac4dd08b541ce2518616a0e3079c0f48600a0df15ec30a506d8592178a835c60908cd41a60f1802ca0cf1b9c22350658c1a12ac30b5063822a418616e82f4894b146437287390e15045e21884a509be045c22e505f823a0bd282ec42d088d416e26986229faf169c7eb46e78e661b9a82cc2f500a2083282bc57720ab182c30a46f98dc61cf437c50538aee184a828c467209f1b8c377c73d0ddd413616680b28a67009c0148532a097123c824c42b088907860f081df0639411e18e904580fe077c13d40f788fa11e407b504380ae034412d8070a083015c12f8076a07f02041aa83c4a07b370c8198dc0a0770494013820ea0731a4c81bc7350d510c7630f831ca06b06f423e85068d8b1cd43625033872a371a812c05d204940c63928670a05f0b7417941e383c2078c300502d80ba0dfa815c081078940a63068504a04f017430990258c1618341c3502381d61102810c4d907d1407e3058618a03b0fbc20a501b81ca049a80cc4d907d9405e2bf90158c16185a809c05701a2096c03a501180ae097c03a500f8e6a1b6a243c10b040200b21dfc081077d120624385f10901403621480ad0a11402e61784b918693ffe040834f1ffd402602e834d0701401e02b900581a601d2801c0570701400602b80d300e53ffe1e983be9ffb13843114ffb89b2188a7fcc5591fe51cee39e873a81eb03d40c84ff7886a10dc0164ff58b4a029a7f9c1e50445) (ReplayFast.packedGroup 6 0x1954141873504261aa463982b904de17048e48b36a43f31f44258c84875b4294057861d0052036407383c5001a315c63d83ad0342022a3dfd0a50372320490d80bf014e195439a867f0c7e068c62b803302be018c112822b18de1efc8e5521da3f630f290dc61d07ea486663d9217a07e31e290ac199032943f61fa80a68f7f06648528c6f21fa1efa909c1db0cb61a64053821b0a7616b42df90931a45484606f830f241f061c8ef920da22619e2905d1ad1665482638386a6a40f17542dc50e58c3e328c8728cc6a40b1b2436687310e0e1a5c32e821b2407029c29d83f90b7e424a8ffd1ff193947ae0ef91eaa40301640de8473028547fe1878cd8a3fb083c0ef82a2a3f701ec30f829904f947e68b18cc523ef17542dd51f58646061c36687070cf944f689e80a6a3e7195c053500f814e105c8078654a3e3037406d8c89214a31c28f7ccc7061e336a8f6c07f0c6547ae30f807f052e09fa8f4d16b039931fe8c88c7ea37317d42f691b8a3cf0c3c0c351e3816e478a8f2c0ad059d478e044806523c345a432751df81be04ca8eec30f04e146868d080a6832701f4310861d0c3e0b3c05680cd0326476e83c80e70365470e03e86210c3a187c0098051009a470a8ecc0bf039a04cc8ebd1130d05475639286a4a3a7015c02280d100e9474635387070ca5473e64391cd819a0a7416751cb80f6033414e91468c7b18f437051c9a14a06e42dd8c810c4a32128e2c0130086470e0d98194a3431c9432d519182ae05a460e4c7f98fe054c6195119815a02c488c47478e8e46b44fa8c97863e0d0a425c5d70b751d1e30f8747153d1efe31080ad238a0b3a3a3d1a10f7e212c11285f90bda187c2fb874714920bcc17a805122fe421c8c88c89191a08d460f8333208605cc0b681bf192e120c6368c9908ca2bda3a3c84b05b60c4436186d10e8e470c17f886aa3872c8c2f68617095612cc57b91b3161946868e191a0a38b0a740d946fb8e721bea8e1c84b0c3e0cd4196861d0bda0c045918b0310d6185c25584b315ee14142798cf6a34b1974053519f991e429463b4a138dee1c3c3a246e58e721b92425c9670f2f187430f91a50d82212c3cb8a13233e336c8e181b919ee4714664828100560f1467883f5130147168e28cfb0b7e14ec8a18cb7238f156467751c587f226028e1d19f19b61e5c310861d0c3e065c0c9801b0052039c0d991bf19f626041fb91c1878a33c28dfc0b30b7616fc06785790bc546f630f8280a3770a04664519fa33e46b619a861f0e7a2a7a8cfc34113e940de34f9037056527d630f919e93db187c4f68a31064227d28cfc73d1665284e360884b0682284a3cbc07f00f60a8c3cb4a138d8232344258c8f0c3e46d4425873d191d212e36091ad231a3232360c6c1233646948cf86c10c3a187c196833305760b240dd81bf143642e45178c6d1932322c0aa84f309d646ec4258a1314420954254817aa37732248a1853b0b4e16e4877519f8d82187c51882bb06591cf6591832115691b061a18ab5236e1b041908b228d8317b48db919f0c3a2c0c2fc85ed05e6329452482ed05d20bf4188886b0d82185c258873d09162ba4371905ca37316ec2af51a5a34a46de30f8a9ea36b0cdc59951ad8c3e06dc83f51a5a34a466c59182832172322c14691aca367181c277862aa35b0a0c8d290b91916187c64391ad236306ec19951ad8c3e0ccc636861d037e32640aa8b0309e613d409d86710e4a196c34c80a7214e02fc6448251183d46968d28c8f214a31dc1418213199246b465b90a70d361c1c339861d16062c8c8d89079037233dc2798155027546c68d28c8f214a31dc1418213199246b465b90a70d361c1c33980d901ce318c8d7c151026546b68d68cdb06820cf455a51ad8bf2093c65282f3149207dc58a51ab99e20fdc67d421380fa084a8d4c1b70665469e0ea827ea34b0c7c8d250b7a16e322a8d2cb23064246828d1c393006e019a8d0c3431569467e12e8614a14b06d485241a380fa187430f81a2a33b01f430e861f006200cc6248c630347039c0d18194a33706dc858519987be027a8cbc5d30b75465664585871925464e1178cbaa32308bc644518fa016307a8c6c2a90db1462e2fa85ed0b7e16ec2bc8560a313187c1965187808a42128c2c3f522c1460e11e8c9ea303032c89d517f81ce431a84ac0ad015e425262ccc591876066c61f4c598342067462c4c5b98b60534637517d8cb61a6405385b1043545b639a869ea2ab45b48aa8c44a083011c820517b87ee0fcc02b83d7189a010c83d51798c3a333c81f8ccca2ef18741e183d7078e45d6018808aa2e71cc434b5171829e04ca8b7c227046230828b6c291050e32828b5c68322d31cc432151678c3a30bc81f8c2ca2a308c48a85111a222187c30e813508c60cb419a81d30a1e141466084e709de32e45fb903f22cb161c65d51638c3a0fdc8b0ccbb22bf40fc65c515d814e443c09e511181b2037c888515b8d520ae28acc53d1a15455e1a783eca223431c64443d78c3a020481f83c318960f5c6824b81970244442d38b86a2ab0a14620515396462c842d38b1aa2a300cc031464d8e6e1932850d0a10569453e30e9122a29b40fc648514b9a0a44ac68c5149819e451e026809aa28b434489d514383b644c4139869522831cdc350510da21a1a5a89fc19d014e)) (q (ReplayFast.packedGroup 6 0x143c28243d9866a054c05f83ad07b216b464491df0ce21c9432d89f1014d47e601a824100c54586018920e93e318742fa85ed22c646146628cc10b7e06fc65b9233067646b41d88cb5197647e481f85608b5b054c05f83ad015a02bc310861d22c248542d68c8d0e8e27c464391eb2182089411c82d7193617642ea8c9d244246524f8c153017e08ac86045ada42a45840a980bf23be19ac33887350e4a18fc32d86990b5a311c4f880310456018a90ac153017e467611890c08b5b054c8ef86710e4a19ac39a864b22c202fc8ce85ad2181484e29d85be8b5b02fc056822504560b3c14185ad015e187c0ea800305023114907c19d011116b632d80a70d32187430f821b0a7616fc8e785ad22fa2fdc5ad81831269473e66c91eb196146760a991df0ce21c9435286990cb602fc05681db014e430410d82250a760b3c2df828304e609c490985ad061e06fc67d516182a602fc056916123be19c4392865b0d321a948f88225046208ac11c89f123f60b3c16b91cd0506328465781db0baa09cc053821b0b5a32c24f8d0e503b6029c10d91290a7616fc67543d9866a27c431083ad035e054c8b091df23e208ac11882250cde1cc433c80df03320f640c48187097246748728ce704da06fc8f7519da3f647346568ca1037e4844652516182a602fc86083ad044a08c4115919c87b3054c1d6861d07b21c9433891df22450f6631083ad035e06640a980bf0c8a0f640318225046208ac8ce916101be483a8ced1cf19190f6631083ad035e02bc30e8037233a40fc1e183d919f9467601a8ca923e20894118919ca3e3054c05f90c0a2c318841d681af00c60894118822b22c232a48ced1cd19c14586057861d0c3e40fc1e18ca70132473413e86d923dd27c61d6819902a602fc30e8c8901be477c338866f0e4a1cc432d8679031227c48b0515f806e01924f8c4b9198206fc65b91ad0762029a1d6c0af0c3a187c0db81b9075a46744f880bf196e330491b915f1966084c1408283004e06540cc91f1067648cc65a922f23f61c946218651011147c60a99237017e07348ec868523e21c9462e86510346022462149f1836e02bc30e91ed242a490c1fa83f907e2424c8bc85bf0b761efc2ac8d0b19de341468185d707860f5c85a83d3068a0a8c66f8cfd06760a1c1c989f0a48746740ac80bf233a02bc30e861f2486065406c910aa48b196c05352438332485405f80a7233a187432a86590cb61cd439887250cfe19bc09d922f039e13bc5835215a33a06e40db8cf7017e490c05386550cb21cd4398867f0cde0ce490a524383721874920d23d247f4494689523d87ee3424691923b8ab216fa91cc5871a25457e1d69237230a46740a980bf02fe1d1c05386550e6a18fc8af8cbb0b0e33142df85bb19721524661806300ca092c1cc8cb50bae32f291bc0310066310c0d18c5ca46b00dc1c98064a2bf0eb430e915ea30b18748c252318b8217742ac8cdf19de0304914c33b0571489e30e8ca9207e329a911c5590f7e329c1228d0aa33b0eb40bf8747214a31c48f68c73242e31ec2c3919d1909485e30e9216a3930ce4193519d8b7e156463c4cab8a2a105a3dfc54b0b7d0eb60bf8747037206dc85280af0c3a187c6558c77190202fc90d919d0f7e029c61e86550cae196401887350e6e1cc432586310d2e44cc1158c6f23d631cc0ed83ad0436065429d81990b7e0224642826f0c4a2a8a899c0af0c3e429c10a913318e5467685281b7195602fc0bf8747068a31d411891c8995702fc65581b702fe1d1c0dc9157046208ac66d8ce721ca484c39286710d0a48bc8ce515782a6430689087070d3608540038003218132ae0dc80af0c3e32ac05f915702a64484383869b214e0854901d13319a9448632386732241455e65591570e4a196c34c9203043148161fc9092a2af48bc8ab510da21a08628abc6850ce232ac8ab919da46648528abc1b7037202bc30e861f233a33dc05f815300c618fc32186450e6a1cc4392866b0d0648bc099813b160e03642779228995705fc3a381b7044a08ac11c9205195632949118cf89957489c0568225240a0b5c1158239017e05fc3a381b91956484c3929233246a455c91891cd195948d60dc922f1a46175469052338c3a187c5838321152d455e112822b047202fc0bf8747037202b490282d71956484c39280af0c4218742c392311a2634841e183c50bb2455a918c61d0c4a2c1c917c6850ce202bc30e861f02a604cc09d80d909ce48a60ca8199039d32ae3108cab23d633549198cd6995718846568caf0baa176465892311955489e0568225240a0b5c1158239017e06e455c9227245248bc6568caf0c4a17546585205845608e405f81b9015e187c19a9227245248bc6508cad04260a0416181d50b7648146588625064d48be0dc862123d6335466b922f246717542ec8cd919a248c629286250a2a2c42917d1eb0b7633641fc8625014e0c9c32d922d8e4a1b2a915c29d0bb20b4a914c17f0e8e06e490987250ce21a1490ac0af0c3a187c0a99214a44f05fc3a381b9036e02bc30e861f194a02fc0a991eb1992484c39286710d0a485609981cd01b24852912c51521a7029c86981d2a44747ac66480ad015e188430e82d7239a17542ec8cfb0b0e33c4910c3c322ae0f128e4d0a5036e31dc19d81b91902486c30f80a72146) (ReplayFast.packedGroup 6 0x187c27e8cc519f6348c84980a70caa1cd431f8b8119b20a040ef8cb102ce47c25c0c3ad193a424c05386570e6e1a8433b80ad0c3a0c3c0ed82710506425c0c584b9212113f605f83d9037644cc1d6861d09fa330467b8c9917023354187914d07ee48fa8a6cb8119aa076c30e80a70cae1cdc35082770b0e48fa5c0c0b1015e187430f8281005607540ef83c5195a344c11583f7190614ec1c08d0889fb02fc1ec81bb0c3a45341a2916122ee487427e8cb7197632d43128b80a1cb0cec5b844fda4ba13f4118822b21c949760dd8345015e187430f81d503ae46ec14090e50c4a333c5c0c33b09722dc227ec3f9014e196c39287050caa1cd435481bb068a320c5c0853b07f202c4057861f19e233bc6648cdb09720a0413e802b05060e1c15a84630b4e13f25c0c62517020cec90f923297030fe430e8b711702487e25c8ce0a2ef0f640dd834507f20eb4057861f1912323c6468c8b04620cec14081d5170145861ec81bb229a0d141fc83ad22ee32246478c8d03b608c419d8b80a29b0fe405f83ad0c3a45843a38c89243e45348ca521f875a02c4057861f050247ac01581d5190e08ac641853b070232428b0c3f9017e029c8bb921d0cb61c9438286550e6a18fc32583d903760eb4057861f243e497c312925d0972333c13e91fb05064584626525f815e187c664827d23f60a0c8b08c48a4bb02fc05680b10bea17b427e84f908c6143c28a925d199a33441c284290bb2157a92ec3ad0c4218748fd91eb035e247c0e2819d23e2310290fc6210c3a32dc65d8cb30c4a12e48fd81af1886067448f521d815e187490dc61f074a0f140159219850245e28bbc3f9017e029c32b87370dae1a8432a87350c960f640dd80af0c3a486481f921b07f642d4625819d22ed486e89983d90c421494057861d03760fe405386570e6e1a8436b865b0e4a1b2c90c903f0caa1cd4325861f19de18941878325169e072428a9176a4330fe490b8cb7237633c425c85872431485e30f8625061e160c5ad4c6d8b0e2d221ecd13307b202bc30f8c711902487c90d8c6d18e60a0401581df18de08ac90b8c83018202dc90e8c74a42f02c429d838118f1320e857821698db0f648998c81243631c490f8c6d190a16fc2dd853b1906085c34d87070cba029c06080c318ea175c63e4c83846208e463a91f7190531b61ec8c712266320490d921f075a31b490b8c7b0972161c05f80a70cae1cdc35086d7243309cc2ce83b8a2670f641d6861f037e06f463b8c6d18e244cc118822b047231d46378c8323d631cc18791f7190a486455185ab153d48661ec81bd18e244cc1188c750472320c8fb83ad18da06fc63b822b18de47ac639830f243e02fc90c8c850c3a17d42f6861f04ee2d4c35085630e6e40fc32b8c7b07ee029a90cc1bd07b231c4899823118ea08e464191f7190a08ac63791eb18e618742c39218a2670f640de81bf18ee0ce4899525b87de029a90fc0af0c3e07540ed828118e544ce1ec81bd037e31dc1d68c6d18e202fc057861d0c3e44cc34d86930d2e1c1c39a87310cba1aa436480a706460c3c639828104fa00ac14183c5056631ec63a83f707de487a92cc28304f940e62df85bb0a76170481c8218a4af161c6644b818182029c32a86590e6a1cc435486970572085c2e085a10a762e0292ac5bf0b7614ec2e08217207340e415c52538e721cae39585eaa4a3187c4b5924b8642254a923c28304e144462ec82d692df187455643d9875a02bc310861d0c3e02fc0a983d9037e16b46448cc1230a491c196896f198a492c15d911119660a048fd91eb0056310c0d78c9f078a06741208cbb097222da888c0a70caa196439a87310cfe19bc888524ba30a43240cc819b033a317484a8c4292df330405786210c3e16ec2ea82c30bae0b24661827d197a14941268cb30a2a24fc4b7826f135d491e36c83d8a3e308ac8a7c03500c516b611a91f087b30f640a980bf075a491c90a85ad191e336c06f91df23b219ac0cc819d0e6a45d4624863f00ca472c01a8ca48b5b491c90a83d902a602fc057861f218208941158239249609f48a780df23be47643378199033a1cc42d686c9068a0c8c1878c45239632828a7c3ad015e187c13e80ad0e8e323464d8c8b05a617548a7524ba48e054c05f90c1045648541ec83ad0c42492c3a38c8d190e47ac14e8c8b035e16b416185bb229f32742c3914ea497054c05f90c10456187406f91df23b219c433781990e4a1cc42d6865b0d920d1416180a7064616ec1878183239e2c0c2d28b04a48f04c41d681c107b2054c05f8c89196e037c8ef924723b219bc621819903361cc462e86c9212a492c659924f861e0c8a926c5bf0aee16ea925c28323f60a6c65a8c9f249308f401a82b300c645a43565247875a32241ec8153017e02bc30f819d039a490c342830f0e4a32cc328827d050600c4044524381be483c0c3522fa13a01a28ddc0af0c3e07540ed91baa2eb04c41d681c10c3a48bc679917519da0e446778cf508e21474282522f872e48bc677847119e945d61d68c8f01be054c05f80ad248604d433587350c9619fc92381cf0a1e108c1e383df22ea3122923c0ad015e066c0ce8c631892012c1ef809ca48702c4231922119dd48be058838d19de33b4910c34d06fd483e30e86790cee1cc439b866f0d0204d44f8c1cf08c6))) (q (q (ReplayFast.packedGroup 6 0x30dc30e81bb24da0c3c0538b890caa195c39a87370db619dc350914d030e0004003827104ee0a0c5a88d091a4640fc91c4b5187b2029c32e87070e4e196c39286cb0caa1cd431f84fd015a187c25c90910c4a0c9419a82cf05aa08945b785c100ce16d42b38b50a48318749379205248149be2dd923b0bae34241f88d04971306641ec91ed186e06ec936830f0c3a029c32a86570cb61cd439b87250db61a84365914d171234246918c69a07e066c0ce8d1318d231442c39095050609d25c4d26d061e12e45c490918c3a42428a6c4fd07b216ec3df923b0b82175c6848d0b229a3412936c61d19de33dc81f84b919e130de8bc84b919a927c661b815313e2478a935c15321560732934c241220547e661e8167239647e46375267815a02bc310861d0136028400b804f078a0f92913c27104ea07646588587244d499612b85daa4bf189428a84f8a48f31cc61e8c6f212a490e0ec9246a3c7054c09a4b6f844a093c12b8b6f195d47661ec91ed075a471e3a3919519390eee2c383baa3330eb41ec91ed191606f4620cc4118e5247e30e86250972247a8a7c1532485426e1e28ccea0b3145480744fd89fa416436c8cdaa0b30f6427e9059225233ac91d8cdea0b30f648f684fd198e0eb4646830f0c3a029c32b87370cee1a8436b8cdf207e33847fa923b19d6161c1dbc2750b3a0eda7fac30f0012002c0c683b304ed31060a991de9713189419c832492ff0a14159496da07e344a462c28904e516a62c391c089fb0cf427e83d90b761b641a288c512da47b41d6861d0c3e25fc2d48c9d19b247fc4f58b2d16660a8c12390a321360ec468e90b51a2d25fe67d85a98b4a091c85145a58b4a16a45c3496d8b760f648f682af055a25b467d8cc90b9225fc1428cf904a632924b6c2af13ea0ab415782830b760f648f683ad015a187430f8b89165a2cdc4b685a3193a336484b8285050e32c462a82531a4a17440b38d1d21b642d41d88d1697130ab415785bb075a0f648f691ff04de3fd42e4897f0caa335c1298735194218fc5b7c167229d23161ec84fd0b761b641a291ed075a187430f88c5067a2e245b78b35170a09bc66c8c8b199218940c2818319aa06f463989f782a64762462c3d923da13f42dd86d9068a0eb419e861f056e2e2459a8b850b5e47fc67d44fd87b247b405888c509fa1b642ee834513ee4164150465f8cbe34324fbc16713ed30de67b81bd18ed27de2e083ad07b247b43109105186e31040de8083006206bc8cc828713ee323c63b9175033a478a4fbc61f067627ac4f682b713ee16bc64e5199875a06f41ec91ed19163324639819d0676037c8ec5105806a08f403186430e621ab415a9229050a3322620c3d923da0eb40568c37037a46646378ca5190e31048828ca1061e490a8ccc3d9016241660ee8253043930de656825320b113f646283d90b7e1efc2ac85e3238e0a0c92f828702ce30dc0df8d2109fa31448cc90b50c7e344c39a923d24c319540534c3787b21efc02f8c37238e497c143828307b21efc2f185bf0ab249848cc8d0aa4c30f643df85bf0c861cc43569230a33302b4057923500c633f401791991895497e1ec92038b7e15648f68ccca38f0f642df855923da33341ec85bf0ab223141d69203037e471c648520387b216fc2ac8d08a38f0f643df85e323da480c15190b50b7e15642e0861d0c3e0d148e3833b061e0adc5968b330762340a901d18d068a471c19d89d2a38f0f64849d1c70b7d27ae19d830f13d523161ec91ed075a188430e920307e20fe41fa9123212645e42df87bf0ab2178c6818d0b216a3ffc1eb81af054633f40ce828707262312901c5c1048e44ca82cc5f903ba41641055185814e428432a87350d5248a46648285194944ce05386550e6a1aa484fc33d057113f602f8c3687b30eb405786210c3e44cc1ec81bb09fa16ec2e0909f191232dc6609185017e029c32a87350d52480c1a28cb5067648a415b824b0506330c13e85d31966149465e830f0a2a2cba901d09f017e44cc6609185014e195439a86db09fa16ec2e091f70bae330c65e914d8a2a0e6420b509f89fa16fc29d9133015e187c8a6909f017e4984901926319ce0cec92a81d503b6497a931c5bb0b7e18742fa85ed23ee175c2b08d19207e0fbc6895261a13e13f489982310472339c8fb8d20a407029c32c87310d2e02bc30f8c832262480a92fc28119a9427e27e85bf0a760eb4057861f24be427c05f912324320a0490ec1d519054866645917783b6320a891c61d07ea448a84fd25f229a13f42df853b0b7602bc30e85f50bda187c05f909f0aca158481f917703aa076c140917907ea443688680a6a2ef1704641821707e20fd43498d0f0e6a175c354922919c1427e05f925f229a13f42df853b0b76427c0eb8c8307e248648fb85d71a35427e05f925f229a13f42dd85c1226645dc90c921d014e0cec84f82b8a43316fc057861f07ea33a419d925503aa076c90c525fa29a08c41158239243b0eb427e921d24bb32348fb8c9aa43b13f42df913322ee33a6674854919bd45de2dd85bf0c4218742fa85ed0c3e47dc2eb8561195e149468d903f23d6145468a8cd7097245861878b44a29b13f42df853b07b206ec89991bb19ee02fc5c08c83046208e466d91f719f12e0630e83f519e240fc67744fd817e0f640dd9133015e) (ReplayFast.packedGroup 6 0x16ec015801f002e0d3c2e080b307da02d404880cd237e08346538c7919be054c8825241a482426a921c4b91882010430f8059248616ec2eb9199241e333c670926b01661e3603d8c4d05460a1c3c6526b99c2333c18f861f019e0d14934cc4d0546491e14389eaa41f1874040920f0785466630f807f04fa0a0405981df2331490e02c831f0082188430e909b04da4904040903f07860f1405985bb0b7e00ac00b834f016a17041f68091019a178c8df854b041a341465c8cdf07e208c48c252418972343c06183f1014e196439886970b7e14ec681923b0a9232ec68a914f847244c284dc4b9213645d48bc509b8c3e333c03f8633050207540ef914e9883426c020861f23b2187c1878c4119aa488e00e80190501426e84d80410c3a16ec911808107860f1420e9239803e02ca84dd223010218741e18621078a0d3c1f6801f207e426c02080b3244f0334936918d19bd488e84d91f98972488a84dc4b90c3a187c18791f9003a006400f8281213547661998cf69883010430f830f19aa01fc319827d22ea0a046608d1303aa077c656822b1882476468c4c4181860fbc62052238082187c90fc33319e1483e20e80b2a3f312e4020861f061e30dc03f863304fa0a040ea81df22ea453c8ecc5bb0166175c8ccc0cf054d45d630f807f050200ac30e83c4a29f343c65d8ca901860fc41158c418b7e2e2629d8c82967b17d42f6807f0c6616ec2df85d30ac11efe32c8583a2d2019a27ec5bb2476337c2eb8d0487b333546228cd1097242d466743ad8bae311c67390b5243d010605f83d9075a18740208c91207e48ec8ec43a7990a33ec06f830f03190106020861d171206fc0de87bf09fa0e9c81f8583188219dc39b8657167a029a620c1890316037c1878c768b070f648f68b6f0b06029a27ec7bf171206f40df80410c3a310427e8c69207e27c48d580df061e063433c873102a6320633791de98d3343432f83f3033a0f5a27ec19918821efc5c481bf037a010427e80ad0c3a029c32a86570e6a1cdc31f86770d421b5c6408c69207e442406f818d061e33c48ba815307760014032510998ee31ec7fa83ba98d333bc1878c6898831efc1ec8b89037a47b45b78c408f7f0f645c481bf037a47b491d8ccd074e33bc18787be97132e241ec84fd248201048f6861d014e195c39b86770dae44240dd862f229e062400480df18f231cc81f920ea29f029c32b87370dae010427e861d229e466481f91f90012037c907c3bb18f547e68cc84fd229e187481f8199014e1964398866f0cae1cdc36b86550e6a18fc02084fd033a47e48f18463241e0eec62691cb24d232a2907c0b106920dfa8ccc19909fa31e40ce8c4b239649a4653514f83320f648f68c73033a31148e592691941442632d87250e0a195c39b86d70d4219dc056861d2212062c0c48009229a0c3c6778cfb207e0eec678514d8cb61c9438286570e6e1b5c664917919aa33641da8625078e13e4287851508463342884c0ad015e18740cc8c5719024424677903f033606746788c631892161c02583b9078e0272884c61d0c3e0c3c6348b4d169240fc84bc6252471320667d9097061e0a0c0c6800704e1315e30e8cc919aa336431284f903920d0c5b84b8987b213f4920863d22990ede18785871fea0eda5a8cc81097231ea0c2cd2309724242020c3d90c3a2d440df81bd0082061431a83a7207e48ec59ed1ab061e453c4f8cc8507ee31ea1d3c1bd037e0f648f68c79074e037c0a9920e8c6b47b4666923b16dd06160208b51037a06fc1ec91ed0c3a029c32b87370cee1a841d3903f2476160c0c28187000e037c13b9109190906165a880410b061964398866f0caa1cd433f81bf09ca18740c2830f13e1160e32c87310cde46621d3cc79199a33bc06f91e680832d440de81830b061efc1ec91ed16de06040c1819909fa02b4058819b033a01041f983f707ae31ec6338c4d1a06472c84a8ca9050600d40ec82710d461cc431a866f001a478c1a4846306fd01060ce81810306187c848909718aa0fbc1d883a705060a7468e8b3d04ea32c402086a30e6218d25b7d17907ee33623dfc19909fa0f648f685bf0b761efc91d85d71a1631e46668d05073206740a98c6918961a8c8e5873124462dba2c1cb51037a2e2405386550cae196439a87370e6218fc33f86a10cde31040c08183033206f40df84fd07b247b430e819b033a315c0a991e308c6141428781d3244e160c0a98277235a000c8ba8064a44f33ec84885852359315e62b8c3d2396491a634c199033606746328c4b239642549218ca698830f648f680a70cb21cc43378c409713066427e83d90b7e48ec63c819d1896472c9119103194d2d4627e83ad07b2187c9208b510382029c32a87350cfe2e24634926b190131a65c483d916a213f4920861d0972489c81f8c6918f5489e63c8c6982a643225c4c3ad07b247b427e9241186e2d440e08b890c5e029c32b87370d4218740cc8183244e31a46845227830606641ec91ed09fa490461b8b511712029c32c87310cde195c39b86a10c3a12e4937903f033606746338c4d239642541419226a4df12e40c081830c42187c63c8d0323c606741eb84e709e60fec2928b4e971313f41ec92410b761efc91d914d0bae31e468586dd1a0a054c126873107322dbe321806896a30f6427e924123da)) (q (ReplayFast.packedGroup 6 0xc9402085090a1e14342318181014e1964398866f0cae1cdc35086550e6a1b6c18784e50bda32fc0ed8277075e0eac920921b24ea16dc2e0901d18fa14742e9861298fb452c63e52758a76320c118823919d14906686912b1909486e05386550e6a1b6c020861f2436346c686805d0f42490a68dc5bb0b7e175c2ea853b2482346a90dc61d00821424287850d203a10442e083970b76347c2388d0ca2c716fc2a585e296df16ec2df89f78baa15820c0c1810c3a020490d49f1874a45e20c0c325008244944fb81810cbe0fdc5b7805d225601fc31989f122c648549218ce083030c94020861d014e1964398866f030247b4932cccd225631cc28680df08c611c409a815b19a50606192921f03020c9405386590e6219bc9328cbf8082187465c912b18e2143406f846308e204d40ad8cbea4cb4994053527199ca31d4935c15b0275499603f80410c42187430f827d05020a0c0ea81df24ca143428491050fa1499632a87350d521a2466f8ca7046200d40fd85930569060603f80a7064a010430f91eb23f609f41408283003a075492181811a05490e310861d0a1a1424059847101aa14a20c0c6570e6e18c432a87350c96329c62580350301487e020861d199a44ac90f8c7293ef0c9489280410c3e345c921865f076244ac64291ad01be2a7c0c189f6a487010430e8d0d2256321490fc50d01be118c8ae51d98cb21cc434b8cd900fe18cc66291cf045646760eb8214a24b480c30e80410a1a2d748928b3d225611c46568cb319a6331c639815b23392cf66818ccd07de2cf4682512580822d7405386590e621a5c8708c41a4263102870c61d0a1a118c8958cad075631ca656c5bb0b7e152488285e29883187c65c8ccd19be01fc140823103aa085a5aec61d0a1a14245a7c6210bea17b42dd85bf0bae17542b087d188e214a21d5c0df22b90c96192861d224a02fc1928d130082187c8ec8c41064a348c1fb80a70cae1cdc33b86a10dae0eac8f683b719a9171613b8007030d0eae62083251a460fdc05386570e6e1a8466083ab19aa161c18781db04ed0eae1928cc11882348c1fb80a70756339c11885c5052701fc30f90a1050609fc0ef829319590eae03f86570e6e18c432a87350c960c9430f91fb04fa0a04628828303aa00c40c0d24301120eac0c0800c864b02fc9358c41243e1f441928b4f0db249b25a7cc41240a49ac90f87d1064a029c32a87350cfe010430f923916ba49dc02092390c42187c93f8b4e96bb010491c80a70caa1cd433f861f03062d7493d8cf296bb029c32a87350cfe187481f927496af16845d54325861e016c0408041064a1e3605a80b2864b09b430e903f240a010430f80a70cb61c943658b5721c21894192926524e242d43c682a316ba27bc1578cdea4e30cdc67152658c3e187481f83fb0bbe2d742e58cde96af4814053865d0e0e1c9c32d87250d96016c30e903f0082187c91c90e10c4a2d6c192833516ae14ec2d0822124ca2d725abc05b0bea17b430f85b516ae17042ae927104ae033484382a505a11f4605f87d10c3a487c81f92790db233ba93ccc41240a1f4405386550e6a19fc30e921f207e0104310861f247249e493f8b4f014e060c93e527f8c3a40fc020861f09d633bc197833502ce074a93ec6550e6a19fc93ac0410a2a49d293dc32f066a059c0e652398102187491c52798082187c93bc33319e549d630f8cef065e0cd40e847d19882487c935830f21c2189430f8b5b0bda187481f85f50ac62d5c2d08b5d00821e342ef86250c3e2d6c2f6861d207e17d42b18b570b422d743e88081008218841e183c501661e34939c34f019a0fb291cc0d524720f12937c5a30b4e44e40c1892e99f718bc67d526b8c3a487c040861f186e0a0401583c4a48700c4046521fa486310425c8d170082187c937921f199e187c18786250fa61f4405980d524d549c630f8b5b0bea17b416b8b5d04ae16842ae8b56a4df310425c92052136030405b8ce123f63132921c4b91a1e030c62092050082187c84d8ccf243e345c1878625244f343c310861f169f149428a8b4ea37f46fc138509b8c3e01fc31982811976007401581d503be32a41158c830a760e046814c418c3a426c8928c40a41f45a4351514f810218741e2801f241e16ea620d14f2136344c62080410b76175c2e98ce7220a348466a824b018216fc29d8d09247633040ed913119061a5c1d887310d4609da8a7d09b1a2634641f7922719aa426c8a78d12a48308e4641514f8b7e14ec1f780c3014e196439886971a1248ec2a48cc1229e3482913c5bb0b82426c68c80c30082187c03f863304fa0a046608283003a077c0598cad058a08ac8508ce6a3f30a2413847bf8f7e029a8dfc59104ed426e25c80410c3e426c8df85bb0b7e17042eb85d30a7644143c68cf1199e338468a832f0182092c19a82b90d5a1cc434b9131197648ec681478d8c3a1e328dfd09b0082188430e91bf010240fc1e183c5003e0d3c059922707d946fe84d91f8a33314543e6518b808242c284dc4b91882010430e909b0b76175c88291990eee1e3604083c5003e483a3bbc0410b76175c88285d30c3e33849358d1504961e34059805b00ba462c3bb478d99c2187c3c65199897245e2882c61f00fe0a0400e9198a137490c18f80410c42187484d826d2482020481f83c3078a) (q (ReplayFast.packedGroup 6 0x73c8f88199033a329c8e58c4a923f314c0c080410c3a346c48f8cc1197a331431280d5100a425e40380b2923f314c68d81810c3a187c89c903f237e247c1878b49212e2d3248fc61d207e0174020922f123e426c8bc522f9a32335406a921a923f01740c080410c3a189440380b302fe188406a80cd11fe06bc0ce891ea3b318745cd51bf814e195c39b86d70d4219dc0c0861d0c3e34748ec909101aa0c3c0ed8ff5076a1f2c0c58271078e021c0cc82830142315289cc181008232ba68dc041076e16ec02e85d7250a32f466881db1a3533d62c28b4898a7314c67a83f307de44e48484cf599ea314c020861d0a1a118c8df4cf598a6010467a83f307de2d748484cf598a60fec02086210c3a143428487d119e9486e03f80b299eb1874020850d08c62d7405386570e6e1b5c35086770caa1cd436d863f0a12143c65c8d0d075631e42398d07072e10441e38cf51a06458604083c299eb06048b083cd0776312c8fd8ccc98a70fec0c0861d1986314c65b8cef00ba40fc678921b19f6029c32a86570cb21cd439b87310c7e19dc36b866f25060d24004800b25020e5c1bf838119ea118c29d8477190631dc0308134a43716ec2df85d50a7633e483fc3992511330e30e83f107de48fa629c1810082314c053865b0e4a1c146578cc31982497c6624cc38c3a40fc05386570e6e1b5c0c0861f1986486c917830f169a41fc5ac522f8cb61c9438286570e6e1b5c0c0927d23b1486e02e80a70cb21cc434b8349001646de1c0853b0435330e32b87370cee195439a863f0302486c661830f031a00048db507f877649fa661c61d207e195c39b86d703024764917927a995f18742fa85ed0c3e342468685630c4a2fcc5a68bf7100a16841878bf9250a3332629c1810082187430f83b70b7616fc02e903f0b82175429d9285195e314c6618cb3073241fa629c1810082187430f80a70cae1cdc36b92890732345466b83b5079a0c3c62987cb019a02ca944c235250f029c32a87350c7e019c0018c82995f32bc6608cc307324162942c61f00fe09f416280b2995f002c0538c830cae08e411587371a2a32bc33b86a11fea47ac66b528387760ed466483cd23f63122940c61d207e33c40c0862106920014004834b00ce0624676822b0332329402a91cb07d20dd293fc6251a2549f61fd86210c3a49ec31284f9080e0ed45da917923f60fa293dcd1319aa0ed48fd83cd18a148be3128b9aa437195439a863f000a46de11a8066a2c300147fa8067199a08ac8f58ca6a0ff0c3c59c4b5987f6188429281810c3a187c69191d9169f14548b04325989247ec6644181817e010430f832520fe2d3c0c0861d19de40fc91d91b6864b010430f833305522d3c5ac84fd008218741928509189a06048dbd1ab243542c633f81d2969f462c5a7859f03021874677921b207e46aa5a7c61d064a0104284850d030233ec5a790b121db010487650b1864a060430e80410a1a14245ac8b4f0a1e118c02f8cb719de128481f912b195a46446788c771992486c1d880df03b6478c33586710e6a1c9433f86a5039e060c13b4b598082187c199818121622d6467d83f324352d66020861f24762d62858c041030246dc67d83f32162486e192861d008214342318181237f33bc895847118ee33d406f815b221f029c8878134a36f0c940c091390c3a462c67791b7207e0fbc67851b7864a1874020850d030232dc6778cdb046244ac2388c7719ea056c1cb922ea2730fec30e80410a12143431087d1076d1286679851d19e90dce2508372989f03344804b6f8c3a40aa4dfc9bf138216ac4e14b59866633ba5aacb5516b6169c5ac4b558c3e44e45aa4181817e06024f7c587153d240602d80b291ff313c8fd8cd0918733648fd8c54876f17d42f68b6e83030c94020861d0c3e0604136830f076e0e94040903f078614248db88c3189a337c47f83d7243648c40418287212216bc15189ee91ff0fec1f991632121230e040861d064a0f141a7903f19fa0104284801f04da05fc310861f197223fc4fb8cdf12020f5c0418287054606bc0ce88c2920308c40ed8037071a019c31f87350d3e46fa47fc0810c3a0f0c81f83a502fe18842fa85ed0c3e42442b183f307ae3414041841918d206bc47f926f1201458e8b185baa4f318fc93bc7350d26429a8dbc61d064a01041db85090a1e02041e2834f07860f1c81f8181014e195439a864b0db633f401b8c4d19be46dc1eb8287011946de1c68410989b020430e83c5069e007c1e192390166033480c43b783020c3c19280410c3a143428484630a1e0edc681805d225611c463d8d1101be056c09a866b0cde1cd4398867f0cf2061c0e9819d06763134670807b24850ede0c083b7061e0ec48db521b89fa0aa490d5231863e187c66f83452369486e2dd85bf083234142a485e293ef17d42f685bb0b7e490c4fb461380d245ac0e943b783020c94020861d014e195c32c87370e6219dc35086d70cde184c1db8d03225631ec28680df08c611c409a815b1a21184e05386590e6219bc32a87350db61aa418f83250082187428684632296342c30983ab1a0644ac63d4d0b8c3a0104284850f247616ec2df841719be152c685824b2461452e30e80410a1a118c686924108e2037c09a815b1a3d105e15484fd247616ec2e085d5082e0e6468546138c3a) (ReplayFast.packedGroup 6 0x459466243a783020c3c0c6800101b2187c30e87c9169a0104118913100c6201c0a58141074d13f600283cb008213f46799105199113f600283cb008213f46599105197913f627e8738900f187430f85ab0b4e2d2419082b88e73038c27c83cb0302187466c921f16b218941a290e489fb01fc27c861f09f91c9e067809a8b1309fc14190a081c713e41e58589014e195439a863f01c61c9c6778cb70462076c93a85b72012174c67691a319f11c9e05386570e6e1a8433b84f90302187430f830f0f9606340c58007033209c41418287050a1c9c05386590e621a5c11890a681c700141e58589014e195439a86a909f2060465e8cf30462076c93a80e30b6d16261e580410b1233bc395ccad1991162627c83cb0302029c32a86590e6a1cc435486970b1232cc11880e30b751c9e6219149193d1c661e580050302187430f8cf3061e0d049198b2c89fb09f41418c4089f313e41e590ec89f300141e58ce309f2029c32c87310cde337c0c080410e4e339c27e9105198d13e61e581810082187430f8cdf01c232b466391ef19e900160c0861d0c3e00141f983ef198642448c584f9207e33c41da912489f30fbc0c0861d0c3e33bc6818081078a45d44f8834f061e33f41c68b38876b0c3c54b40e18c3a449a002c3cb0db20fec1e580e10bbe0604020861d0c3e13e400291ed100e029c32c87310cde0ed42e5872b16962d641879264876b038400291ed03020fec1e585df09f2201c05386570e6e1b5c35086770caa1cd431f817f0c3a187c39c400581c213e41fd83cb0bbe060430f800519f632dc40385cb18fa08c403f853b2142320c14191a6800b038405386590e6219bc32a87350d5213e41fd83cb0bbe060430e861f000a172c3958bf916960c8415c8231197e3302002c91f00fe038405386550e6a18fc0c083fb0796177c27c871900ba42446628231000a019c1cb838d1a3e34041a6837f08c611dc1d58c84800b029c32b87370dae19dc0c0802f000a000401883b50312310462a83c703320a0c051491f81c2029c32c87310cde195c39b86d70d4219dc30e818107f60f2c2ef84f90e3240fc0208b470a1a452c90f847d08c60eac88448078c3a33ec6778cc90b9640fc48f4739a12233648ff8ff50e72201a620c181046248cc8514b47814e195c39b86d70d4219dc1fd83cb01c2177c0c0817f0c3a187c5ac872b212233648ff8ff518da1ce65a5840907691cae30e85cb0c4a2fe238cc5f50bda34342b18c7c89f30fec1e580e10bbe060430e8cdb19be33ac05386590e6219bc3938ce70c4a1c6427c472780821874286847d08c611c493844f9814e197438387270cb61c9438281810c4a13e42da840d23b11c665fb85a117f10386020861f06660fec1e59163079601040708cef196e32b466481db24ea16fa070c3fb01c2060405386570e6e19dc3508719061e063400391f88e330f2c1fd85bb0bc6038405386590e621a5c2c48ccd189a01742a4838d07020d346654589808232b462040e38b8248cc15c40e18b3e0f2c0c080410c3a187c66f903f195a338491d8cc723de32d40ed8b49169a49d405385890b6e2d1c32b85e30c0a1cdc2b2853f0cee1c640c6873901c603843954c7d8b9618d2636c1810c3a187c59c4c4d814e196439886970caa1cd431f8cb30462019c5f8c0030429247e678858717e9201e0c0861d0c3e06345a58001000e019c15682709007168c5a546358c3a2fe45fa85ab17e113f666d8caf19d50f2e0c080410c3a0aa448f805b23da0f2c636863509fa481463e8cfb07ee313406a80b3100e16bc4014c7da40a0604020861d0c3e2d64187890f0f96490a626c61d1a32343c626850898db18741f983ef19864244284923b189a340a1e5c0410c3e0ccc1e5891f23da016c1548181008213f405386590e6219bc63e8c6d194e334a63eccf319f6035491c8c7c994f187430f8ca699a7187466c8cc919a2189406a9096995f187430f830f0c4a2d32653c30f169a1f2c31280b301aa34721e5c0410c3e0ccc1e544178a2a20021e5c91f00b60604020861d014e195432c87350e621aa436d866f0796105c6368cfb19ee33bc81f924312da33c2636d1ed00b60604020861d0c3e2d64286850922963134636830f16921f2c2c392431a0531b62318ccd08fa11c46398cd301be056c09a4b598c3a187c6848cd51a4640fc1878c6d1a25105e91d8d0b1a110f2e48f80a70cae1cdc36b86550e6a1b6c8f681810c3a105c5ac83ca882f247c28a841696b3196c392870509ca060492f8b588fcb0f343f24be3a3ae074a5e9cbf717c613bc5e94b3f8c3a187c5a68b4509de2cfa1e5ccc919de33ec81f8cf10b0e0f2c1dc491f8082187c199891e98a7000c031491f98a6247c67980d50302010430e884b19f633bc02e903f18fb33c4634c0b312db187403f92571005247e62981810082187448f896d0a1a14245ae850f121e44ac238923318d22c1c2d78b0298d3017c8a58d1f0cd6464439a90b0921f18740208509030205fc310865f1a0a42d47ff851d035e33f46348d070722243a4b6c61d18fa481469183f712da32ba63ec61d076e16ec81f85d71a320fd4687491f923e029c32c87310cde32fc48f8c530082060405386550e6a19fc31f861d0a12143c286846309ca017c1d58c7d0a3a329c8958c7f2466074a653cd0702d2))))) (q (q (q (ReplayFast.packedGroup 6 0x12e420b40e389720f5a070d1b90b7101063928666800b462c00280410c3a187c0708c8f00fa065c01491c1000a03843a380e3196e47b46648587212633ea0a7c383014d038e07180e119b600148cf8c8f0c3a187c03e8041032e039c631814f017e454431f87350cd6195406c80a7026a0fd4231850d19ed0386070861d207e020400280410c3e243a0bbc5cb082503860c080e123da1f2430e861f00fa01040cb80e7004e038c05f90a5000a1d1c1e1805f069642446818c7b18ce00cc0a783a9014e48142d78d130a1a0d14238833b02ee21d21d4c05b0707195439a863f0dad0d2e0c080e123da1f2430e861f00fa01040cb80e701b200a401380e3017e429400287470786017c1e5834b014e197c1fa83f7076231ac691814f0a1a11c41a28177067621c21a5c0050e8e47b41e5805b0caa1cd431f834b0b0e1c6462f434b8cb21cc433786550e6a18fc02d8c6b1a1a00cc0a78063026a092c2318d250aa20e0a070c0e30302162430e861f00fa01040cb80e7017e42941a583a901c10d2e0c080e30b1200143a385a90e4e0d2c1fb83b107711c9e10982830c3a187c03e8041032e039c06c90cd033202fc85280a70caa196439a87310c9618fc33787270eee200c91b8c7118ba02240a78c4300c60a6c8c14803814e196439886970caa1cd43548283000a1d1c11882b50b4208623bbcc7522e231822d4c61d0c3e01f4020819701ce0364014801b214a200c47f4589800a32743e48c8d192632241fb8231018201fc00287470c3e029c32c87310d2e443410a85a103aa16221e5c3cb19090f0e6708cc70b0e33aa0c0c0e3000a010430e861f0302016c8b1923b192201f486681970166039c1e1418181c616a403e90a50082433405f861d0c3e065c00d80e7008216fc2dd80b30786178c2b2854919d232e463c818118c90f0e31083c28b53001464980050082324465683c5991616143a343c3819e06ca1d4ccbb18f6319c0c0c231029e4302071c0050e8e010430e861f03020ea46478cfb00fa065c01485a901c60ea60c080410c42187440391ed07521ddc3e483fb01020f0c1e292731201201e00280410c3a187c4038081207e243e1e28c910052065a403c18100820ea440348ff99b2331468681db0e4e19c43928699236d200e30e861f00fa01040cb80e701b24294002874707ee161c62f8c73029e04cc33887250cb6200a403c0050e8e010430f8c91193a322464987c900ba0fdc03f91eb23f609f49429243190e30fc0598c9903ae08ac05b82bd0c4a320c2d089c2900702fc05343a98c42187430f83a88f9300148e34777800a1d1c0208c95193a48e48ca4727990a45c463543cb8b0e31ca0c0c0050082188430e861f0e4e212c00280410c42187430f83cb0302212c00287390eee16ec002804100b648ec480904d19220b2c16281928eef16ec0c08041076e017482683d68e73188430e807d00f6020461f83e90fca324a393c3a9191d060642580050082188430e861f03020f2e64a83a980fa43340cb801b01ce0ea40594181800a0104310861d0c3e060491d83cb1921060605f85bb0baa16fc29d818104da001430e83b7207e1c9c03e8c891926326c1f7823924311c9e30e80bf076e40fc02e85bb0baa16fc29d804113ee330c05386550e6a1b6c3938cbb20fe3452393c5d50b8202fc0028747075e407420983990a2a348238cc033029e1b5e87c80628303212c00280410c42187430f818123da322c1e5c07d219a065c0738901075303340d940e3800a010430e861f191e332403e80e28303060402083b70b7e16ec02e853b0a924a148bc8cd11966335c1f7907e830302dc06188fe81c744b40cb400b999e47ac6544005817e0f2c876800b0796060430e861f01c60ea41a58005061e0d1427ec33b1659001600583a9240a001430e91ab19ee40fc48743a981c6002c36b84fd00b648ec67785bb0082453c0c0861d0c3e0c3c3bb8b490f960ea4059841d167513f627e80e30016010402f861d0e322e0465b8cf719de08c4286847d08e2118c63b8c7f01be478c33586710e6a1c9431f869900c644c401b853b0e711c660c083cb09f11b5e38c80e289fb0f2c66d818109f30d141ebd23312dd038e00580050796060430e80e3240a0d2c1dc83f70776243c1a2903f074e33c21ddc61d247d0ee667d8345074f0cec4b7434ba25233aa071c00b079601040509179074a0fd48928cd4814345d46568b3c80170f2c87684f9000a0f2c0c080410c3a038c8f680a70cae1cdc33b86a10dae0d2c1d383d719e633ec677903f19e225b42c383bb0772002400583c7031209cc0cc8283050e312406780a087af187430f830f16921f2c0c6818b09fa001c06e80df033209c41418287050a0f5c3939109195e161c5ac912b1a051c9e6358c551962014439344fd8c3e18745a68b490bbe200c68e43a7869613e41e580e323da029c32a87350d52060466c8cc90c3a0d0419b824716da2dc42d182b8869713e407180a70cae1cdc35086772406424c02d83cb0302010430e861f061e1f2c0c6800704e20a1c8b180b3019e48ec62540e389f2060430e80e3014e195432b86590e6a1cdc398863f0d5219dc35086d70d2e13f41d38cef196e33ec81f823119e244c41dd853b06961ce68048cec874f0604002861d0c3e0c3c5a4818d000e09c414383d7074e) (ReplayFast.packedGroup 6 0xec0ce80b911de44fc1d788e88777002400580ad01620eec38c80430eee420a3e0c58724151c66310861f035e1c6418787c10b0e46b41a18b328f83187c62a8739833a237238cccd9188a06742c088ee822f1f442af9002811b12e465787188017061400480af109647dc2df85bb0a7617040468cbb1a2a045c63d80df00160c3c0ed821b0d361a5c38387310ce619f436483b78266061c0e1924e8017187c667800b04fa08b416182bf24a2255208bcd0f016206f41dc8d131986029c32a87350db632ac1c5839519fe34441a6847706fd023600485bb109602bc310861f011a47ec13e83e9058606bc1eb83b703061eb2046c08d001216fc29d85bb1096061405680b1000a0f2c36b830f022e31c46118cbd01be010c1f780c7014e195c39b8677030e066493382bf00e9045e0ed85bf0a76212c05680b10c42187430f83b7153e2a5c10d83e507621a6c34b834d009e1c1c398865d0d46029c13881810506499c039837f022e0dda36bc0ad016200146128cd11966010c1f780c7076644321e5c62107d206bc1e5830f076d0f2e66883cb1889023600485bb109602b405880af0c3e06f436b91eb23f609f414082bf002a01d40028c19186a30c40c08c2107ea0f3404646d7801206f442586d70f8233040ed87388f8312e41a183d68e7306f42df853b23ee212c9318d190a22348236bc6210a4a18746688c3719aa145457e45a98c421494002861d0c3e463c61a86d718610ede30e861f153e2a5c1d78a90830b33bc6818185076e17b42fa85630c4234342d491fb035e32e432f84170cce456232fc61d0c3e2a74580818311d9061668183b7030a47ec68685a98c3e333418789ee87770014612830f0e7106162f685f50ac6197c31083e9077606121e5c3cd033a238a1ddc62107d21f3c3e441858c3e347462a8185079a0c3c54841859a3a230c8e783cd017a023601d913e8013001430f800900fe0a0400e808d0f66307a046c61f001201fc140801d000a02343d98c28811b0f2c30f800900fe0a0400e801504fa0a0c8fd91eb04da1f049218727011a16a43e885db030a345465d8d171a1e0eec2e3853d0c4a30520c2c5db0c420fa40c287e58f92454c2d585a116491f46068801d002a1dda2d4c0d1076b17d42f685a8830b187468e88c3030a0ed2046c005185e001461c83f701191f2630e87c916011f3e6828c4b079a2b642d58adc8f932c6c1d78ad68f83187c004807f050200748f591fb04fa0a0c1e587b30cbe0014617872701191ece06880b28f5b187c3d0c8f311ba0c8446f472781aa02ca20bc00518590f2e004861f00fe0a0400e92850b750ed61e68ad0811b00146188c21183200ec1e680bd010b44f40464009800a00241da91c7082e1c9c0428c2919e232dc67d8c7701a2161c1e54639800a30a402e861d24da01d40228043226e316448e43cb81be0014614805d0c3a187c54f8b03030649b4477850d226e118c09e86710e4a1a6485383b3844a01d2042c61d0c3e0c3c0428cbb18f6345c0ed80df15462a7c31285ab1a26086c286869b08c61c1c339813c810b0c3c39c80d1061e187430f87a1152e2a7c1d884b90796161c1d980df198a348c0ed850d08c60eac09e86710cde1c9439886390d4a19e40068271030e00bc04282830332026c62a472799de340c20b83b5238e0c3c00487270e72034402b861d0bda187c2fb85090a1a12142548073008a010c89b8c5911b91dde13080748e73001430f89ef1871105e1da91c70012001430e8c251992333c6598c7319b2015c06880df07ee105c2868463075604f433887250d3202e4622804300ea404c112919d194116a603a82610abd105e30e8cd5186e189458343b5876a0f161e28c92876b212c310861d082e0edc02e83b50a121f4428643b59096188430e83b501a202cc03d83e90b5233c49368cf30fca31222d4c61f061e1e821dac0050c3a187c614918f0769105e42580050c4218746128ccf00ae0344059807b0f821ecc1f483af0f5900260048417238e1ce489585a901a201643bb8cf124da31a467d4777a256471c3bb87c9242e0eea3e4c30f01a2016430f85870f9e02ca3bbc30f2256034402c861d0c3e06143e580b28e33348c31087188e7316a46778d03061e17b42fa85630c42187430f87270a12143423985290cce34342c38b5322b232e2393c30f0c3e34342c38b5b0c4a342238cc5251a3a187430f8b4e8daf14545a2466784c217642bf45a9800a187430f8c29185e30e418785871692463c2c4d12b1859105e4258059000a188420b87471926307c64a80d1076e02cc895807b0e72149464c83e9075e14543f34417909600241db85bf225614ec2a484171982344c68c8d2103b60fbc288c237018e320a20bc84b0c4244ac2928059000a187c20b918f24da12e4068830f1a1e4664059441790961884895852500b2001430e8417061e30a467980d10a2a2004059441790960164002861d0c3e1f2c5a28b3f016611dc0688c330a2230c21dcc0c71a1d0ea60638cf2830300140638c308013333c0c08cd907ee001461280d11916016400480a7017231141c1c07b01650d2e0b68070801300248958ccc8013196c39287050cae1cdc33b8cd907ee001461280d119aa12e462b8189001245320c0c84b19a2001461280d11916333c02c86210c3a2d74059852519aa)) (q (ReplayFast.packedGroup 6 0xecc28443ab818a0fdc002861d0a1a118c1d545b7818a0cec002861d18721424286846307661a0c398866f2482037c09e43b38a1e032c0218057225e074a149c009068a002c2db86d70196010c39c80c507ee029c32a87350d5219fc3e8833b00ae0a4c0398075029608940e992290a1e1704214429387ee015c68c85cb07660a4a39cc7d11a451b5e002861d1872463c61a833b0c4a2dc22dbc3450c4206bc19d85b70fa23144358c19d0b0224222dbc61d1a46315425c819d12051626002861d184e32d402b87d119ce13f402180cb0a1a118c2c48cdf225631d403a80df044a431409e458980fe187c0ea81d704fe0a6c65144fd80fe187c873827c879700241a2800b01c60f0c02b83cb07b301ec2c443cb830a00241a2861d07961424286850f09f90f0e002861f187230942c3830f23690616004800b068a16dc1ec87cf0f9206140468cc081c7187c1e191ef2415002e005861f00fe0a040ef81d50012038c65d8ce11952089c19d8561818a4952071c009001601fc30f827d0502077c0ea801d002a0a0c35880ad0b7e16ec07181bd026e158439e826500e915860028c23018a45bc19d9254826f14ec0ea802b003a005400285f50bda309c65a8c750e7a037c10d85610d360dfc383807308c619cc0a5813681c702b41a2802b003a00542fa85ed0382038c36b873d0ac20dfc09f80728daf001461a83f50dad038e0718ce68d6301fc30f827d0502077c153801d050609b405086b10b121b5e0028c23018a45bc19d90a28d6300146138589819602ca005c0090016162465d8ccf03b633840028c2f0b7616fc05680b1068a0cec06281d124aa200c1198d148b13002c2dd85c10b7e14ec05680b10012187c1a28801037a0f5c39c86d7061e1624021807300ea052c1128871018a0cec9148b330d620ec48564871996a31d48988807a186477a2c4c0050c3e1624613480380861cf236bc5bf0a7616ec36b85d310051ce600483450b7e16ec1eb853b0c42187c15181af0796174c401830f0e72201c9238c42900f076c10d81db0d361a5c38387310cba1a8c13b83b1018a029a39cc61f0e72311a401ccc71966335c19d80c5046640e2400c009068a1f243e780430e7a0f642f1473d8af201d22dbc009068a0f6408b400b8012187c0058ce1199e0c3c1a08589866e2a3227cc0c907e2029a1dcc61d0c3e2cb459b8005185e015c3108d1309e613ac5958b2f0772148a0e8cccf19c2187c934400b80160024002861d0c3e0d1427c8c23196632d402b80d3061e0cec0628b33165a0ec425c80a71982195428487350a1e19fc0e881d3033606740a58c5d1886012c03944f980120d14005861d07b21424286850f08c613f4067873d061e076c4008589008613e402b861f0676031459983af07622ca420c85b700ea14ec1128c828b13001430e861f018a0cec5998b2d07620eae1d5858918392006004800b07b20d1430e850d0a12143c27e873d061e147467284f90672187c59983af16520f7c20c8cdd0b6e2c9c1c78ce88e7b1874284850f068a187c663833b018a13e439e8b3307624384666473d8306074434287250cb6029c1d8873c89fb118c31082a3035e20044018807061e13f431081af0c3e0cec06289eb166623d414391550762316402383ab187a05b48004807800a187c9238c1890070c3c30f8c47033a0ce447a48018c3a331c622819d01760cec0e8890912061a141d891a087b300241a2861f0f9e0f6418787e709f20cec0628b330762029c32d87250d96493a3f3c7d119cd0f6604183fb07b213e23e7c6210c3e0a8c0d787cf061e1f9c27e84b9248e314227ec61d0c3e13f23f3c61d0c3e311c673819d097223e23e7c61d198e311466a819d067612e448147c9800a187430f8c25184e463c18784fc80171f3c659830f001232d400580570c42187430f83450796032c021833b165a12e43e48cc08fa312e427c47cf8012002c02b86210c3a0d141e580cb008606143e4c5090a1a14a41dcc4a900e506160658117061e076c1dc86570e6e19dc3508271050644ec0c281990316061c06f8b5087730ee46718d19018a43f21dcc3ef018e029a0c2c0cb2289045e31085250c3a331c66a8cd1067612e428a8b68801700146188c25184e03241f780a70cb61c94365833b249d002630f8009015e02b40058c93022e471c64e91eb23f609f414083f7190e30fc14180150076061405c8084830b001460f83c7079a325480382bf0849045e6448c93015e0aa430f884b0b7e497464a853b07de045c8f591fb0502321c61f81d5045a1f3a08bcc93109632541f785bf0a760aa492e8c89018e08dc90c400b801202bc00285f50bda187c0c2800b18520ee43e4811719911f3e05e8c828f93002c1dc8cfb001232dc6788005185202b405885f50bda161c3e480430eee157c67c853d16351f263108c49035e0674477471999e633c43108c4907d206bc1e6819d12290eee00a80748773002c678884b19e60fbc00485bf0a7647dc67c8cb723760ea411b8c828017061400480af000a17d42f6861f00160eec61783b9199e045e140802b022d0ee665d8d170bea17b430f830f03b62a8c54f85af0b4616ac5508a9d0436157c34d85d90e0e0ee48d243bb8016061400480af0c4217d42f6861f077647ac8fd8281035e00ac08b80050c3a30e46108c1907ee) (ReplayFast.packedGroup 6 0x6cc1bfc1730c2d038e0028c2903a2015c0688071029605fc8cf8cb70e8e33242c38cfb109633cc1d483ef014e1964398866f0d2e038c099408d801217b4046837f04c218521bfc009011a07441bcc0d1056f015c03a41d1808a01f4310861d0c3e47120c2c339151a09bc4e94181808e404a071c0072426086a046c17f0e8e01f4002861d0c3e308c617800b18720fdc2c38c25042647ac8fd82810506308460c8027017200ec0429079075e06e458386251869002e002861f109630c40c083ef014e196439886972426086c0ea81db05023092004c00923da002c1e2407780560de2005c00923da016c002800b00ee30a46788cdb1992424c67d8587011a034c0718075008a011c02191370542455462c88d081c733ec8f68cc919b60014614825904a2177467c8ca5054217241428a2e811b01dc678800923da3324005909319f6161c66d83450bbe33cc2e5833d170901de0058345001247b402d80050c3e01dc6178ce1199e074419d830f0086032c59b8b330772023468b85a30b562cd4598873d0bb9023602191ed00b648ec8b185bb08fe401412882a080ef002c1a2800923da016c30f837f056e01dc069808d061e0f0c03a82510542038c0c28cb1050a27aa08bc1dd04190236069834523da016c6638cd907ee031419d808d008601d4112825904a2335c2e49184811b18840d786b1188901de004800b068a0dfc03b85ed04b2185203bc00900160d141bf91ed056e045c18783c3011a016c03a86210c3a02b428685090a5212a403b41178bbe331c66c8cd10676172c2c08b84811b045c046830f19ce0cec1e542b78012002c1a2837f23da016c91d83bb01a616ec2e085d3056e0eb418783c3200a089412883d70542128423f83d90a03031405c8c4688ff034c23f807289430ec4918447f81a6188430e85ed0bee01ec89d809f035a434420c817308fd0f6605386550e6a192c1ec8ca3188e067401d828b01110f668aa90a08787188430e861f008a010c89b804918b20fac47c88fd075e23da1d6ccc7167a335c06280a70caa1cd43549229044a08fc88e8ca0856f16ec2e080d3068a47b402d87cf010601ec05981c107ae12e41d6923d0676031415b828322890eee004800b22c50dfe8f68005184e0f0c91d8c2c8017002402d80050bea17b400583d9077630a412a837f077633c400491ed19920f6467d8587000a30a4068825500b6433c38c43bb87b2002c004805b000a17d42f683bb185e0954280837f86fe12842ec855d043e0054803450187760014617800907b2158223fc4850a090eee004800b07b211fc12a805b0b120dfc068825507761764250437f81a2188403a8011002e010c024924306fe0fac28084228777016c2fa85ed0aba0eec10f458980120f6423f85618942176c068825500b6088439e801504391286068825506860b5a23fc005187200148f68c25068606121ecc0092476105c14dc0d104aa09f602d83bb0439002e00491ed000a002c6148cf119920954068909319f6161c31c8cee801700248f6861f0016344c667830f04fa345c312834306722cda13ec005185e034412a8d1300b6188430e85ed0c3e17dc425923b0a4a343c9138515168a13cc5a0847f091205c40388045008644dc62c88fa801700248f6800b068609f414d8cd484fb12e413e829b861e0ce41e5427d8c3a3364312833916e1002e00491ed0bda212c00580d104aa0d0c16b85d50c29002e0028c25061e16a2004c00b1912324c0048c8f191a1d1c30f83450676031413e91c7193a01fc1fb80a70caa1cd435483d90536428c91482830b42487413f43d9993a32342ef8c950b962ada13ecc8f0e8e09f41d3c3b1074d09f613e80c5014e196c39286cb0676187c15b8283216e1d1c1378322875714ec90c429b800a307c06982270466321c88f8c9a85270124800400b801632dc0048cdb0c3a031414d8cfb2356029c32a87350cfe1aa4149833d045e0ae42e085cb19e6403428784a102d6074a149ccdb018a32dc8d580a70caa1cd43548cfb068a33c40028c290c3a33dc25c83ab01a60f6488f8293194a075c19e8c83057216845b643d999f6336c2fa85ed0bba157c67c85c90c690eae67b8cfb19b6188430e85df19e6149428a85cb17c90a6e66d8cb7067a08bc677856103b646ec3954293800a30a402b8225044e01d40238ca484fb17042dd41858c3e0c3c3e041378b422fca005c00b0012187c1a283ab015e04dc6708d17067603144fa8a8d15720c3c2d785a3199e496415b4137875602b40578009068a002c30f8185037a0a4c13e828109fa0a6c14183d7026e0cec06289f5076216046628cb1044e428a09bc61f19d616dc8d6858f07b22a4455180990b4616ac55081370cbd0f661eb818306421eb404c8adc85270d1407183d7067603144fa83b1014e196c39286cb0b02493c66c41858012061414987e68797187430f8b2d166612e41d9c5871a450eae00483450016001430e83ab185e338468b833b018a0f2c1ec8d1309fa020c28483b30d0a1c9432d86af014e45ec2d2822524510f660028c2f00ae345c310861d0c3e481431280a716e22cdc32a81830e6a242c33f9137035e0734065912e879700146178057068a0f640e843ab8012002c1e5858905260eac27e45b78b0227d21d5c0c5067618742db83f7014e195439a867f0756))) (q (q (ReplayFast.packedGroup 6 0x61a1d3c1db056b0ea47088287074e09ca0a6cf151d823a54711830f01be0a1c13a86a70e0e19f40ce818680e301c415a8ec51d3605548ef866b0e6a1adc0a6822f06110ad61d48e8f02aa03140ed833b056a0eb606586830d46073413983ab83320a0c89d43a983b60c3c13b83a78d460ad63988697045e429a038cec1018a3a5406f8f15061e0ad40a5807103320cdc8fa40718086015c0658071044a44ec1bf82830d421cdc3558387866e0aca15ace951e2a0c3c06582b503320dfc13786a2856b484474a426f8e6232020cbc26f032d029e0608069069609cc35087370cae1a0435580a7039e0ad428784010b8210a47d3434b8182018c01b8f9700d201ec141809f078e0f7c7d3834b072e3eac7ce8fa900ba11c4031803724423e5a1a5c4f907e2145432a87350cfe1b6c0e982af082909be1378f1d1e2a3614760834b1d290dfe03d827704ea076414191471dc10d2e0a980c1061e477c33586710cde1cd439287310c7e0d2c35286c904ea0aac927434ba2421c1c3538c5304ed09be1378d5b1d8e4854747426f84de028618781db04ee1a8c35087310e6e1a5c36390a70142493a137c26f1eb10c9602e838684df3a6c90a8d948427084c13b426d8a12142c21c84ca8427475433d41a38e0e1b3209bd24f026e429a03ac22f00e9065e7938f711b564854750414d866e3d6209bc6970e621b22050c33700eb08d46d0400b8012466c00486210c3e0ccc846908f065a02bc0dd81bf001647ac8fd90b9237a06bc14182c3002a16ec31780a1076a01d40d1874680eb0024846908f0c3e0ccc196800b21720b0c2dd80af237a00540dd81bf23d647ec14180a1076a18bc30e8075026d028600280a1183901d6004861f06660cb400590b9058616ec31780af237a005415d91fb037e423c8468005231e0c941da87e4801718740058b0300161d1c004861f066606ec0df80050c4217b48c78b5102aa21ac54f818311de0dfc0d6400b8012187c19981bf015e0cb4847908d0016053402181970426471c2dd82c900e9065e004861f066602bc005832d0c3a17d42f681970012187c19980af00160534021908084270ec425c8cc119aa09b40ed884b23ee16fc68c8d210a7614420a6c0090c3e0ccc0df82a9029a322464c91c7187e448c92e85bf017208dc1d5414d8c4200240d7861f066602bc005832d0c3a17d42f68213029a065e16482610b76065a0a6c621001206bc109861f066602bc0dd800b037e0cb4846861d029a161c877884b0b761494161834b11f209bc465434b8bda17dc62c83a722320d2c0b98482874f0674628434b8c3a2cfc1378a1d142e13bc50742138012187c19981bf0c420ebc25c826d18a2212c0ce83e911c5068e30e81a30426060c49a926f1265084e30f8b5483472fdc31a85a717dd065e2af862f026f18d42d181368327011c8214185808a0d2a0a6c61d196631140ce88b7046e08a466b911f194102860028c1f231e308460c80df0076067405c80890312192c046c7350ce9002e0028c23184a161c0058c388013001430f800902fe02341a08747029a30bc6788ce100ae0cdc54680a123da333c137818505460a8402180cb21e902860a6808d19c2464c65d8341001233c419b8ab90c3e2a341eb817f0e8e03140c98ccf04260a0c4c084f50b5e344c68b81b90141064e853826f21f5061630f89d313a20c844f4414d801202341a08197044a053466d833d02fe1d1c30e861f155a2a341d88981050609bc1098cc8829b065c1128009011a064c0bf874706820f5c1d883af029a47b412882a1074e06140bf874706820ecc0d183a8830b187c0c28cc6829b002404681970326053412f90828753187c062833b2146029c546865904de1cc462f866f01c507461178954832f002404681930012074402b8197015a01d2192c621200e0fa20cbc00903a2015c03e86210c3a187c866819701ce41ec0d94193868201f40028c29184e0c9419b819312aa18cc1178c22829b0d14192822502fe1e5c1eb83b1075e0e9c1d680ad214a0ecc0d183a9018a0cec05390a30caa0a0c39a8213227619fc0cc814c8767140427e83b30676455485143b3988e328c663828b007602121d6c3a70c3a187c03e819701ce43340cc90a50752031419d80a7214619541418735042619fc0a6c1cd029a316c1428c5e875332d46308ca303ae431407143a7a14a31d463780c50676428c1418285042631ca192c22502fe1e5c0028c29184e0d1406281930676084c14183a72145064e8528005184e031460e833b0326306c06d814d064a06e461a83f5014e195432c87350e6219fc33781d3026a139c1eb4325800a429460e861d219a06640e686830d0a1cc4392866f0cb604d4053846307ea143461a4193800a309461381a318320a8c143858513d9038e06d91ae811b00240bf808d03260894360825501c5064e04691ed00b600240bf834303261d1c843821d054a038c00a80cd00e9038e04691ed000a30bc61280e30b0e30e2136c3b319a9038e91d841681c300a40098376811b00240bf8747000a02346148cf1196e038c112825b04c2329467c81d7075209b41098325057e02e40708cfb235614f464143a9996e332485385870d3633ec383884b0cba33cc1d4925a81c7001461481d101a2015c2f6807d0c42187430f807101c647ec1408027032a) (ReplayFast.packedGroup 6 0x5020a6cd31029a1c7469e47258d3217ac181471f8d82380a38ec03901111c6e065871980ae0e0a389c6c10e191c3e8018eac8e1b31ec31146c1900e429a1dbc04321ed0a1e1db82870d811c1632b85b6850f0894124823b1e8e3b84023828702964102143c33d018a1b5c711819d039a1a043269141050e1bfe044800304e51b5e06582b68d87037c3258651011a17740c381cd09e30c3419a832a876f03142788d850dae031419e81670d863b8402686f31cda1bfc1418705006e3cbc1db81990136033c7a086eb00d218fc32286470cde177431d81d3080a0ae21dbc167067a03140e686830d0e18ec15c85c1076e1c1e8b48068876f013437583b68e0b031403183bb0c7e191432381990cde177431d809b03a60ae406784051e811bfe15983b30d5a000c37bd16900c51bce0cd803307751bae1cb8f431e6e115c370c34d06ed0ede7a080cf076d1b6e0ec803504e6483c03144f1818a01c427886d79c46067419e82872236000c1d946d580760764368c08923a209ca278c0c500f6032c039814b067a1b440b68e9501be1b5414191810332073434090eb09e2062236ac0df018a0cf415986ad222604ca368c33d0086032c0628e6d03360734343863b05661b3e14183d7a3020f5c04f44f1818a0cf40e686832226015c09a90db09e21b367a286cb837e02ca363c28303324602361c28503b20eca360c2471b090d461a983510c011afe03190bf23bd1af61f086228ce30764176827303f219c435143ab851e0eaa35dc19f0d4d1ad632d85188d63011c87b46ab8572165c15946a781ba09d2350c6a5245a0c8a0a7c05b029d1a7e05c913e8d37011487b44878232121a34bc3f119551a4e2b2903c8d23014481d468d80ba1dda345c05d0e4d1a16002918e8cfb0e5c819467b800a402a0c2c059030919de39986f28ceb1cc435d46718e621a32332c7310cc919be39a92608b531cd42d4466b8e6a1c7a32fc6d10d85197636886b48cb71c3c38646598e1e1bfa32bc70f0ded195638786ea8ca71ca438d46438e521b5231cc7290e2518d6367871c8c671b3c37046318e0e1afa316c7070d21184e39287048bd71c9435e45dd8e4a1a12006c7370019171639b868a8b6f1cbc2f545af8e5a17aa006c631001916a6316800c877702fc1dd415f8182057c118803303360eea2d2c0cb008643a22c4c60d20e5161602a90108b03034c21440a380f6028a04fc07b013d158602d8ff8843b016c10e43c181020f02111c05b0445087e02d821e8443016c110428180fe0a0213dc07f04f509fe03f827e8637187c18d44c78c3a131a264c61d0991132e30e84ca898b1874262438180ba0e020a0c0590281051e02c8146829301640a4407980ae01e204ec07b0139026e03d809a828b01640a2414380b2050a18cc61f063103d603e80f4832301f40c8418f80fa063a0cac07d0329133630e84cc870b01741c2400b874a002a2afc00522cd144630590528a030d5481644fd81a6447a27cc05b1fe513d60028c348953001461944a1800a30c223fc005185d0f660028c2a8797001461343c5800a306a1a5c0051831029e0028c1e8143001461440738086032c87b407180e202847938f711eb6076c06280731c6a0a1c117833d076501ce7b880c51eb6076c03d80731b5608c41e28e730096029c0a5816f1f520cf41d9828307723e9c067834b0136190c0cc87310d0607321d9d03704e5029e072804b046203140ed80590282051405681bd1f560ecc14190950332059c06280a70c861cc434181cf0a260f2a1d9c23103b609cc8a186a30a761cc43218f9d201211dc7cb83b31f510f1606281db02be0f12039c07b1ee203147648f5b03b6032c0218073029605b4739833d0336073434287250d4a09cc141913b013e0f5e27081ac80e7010c065807287973ea423b8f9c878b454431f87350d3e23121ddd1e900c5053669e819f1a6102860a683bb1d8e3c740508f58878703740cd818687770cec19f8ab48773145c1cb8612876f0f7c21243b58d261cd435b8308876700dc1c880668753065c0e6414d829a3b1c78e8f59056b076c148c30f04ee1a8439b86c70672493a0a6c071029a0ad476280c506760ea4716819d05220cfc46f83b302da06aa1d9c05900e621640568161028203947374291805e011c77682270522446a1d4c33b018a3b140658043067e08bc4aa8073029605b47378aa5033643640e681d70d061a1477687310e4a097c34b86af1ed608642b582b880e7016403942b583b60ea415a43b1833a066c6fa43ab861e09dc35387070ca609d400080888753076c02c80cb0086031419d822f214e1a5c398912f07590e9e31b86a2870f03141c34275861e084e1098186829b3c54760830f018a05347118287033a09d435387070ca619f41d4414d8676031418780590196010c0a68283227606640cb912f0399065e34286810e4a1cdc35286770b890536187833b04ea02ee35087370d8e493a038c19700e23c9c7b88ec91eb63a840ed80c5017638d40ce815521b102ee76480c503b6037c065822f02aa43641d581db00ae09cc8a186a30a761cc4337813508c60e147ce407180e23b1c78e8f591d3a0c3c06f81db04ee1a8c35086a70e621cdc383866f0d8e19f41db407180e205341d38ec51d3638b405d833b033a05541d7d1df23ae07321d4c0890002)) (q (ReplayFast.packedGroup 6 0x26c025819b1a7904163508276811b15241c0407580e23b0478a80751b0a057c711810507fa067405b80310daa3b8404680ad01aa3d040c480650c7e1904322866f0c9a177404583ff039d062605b803104120e347368f2f1e6e037402a834d07860dd432583c70115023678a80711d8201d46c2815f1c4604140ce80b70062023431f86410c8a19bc32685dd0116073c1e3850f07fe108c7a0408d87fa067405b803100c61aec1128f49059e0a0c3688089000e192c328808d0cde17740c483f9039e12dc7a28f370a1e06fc81a86c31d290ff60ce80b700620cd41dd81cd0d061a042ee824d22d219347a38065011649141e383fd1e8203542ec84248d77018c032822505ae17542eb8f4707323d021e1c08d0f2d041603a8d8502be388c05b80311e2a3b040388f27061e0f0c36a88b104ea3b84325863f044a022404580650506041473682091e8203541d48335059d0826028838d0dd63cba082c8b10cc2037435d8103020a075417383650412015479743c39d82057c0ce8e2282bf01d46c28cbb00e203340af82411dc2472c02683c2830f1764214415f80e2033403d80751b0a3b0465d8f15017e057c13a8f27030e00d40198ee11cda23dc8e54187817e0eec03183350c7e1914883808d0bba073c39c8e9501be478c0c3818909ce0c347a281bf065522de26e862284eb22c431f80630002000c13a48b1861e02348b691e7000e09da0afc0bf019a06640cd91cb1cda3b84025809b05061b6a03ac0711e2a01d4711815f1d81193e32786510cca177408182fb03991f26187833907511e5e3cb818680eb01d411280710e37034402182b680eb3b0478a80751c4601c40afc15f0e350a26011876d022a083a0afc0b9033a1b5203ac0711d823c5403a8f271976010c144815f018e3d043e48875918a188a3e4ccbb0d9a3b8402180d11cda00fc36786708e4f06fc393415f99761b340af8ee08d9b010c0688679a3960f0e14e837f9ffa027a0afc15f00f6034402b828d1cda05b40b98e951e86037c3f386cc851b00fc146867082bf01ec06880570332066c8c091cb1cda0a0c770816d02e6076474a8f4301be09cc3519113026a119436640bb824e04bc07482f280eb0c3c19c80751c46067405c83a880eb0ce418780d1051202ec03a8e6d02da3a5406f91f480eb010c18780dd0786057c13a86791dc20754001866504b601d205dc339061e066405d837e8e7b034487b46ab80721aaa38dc1811dc11b1e12d91cc851303441db415f83b2037401f82750d8e19c203ac103053a0b9c104407180e2057c03a814b02c205ac0aa8e711efe3a7407281bb028611dc7bc407582be3b1c7ac8f1d00e20a246d080750d823a740dd80bf0e3638c4018819d00c622dc1dd471b817e06ec39e80cf1efa21d44618e711efe03940b7814087bf03940a4428982be3c747638289044a08dc1148f831dde011c27e8f7d056e42140658e31033a1c6c1ef8f788e37031c33791350cfe444c0e791df0a2e3a740b88f7e87bf0fcc7c285490b7d0a260af80571e3a3d6476380710d823a740dd8289016a02e41c18e308767076c01f82870cc243c42d49131069214ec1c042899e3a3b1c3608e9d0f9205b4738819b0e3638c40d586d51dde0a241ef83b2851305c47bf80d300de3df445885170712073c7bb8f790cfe0d34337828920590ece0b88057056e097c7bc83b3004a409a38dc1bb0e351f2678e8ec70d823a740dd80731c6206741ef90f701a63df47bc87c9051211f423b866f1f023dfc33f8513039d1f260a1802920591bde02382b68d570a2c33843df808a011c7388eef033e1b52144c3f11ef211f47c04287807e0bb4081415f80e20a24143815e8773059c6ca429586a20dda143c14b02c2055473787291d35057e1438289045e3b1419e82951b2a057c71682b3806206741dd415f845e031419e90c11d36057c73783b91eca041c15943b981ca0ee47b3816f24023da41f892248567031406786ab033207341dd8687006e18ec7af82b307be1f22355c0cf0136027414183df05663d7c35680370ded0a5676286ab1d8a0314117833d033a0734343863b052a0aca355ce2d045e0cf448591df1d360314039816d1cde066c0e686870c761aaa485c0c50ce6441c31d867f056607341418199033a46047164663869a40b21b1c08b0b3a0222083c02f0096013402780631cde3bb47af864101ba075c17686630b8a0034083836303f9240e861821891ff09dc47ec30d066523ee0b690f6876706ec0594289850e08bc19e80c503b60a241d948f98096026c47bc1a90c4523d61cb851700d245ac0e747258e4a429a36ac28b0da91b4601880b70da11dde0a981db00c618fc88390f10b52478c898834908c61dda477c4dd08b90a1e76082871e292376015820e9197145c0e7487580661bcc19a80c310ea018a462c0cf03520f8404e48c387720e5c19a887500d122de19a88758f8218fa438c34d100f11c4816480380560dd2400c1e304191f9e2898465039e475c09a47e589da13a409a920d03111f461a683248f9f387427e8e488f930a0c04f47c183b645b43d6c2770f2f0c3419547778a760c94720473d80f61ce60dd805901651cde23e81488e6b06ec0a04733804e0842398c14b076d1cbe13986a30e5b45cc10a471d82da1c72395c6c11d611ca60dd871d81ca) (q (ReplayFast.packedGroup 6 0xdc01880331c721c7c6fa82091c920974106802b06ee1164311420987363904723834d08ee40b20cbc0350516380c06f877682bf47c403180311c39053611a807b019a053431f873903b645b4139828304ee0c3432285dd220e00140af81970411057e066804b013606640e68335065623dc84a414d846a47c4066800500c600bc33c807b0e720eca041c039010601c403a814d046a3844018815e829b3b2411a80cd03b60ce485386950d3242cc8a085dd0c8e09cc0e6806305060664017809a810700e403a80710106033406a814d1c6a3e9c018819d046a1b040cb88f500c63a847398fa90c7e03940b792010cde0fc47d5421380620e341e8806523c2022a0a6c1db061e09dc11a80e2810700e403a823500e201d401c81db0106038c13b830f1c6a00c4031863f0c821914878866f0c9a1774898819d0116073c1e3850f07fe3e9c21385d70bb23ebc29e8fac81c71a8c8b4917300c644c401b80310a7638e48048e40810701c403a8039029a038c0cb80831ce5065e019815fa4f2018a0a6c1db061e09d413b81990d46472c8b4917323e2018c89880370a763be48048efc81c70a0c14e86db1de5020e00288f8807301d403880e30072356c0a6808302be3a3a0c4c1bb0661057e06881bb00ae076c0af87c10d1202cc008802100f638440cb8ebd04b606140c441978d560a2c01d86d51cc607e40cc816d05ce04920afc1bb01a2015c0af818501660626731807b1c2206ac0d0876c82bf03440dd805704b60aec75e80b300f6384414586ab0ea205b473140838106053611481811d79020e068805703b6020c0a690a70d2a1a648599141206217748d282730276073c14184ed059e3b4412d81bf1d7a02cc145807b1c21053619a81cd0c6e1a0a041c0d103b606640418e11029a06847318045214e0eac34a8ebd2282096c0af414d866a0eb2041c1db23020a0c3974039807202b406880cd01aa34c46e5819d0106353c0a683350f82065c33f83f1039e36fc6e6850f08fa142a0a6c8fd0751020e0ed80df04260c34367832e8073076c04185851a9e01640dd8039044a08dc6e783831a6206740a681cd066a0b3c16b82830baa17641398dd11b9645041f991f2829b1a0433f9141031219ba01cc0830b0a353c0dd8059070634c40ce86d5016635bc00880250d761a3c12e814d066a1f0401c816f0c3505360e6868322e644c429d83811b7d040e26d86228073004401186610c9634c436a8d6f1a7a053406e80390506040c17382108b0b076c8ef86c1046e19b481882251b9e4504922818984e60a0c16985d50bb237441f98dca82bf0624167408382be020c2c286c30daa1bfc11281850daa06041128e69046e037401c8f0d0c9e022414182d3059e17542ec83351e1e3c1c0e683f321a91bfe37f871984b60614386c1ab11791bfe0dd805701661aec0b6817103563c243b682611e1a1dc41c78ef91dfa407c80446c38376020c38e83b08d3f004c8744585833a1b5436186ff037e1c347498eb3046e3ad42c284fd1d4e3ac401e83d107e21a7a386c18101be3c2c8ef90c90fca441c86e46ff833a1b5436182250dd7015c05986d180220ada367c335075d1b0e0c083b28d1f1db414481aa87671b04749426f802243da104d1df1ca9057e0af826f041209bc0dd80570d1e02cc35d816d035637d43b680dd04b638741d98e408d77008439a46a1866a0cc2347c3b109d3011447d426f83761c620afc15f0e3e082611481811c39057e104815f04de31ec36684e884df01ec02b80b3037e1a3c86480df0fca073c13786828d1f344c11486cd1e15057e0ed819902be472c14182730d46444c8ef84e984523a4a104c07b00ae076c10486c1016613a48d292452412177413b81cd061a42aa274c1bf1d660fe41f88eb70e56175c2c0842509b21c32104c04303b606640af809d0e320a0c0df8273228247cc3608c7b1d660fc435e872a832f076c8d292090f590626141827281c701d40ed807101c6034406680d51ab636ac6988dcb061e06740cb821304ee22c40e780012282192c8f983ff0115038e03a81db00e206247648d5b041238440718e8f09d20ce40e686830d0e17748b981a3214e086c19382370a7645f476992071da913a60ed81990342398c02280e5030a05b4112825b024a3af4173833900760a2c0fc83b5860617ac34740e3841238441da8e630342038c336864d22820a3c37f43b5808a0ce41d682371da61a3476643ad876a429a1d5c1db051609cc351917307fa429a104c1db00860eac19c83ad22e608248538ebd046e0a74769809f0b0a13f427083e48757076c8e591811d7a0a0c114872e831301d40ed80710312067427483ab1b5513a636a87c903023bca0c5c5d505a5062603a81db03121a846d58d31061e484403d819704ee353c0e786a52282016487191f3031613a46e681bd01651a8635087c91c691a8603a807100861a8447d87c90086076c73980dd0d761b3c13946bb8d461a9433285dd050e073477983350d8d1a863e480431d421b041fec225056d0626038807503b606246d58d31061e01ec13b86a32282444c8f991df1a9e016405981bd1b9a0fc41fc8dcb109637420c4c1db031206648c0828300860adc0ed82730d4645cc11290a6841308a485341899c6a0ec4187804504ee1a8c88991df11f6380a0afc1992302) (ReplayFast.packedGroup 6 0x39120a6c3ef02991936028812a8c9715641114089a3c20222320c0db01be379231bc0f320ed16c600a82b68b5306d407681488b0b11c41c24557a22a04ea2a9c0cd013d109e213834689db12cc30d44e98a46149c26c8424884f1c9c294441f8856123422343fd88560ff21ffc65b0e890ff624691b3088e1b9c3a043d789b6148a1e1c11505e90ee62f982f4876f135c31143b389ae116a097c0e7031d04a6097801302510ec626a8622875f10cc22d437b86aa0e021b8c371002e0dea1d6c60d0c2d0eae2f8861687531344219845c874f0b7418e4383886611821bfc61d0c450d8e16e82f686b310c422e43498dca13bc1a2c70b0a310a26144832b885a419c37e42d585920d1a15ac2c3068d0ace161834485230b7418c428f85760d02146c41f01650a2621684be850f0fdc337427580f606ba12dc4d3099508268b0902b069e40620cfc33b0645065e01b80c104960e4c03340e389b606ca06ec0430139022e0da80ed031d020e07982dd031d01d6068804901c501c60a0814908e605f2019c20b041a0b7c17a400d80e2003401983b9029603440b0869b1cdd00ce04580bf011602d4006814b0066356c05c83b71c2100ce0458033001a052c0418075011602d4006814b0d35020e06e80b5029643dc02180b90105022e00681670115057e7e683f11f9504162a985570c01022e019800d0296022c6ad80dd00eb041403a410789be188a082c1550e52353a06ec1611a79022e03880d1001a052c34d808b02c2398a045c14b0326034439883b101061b540b08e68810705846fa407583b636ac041830f06020412019c00d0066059c6c2404186b20d5c300403380e200340a580d10d3600340b08e6c801b00340198041017e3652020c033001a01d40388041018e3d9405c8e2d0086333c43a40419d8a39bc0c0819b1dda065c33090f1007f08a48ce4033801a02fc0194039846a429a019c00d00e200cc6ad80391926010c01f80c710ea3b3a01fc043033e324c3668ebd1cc600fc05a86710506037201cc0b91c2100ce006807500e200cc01c808b0082057c02280b511f6041a0e6c4df035d022e01c808b08fe012c06388751b95022e02580b5033e23ec045419f816a0ff2045c04b018e1cac4628712807300e402080b50762022c0af81070e3202e41468e1c82bf057c05c8229046e1f3a0afc0b9018e3912083c0b90e3d00e605a807b0072031c6e581070d821ce46a74107844a08a411b8d6f2456373a01cc0b500860ff405a807b0e7200e206ec04307ad00e60ed8181076600e43608e55032e037401f866121e216a489883490a761c3a01cc6c10071038e13082b68067003403a8033056a038a020c0b91a6100ce019807503b6003402082911b55010602580b5056a0ff436088fb1d4100ce03a81db00e200cc02082b51ce603740c08ef30452076c01f82870cc243c42d49131069214ec8018f9c81c702e471a408b817237d2020cdab0d4e34f2019c19900660ec48e5819b045239a2019c1db008200ca041c1db1b56010618783a704ed00e60cd8e548067066c739400d80ea01c401c800d008208d404580331c5a00c403186410c9a0d8a019c0331cde333c47b808281173b140cc8083033a38b2041c0331cde08d47628ccf019a041c8e5809b013a3bb414181d7006a47c431f8641220e17148ef81f91d360b9c07288b7025900ce76282350066018c31f910723be3a6c0dd86a10de5010600680391d8a01d40388f5b046a0104716803100c61904326819d06c5010611a80411dda472c0cc833907760734001872d0d0501060eb91f1217a0852006c03900ea01c46ca815f0412365406880571d8a038c716800d00820b3c0ce82a5008e064c045818502e60a2474d8f6701be477c3f391071ed219fc393808281173b14716819d0e1901067628e2d001a034419a819d039a1a0c332911323be3a6c0c287191cde065c776400d81a2096c1308eed1ed6003474d828f0076075c06e82ed033e065c3308669008216a43168651069207f40458537078e3d7c0248374801b096c776803b03ae037c8ef866d0ce600348598349042e14ec1c08f6081c7038c38d8d9481c73b1413a8d95199e1b34776804301a20acc0dd82d501c6037414383c30cc10b560cd871d1cdd0ace6ca8ccf0d9a3bb40eb8e9b218a477a13acd95199e010c06882bb06fe46020afc0710072365403a815f041308a4104415f80723d6c0388d9501a23b1403a815f1c5a0acc776825b04ea01c401c80751d8a3d6c1598eed1c5a034419a819d075e1c6474d42b38672075c10a86992062477c74d85eb01a20c0c176828f89d239ba13ac19d06720ebc4578e9b030a06aa139c5b1064d057e6ca8f5b01a23b141a1815f0d8e3bb20afc33902bd08260c08eec832f0374143415f8086075c10a8699206217ac8ef83031d360bb4071c8fb1cdd020e4658f64807301d403880390106038c0af8e11046a065a0e7c0d52221065e01881db00c618fc8b6828f04e5057e11a80e3000a49dc31f91f100c63af401991cb11ee398a071c23501c505361f98e4a81c705340af80ad03b6038c47f415f83b6038c1398277061a46c4141815f0c7e43c489886450bba1904326866f0e3e065c01882b3033a0ecc19a81cf01160b5416783ff04ba1cac2eb86c11d6a14f475b415f800a018c034815f005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e4600b902c8f1f13840d9478589ba11823c1c42d0889089e0eb82268a3f147c31147818342066c70a477d8efa0e341c98fd48efb3ee41cc8fbe882b18f420a47798bfe17cc2444775871e36c23b1c7631f760e6c7df476387220e4c7ed447fa2e6085a113c2271905002e005847e890b372c1e78d32889311241cb83991fb511267e8839b1fa90d6626e835887b306840cd8e0e830f1e9c224818707b215f4240c8750f690f6624083d90ec61dd4258848509020f643ba84b10f4e017402d8057003e003c3d787b706ee0da44658db08eeb1d8c3aa44858f4e1124240848b030e1d343c0877d095612143c1877f0f0a1d9e1b4842b102e41aa3b1c7a30eb70c043ba444988921e9a1ecc7a50902061c02e805707b212c43b18759080e22c43ad4449830e18543e7877887b3061c1ec86150f9e1de43d343d98f4a1d543d2876701f2061c24087ad0892007c00783770162017402b84ab0f1e15dc3ef87f5102a101c1b487eb07b2188c26985071f791e3e24084ab0f4a1d9c07c87ad0892122c3c788110ff6230c3f8478f8f5a1e443ef82b50b361e3a3c8c767090212ac07c81870f5a007c007837700ba015c00e87930fea15f415a877d041a1e440f98ef7071a35b23c9c4810916206c1b4844d0dc61bbc15a87950b361e4c215906a8f2b166c3ca44498902122c3b187d90fde202440684ab06d215dc3fc880b085641ac82784488f5b061c3d6859310111eb620687ac9037203440d87fd118710ac835904f083d1d9e02c8057118605d43d281870ece1d3411a88c4919708d479647678afa1d9c3ac48c5830e017402d801f001e1d641c683771e59230e3d2805900ae230c0ba875891871e9402e8057003e003c461875d06ee1d941b48db09187120425580b100ba015c2858dc4917b017445e838d1ce922f602e80571a751eae02c805710251e963d387a5030e017402b87b5080e1eac458c4dd1097105c31147a58f4a212a242c57b0aee121243ac40d0f85212e00f800f06ee1ebc3db805900ae1e9c1b487dd82aa352a3d2c1870f4e0e3400f800f06ee056402e80591d491e2e00f800f06ed1de602e80571fbe0e646e247698c1a18523b3c763081a1da2240c48100ba1de47ec44858ef610343c5448180ba016424287670f021de4240877f09261dea3b3c1870ef2185c305861b0afa16f43b387a5072e1f7c3ee85a70fc1121602e805b0ef23cf402e8057046a3712218c60d00ba016421884848f9f02c4306850a8ecf017402b8dc4830f1d9c02e80570ef2061c6e247a580ba3f820c3c7670ef2186c0c387750afa1e920c3c0ab00b608d41238f4d030e3c823bcc0b1075a142a3b3c7670f9e1de2409c16702c2055469a47cf81621f3c28447cb8c3a02ac3e547cf8c3a02ac3e587e48f8f115431147798ef2015c27a87670156204c02c80570f8d1de63b3814b096a183430a87cf01561f9421485d90afa0d1c3bc823500b2015c40ec1551aa91f3e02d805900ae362c0ac8e988f933cf47ef853d1fc11f1e75c81591ba91d9e3b384ab0ea91d9e058805d00b6142c79e87cf0ece02c428587a50afa14ec2b2848b103a17643e387c909621d3240ec05d1fa51e96055805d08523f4a3b3c7cf0f4a1d9c2bb87da8f4b1f3c05584b1103a10a43d2481d8aee1eea3e7c755095612c424590550f9e1eea398c62b0d6b1ad43a242cf852e0b3a397c72f0e61205e8278444902722dc21147f389a2188a3f3c12705f11e663aa877505fe1e623bcc78103961de23f2c05900ae059c0aa8d508fb71da42c987648f9f1ed43d887090f5d1f2e82d84228f93007c007837700ae1f243e587f310221e141b4822f046a36723e5c7c70efe1df43c1842b06d241ac1ce86430de91f1e02e80570f8d1f2602e80570ef61f1e11782351b3d1f063ef87ad8b261f6a382c6090e0a41aa384c42b20d6146437787088f4b1ebc3d3805d003e003c3db837706d23ee23cec26100f11e5e23b817102851dde26a81b28ee7075c10b46dd89be116a2c1c5830db91dc602490848ce31544338476f8672435a3b6d07104390cde19b824905711d4625c818c8e9303a400a82df02491cd62c7858d17711cc63a4875d02021d4a397c72f0ede03fc3b9472f81fa03ec3ce472d80b6087c01180b28e57187c311462f8b7218ba25dc4eb09751c9e101829e8e3f12c430b471d8bfe0bca38dc6e30dde11a238cc0fd0d9d073603d807d03991c4e3898e0507923802389c3cd079e3aa2387c57b04451c3605786ff86660d0a37ec4a707591bce32a844487d313841f446d580f601f436a46ed833a379a373c0af01021b6e19980088dab136c0d746c7810201f426886c68d9f10ac24884468d9b197437646c78866132a361c03100c51aee3e383210f491aae35585930b1a2072355c8130b16205a350c20305491a3e34786a08c6318c432346a783020d1a25ec4eb09791a8e765819d1c6d1a8672e81a11c151a3e0cd819d1bdd1a2601080af028241940a4468189d61f2a33cc1e5043d0d9e0ee824f043d07b64cd899306ce261a0f5c1eb03da1802338c1dd04a6087a336c0df221d19a61fa866e83f308ac0eb81f88ccb046417c409f819a0a6404f46298c0a18a2330c2970cb7077c13f46518ca2369411a8f228ca3092411782471b19193e1e683c91be1056e6fc815b1bc505360a68e5107ee) (ReplayFast.packedGroup 6 0x13bc448473f92260bf417d88328e37157438b449f835a06bc025812a893b10ac38d4495893e2e2c24a8878892312745c9849110f9189e385873f0c4d1276247849d1125127e249849f1115281e24c83492095202630a861b0c1a12d2252c365080e126425287828c4f181c27786268b43168460144bd885a12f20aec15d1011280621483ec93f7102c2068a5293eb16a40ba49cd8a26145c7d9499b9f6214547da492980fa01ec0d8491390b20bfc4aa44bf90ca0bf4557417f82fe12fa47ec57b203d0d6e216835a91a323442cb8593144d2346607859b145d163e26b872a83c307842c788fd22c1233658884e715f51c560fb81f5127d1bce02580cd0135163e0f084d10e5509e6268843300aa014423041e184f22ba40f082790b2227d20f0c1e104f2163c2c68bae89771bcc38a43db834e0a9213cc913097609e41ed88cd0aba4582466c8d10b3624a2313c6271336146232ec49906d2111225dc27907b612ec2ae858d11990cae2d586050c4d09e61ed8279122627340808a010cba2454195859b074a27ea195cbfb17d60e941958ba093f7286c510832b13f52806608859b146127de6088599177d245626c872a84f324540f082791226187c4fb8ffb020216341d285911432287c19589f893ef24540f0858d0b2228aa491c58d0b1e2eea290c4d90a4109e613c81e1124525160fa89448a7f13bc313452d8a5a16ac29f49f58b1a281a4f8c2c9068127be32b8607085627b6277846693a712ac3068618904f03fc41348cd8b222332489c913122927364e6859b14f9148620c8520938710642ed49238b1a248a4cdc3fb12df167c2ed4935809a028a499c5f30c2924be2be8614924716444e5491587b61c5e25d865d8cba166c2cc8a008cbb289c2ce8bb68bd3133c31144bb8b1e16342c889fe88971c5438b865d0caa0bbc2f4844a819f033c04e43db87b607842c6859915b10f6e58a81e10b1e2b52171c2bf0bc509e62c7858d14b9078613c8913122a1cac1ed82a3054a0afc1718331036e40ac0f088f885c70c6417184bb041d245630f82c312de0a8a489c4d30e55243e30585629213183c2b148fd89ba1caa25dc017205509e61bf8279097523ee0148017025523e600b820e91ef0aec15348d99752164c5d0427984f21576270872a84f309e41bf84bb850200ac815432b89320cac25d45478c0a169c313435d8b1a29fa144c2bb068d09e61bf902b0052005c096834f06ba09e42dd861f207e188c26c83db07aa270c14488f90aba23dc2a388d9173a2ffc5fd8bc51246301c602856f0b4e040474648d9921223ec46c81c9122623f449748fb839224d22aec60b0ab923e68158029002e04b41a785bb0af623dc2a3890911f22e745ff8bfb178a248c6038c0506d2169c0808e7a91f3243c46c81c911f523de47a891511f2163447b858b17da303449584eb0b56040474548d9981e2ea45e68bf51266266a144c9c3205600a400b812d069e0e9446c88f5051223da46cd02b002e00a4096834f13a623624f5c331063524ce49981011799274617d896a938740ac00f83470582486c19483429177168c2d58ba490f7182c10e85628df3168c2d58c008cfb126c43d4547950e2a245418a7314f229642d384eb081a3fc225dc42d0975112621e86008887112433e435b89761be4222427986fe0d6c13c82990a8e0afc4e8902b0052005c096834f13a6110c2c682fb12c5110e2c68ab085130a242c68b0903920bec45d42899386110c2c6890716d62dfc144810109d606746fd49d392120bec4b349d191b2264e2c68a4484f3187c13c837f2056005c4c948d991b229440e48a789327188c4c983db041e0a9a4e1c58d16e50a26080858d05122daa4c9c981132524264848b7516f62e1c5b28b6d16be04044cdc4eb06d239e24c9c57d0bc526061ea86228a8f1064104435b8c3e0b0c815835b06ba1cac1ea85df0bc60acc18986010a8e16fa4b7c3db0c4525b6406817a924b0c845a149158b1a2452490c101083d247e1b4904a8d271a4c5d4491da05a158a48ac58b1825243e6088593182d242e4908593124923fe0f2828091f723ec2c9892890f71264246887a91fb10347eb48fb8b161634495437f89a60dfa47cc58b0b1a2ff247bc58b0b1a2f22221c5170886144c7e144438886144c74348f591ea29f42c58a7e91eb164c2c68a8680e306f403848cb846a455a462c0c521e5230e069869a91630fec3be41f9806a07e2109c0bd04251a5e06386968db70314914468d81a21a3236bc61d0c3e065401490cb205606dc00445ef8c3e02c400f861d20561b6a2a2c5450bdd10c625184308087010c36b46e78c3e1b9a43ac0ff0d9d206e2bd9054902f077410f40db82b2036c09982351205205616e831a9023093c844480d828e0f7c0be4387850a0e1a39ac735101616542c98bb690171cd4607859917791cd62c587349013059c6a981511a81059626b845c82bb059c0ae81651a691fe63498b57174d1a4e2d385a31745112622486928feb0c7414b90468cfb11246eb867d1bb91fc61b5836913090226018808881bb430c09d40cb819603723f7c1df0419021605e83f301091f7e298802c8fb30c741994089816e022403147cf82ce02fc03147ad83ba088a2f7c5ef0bea17ec12b87a5a0e2087a027c04f01351e7602490f68f2b03443ce4793a10a)) (q (ReplayFast.packedGroup 6 0x1c8c30984fb0a1e1444214447f9bfe40b423e8dfb07f211dc6fc90030a76118c06980590376486c6f585b3096e271c2a884fd1bd2379c0ed851309ee08a423f8702938f06ec06980590e4116ce0dd80d300b216cc390cdfd0f5202ca2d9cdff0376034c02c921b1bd640b423e8dfb07f2400c29d855109fa37a46f3903f1bea161c2d9822917421c82463c051024d230642488458b3a2212421c599108511ee5588321153511d65598321153911be23a846f0c0111e623c847b20e120ee41d886e907f20fc42288c701fe2302422c0fb01fa271a41fc8451042040441f4c2d8ab20e121e7cc2d1d0a0f3c6fb4c2d87a20f246fa45838186160c2094bef82a604ea5eac3f90cdd20c6029812c88270f24209481f906220e4080881e941f0fe488146798cf20a92494c34f06ed22be4578ee9049a3592457c2410486363242bc31d036e0c6241dc85710b11ef60e587bc906b0c8454c41cb906a072c0e288ae906b25ec0e188b88f7b20ec41a81c9103d063e079818e888b10ac50784448f0312cc25585048d8f005401583768d43048426f892880ff01ec03f86a08c571e045f740198d8e006403d802500420044011812702561354315426d8c3a02bc040807d04d91ee61d3870c8efb15943be46ed8dda39621ecc3d917a91ea62b286150c161ee43de85670f510ee61dc861484df02a413745379bce14dc6f844cb8a16133c26546d181521b42615cd7b0b0e363a1d3c07f00fa0e9a5d2c2a52446486a12dc029087e096c5d284c498532bcc2c98af897b72f6c2cd8a14984f2c24612c593161d308e2cd89c498430aec0214a77853246024e4c51503a526b62c98a4490a71664429494d929a29dc0f989c891bb015446e83768e2b1c5450f81f11359307e1308346913f088c131467d8cfa227c45142bd857a0a9a60ec76d0ac5306e10e81e705e530662388500900700544014c1585be0bca598c1b91661304678283f31dfd1fce30e87f288d310ac30391b309de12342344b0396060d3c0044c0f80a6116a606d049180f10ac8284c0389be1182600c1a10336382213fc283061a09fa5fbcbf70492090c11b8eda97ef2fdc114823b1e452fde778822f1dd12fd62be861a924b2d9c4928be097e7066c0d08e0c97ab2f546f94bc5978a37a25f7cdf9033a39925f1c19d1cbd2f560ce8e60978b067472d4bbf977e29140f889e0977f07d40f989c48daf00d436b424b849601a25dec15502ce05ac6a94bbb84622d2a5dbc02702492ebe25b81908daf08f403140a78dae029a5d4c03100c92e9e05684249717004c5c54ba58372063a5d1c1bd028d2e868b98772971700a41ba4b8781a20d1a4e6cbe30265244606980788adf24442b78930933727344cd4b8583ca08725c0c0e522320502411c2ed02c206844114b7f808a04aa5bac35506492dc6039826296db03940a24b6b8376051a5b4c11d05f101de02a80770421104e1f78412926724cc179490b901e00b408582f4920b22e448282d512152d76329874296b70fd41f883f91fcd260e4c18a4d05f62ae20bbc0c902ed1ff62a890088f3f034c28e84228da71b94369477f8182019a1d8c7b5030e2d645aa8b530c2a2da40c387f70f6a1e7c5ae83b116b60bfc3bf87cb0afa2dac3fe43b18bde006c00783b096d31eac5b44b538f6a2d4c0c34b6b881a1f925b4c18716ca2d745b485ef0036003c3fb83b189620ec40964b6996ca016402b817496cb1ed45ad818696bf13bc0c34b5d96aa185a3ffc42b08cd1fde3da87ff09de13ac3fb4b5b8ed613bc3af4b598faa13bc3f04b558c1a2d525abc5ef0c452d563da81870f622d4e27787c496a304042264b4f837e1cac19944a78c1a129a0afc4e502bd274604c89d0875f13441d74337a34a18ec19b4b4d871a457a5a5c6990c8a018c0018216969310641e04b47857e080c1354619858202ca253c4a70c312d1610182f296870b8417a4b41840640ba59fc5bf0bb52cf614082a484eb01f413a4b3b8ec6370a59cc339067a3dca4fac9f50355215e19088568c9b06cc0d780e70c992cde05584228c5706cc0d7810f166d0f2e8c683ca8bcb179431544498c1e112259bc07d00592cd603e807f063917862df85e0966704540d94b31837e0c6a188c32106212cbe1e5918d0011132631191db035d09b613684c8965b02b42114b2b836a03b40a04b29836e41da0afc3f502bd2c9e0158027218e2c0e5b7800895471184550c5ff05e92a7e056850c93172ab42758aae930f261c1fe898a952f0c845474a95a4962552548c10f0059203e16f82e1005920160de817a8fff203c40284e70ffd2a2621784f320d52a1e0b981aa87d302641f44a83822a0be2445c321152919f6445889709e6224a24ac67d0929227e44f889589ce22524d0c4ef09d6268253ec33d06723dd2328c651049a092411b8d7c94f31cfc4a34a7381d203ac30049d189c20faa4c1c95113a2260a52cc4eb09490826104902094a302b41984a318be6185a517c2690d620992513c42d08562f524a2c94505e528862598616943b183c30087df8a5e1f7a50dc36d08c1286602a8375142f00ac1064469942611a2507c6e50c4d25160ff820500591e3e0fb89448df3128c30c4095812a1e3a2d0c6f90b4230224a2c945139d2346468858b0b221634514491389d613bc5ea470f84c61c3c135488b89d6) (ReplayFast.packedGroup 6 0x5a610c8dfb031605a210cc219037a378a10cc1b91bca477c86182188317062c6f94219818237a40348c3f1a4d05a60348d2709fa379c8d290b3026b030401f8de880d304d46f781bb036e05a46f18de500d240c48ef406980d237f409a8def037e37ec05f8df3248a062e1fc83f51bfe07ac6fa413580d237f4056818b1bc606f46fd80bf02ce04d46f685d90672086433f81d30a1e10a210cc6690cde37d41fc8dff1be607ae1aa808c826b059c0c58de3017e06f46fd80691bfa03046f480ad04620cec09a81d30a1e10a42e085d30db637fc5ea86a8826b059c0c58de3017e06f46fd80c11bd219fc2ee866f169614ec09a8df2831703042d68de880d302fc6f9816700d105a60dd867880d303046f4823900d2427491a80631be2000c5c49008829f07ac1404069818237a411c80ad014a053c6fd83f51be637d41aa8069072637c41e98b2d16921092034c0a5029e37ec6f9818b0c7e0fd46fa835500d2019c0b4802f006e37c428083d306e62cb20a7c0c1029e37a20c5d0f1018237a40c5853b0431062e05280c11bd204d46fd814f837a455c6f1413587ea314a060c0c10316053c693825904aa05546fe8ded1bc603140dd81bd1bde37ec09a8df707e2174419b41358182062c0a78d2702aa378c12a8ded04b237f40a580ad21ee005c09a8dff0b9211fc6f94135818205ac6fc81551bc604d46f9414f82ce030209ac55908ee0e12060c18b029e37b412b82551bfa349c09a86c5018237bc6fd864522d2177405f833903a627242878df7049e175c6ff83f92269093e0568428829f0314127413584fa441c0c581bb036e378c3208df3029e04d46ff8c5f0c95093e19e82510d5a1abc8b485dd0182349c0e9824f1be5094e0de81b91bc61904099424f8a1e062c12c8dfd04fa19ac278853b0ab2093c6ff814f1bc606ec0de8def1bf618941fc85b484a30aa40c5887304a237cc1298de704d6154427c897f1bd5094e0ee82530c9637f46318dfe84a3062c439825904a237f46f38c631bfe11946f585611be509f60c5863f0cfe1aa40608d2704aa37b419e80c503a6143c13e4465850a231213ec873031609646fe82551bda0cf406282b9049f02b42e085d11899065e6f885370ae903060c581971bfa095c1298ded1bce030436b4197831621cc0cb8ded049e379c01a87ce832f062c060819704961b5c6f8839b1bce37e46f987ad0ab2198c6ff8477029e378a0d1d0091be5062e0c5827d1a4d062e0b381a3031602fc0de8dfb036a37940dd8def10e602b4031863f0c8e45a48b6863b043a2e140ea81dd1bd6379c1c3913523ba37b41fc83f105060b4c6ff85d71bed079619c8308834700d48448de6831709f46f188731a4e059c05f818b1bf2119493590310c8a01a4031839b006a37f46f986711bcd062e6938873017e054c35f8dff043a07740f28de71bd600d4031863f0c8e441c31d8bef1bde068c1c3818a97df06dc62f864102691afe6938153017e152c35f800122151afe0b38873017e43fa232cd2710e637e40b484651bf637cc0dc86c51bca37f405f86710d7e00d46f34791815a1e4415b427d815a09f254eca9d1bf921ce112821d002a02b415b8872941f09246f648739a4e08740ee8c5a8d8b06f40df81a31bc5062e6fe818b1bd905a60b48df88cf305646f1454b87f20fdc6f982739bf630646fa414f844a09cc0df8dfb029e054c33c8d2684e708946f7827304b209546fe8ded02aa0cec2e480c505721ab435491130d8a477c1938de50c4a3192139cd2702b2349c6f78225026202fc0d18dfd04ae094c6f68175067e379c19d86d72206152c31f88730d8a09ca0a7c1bf1bf619e4693814f141e319a33cc3f904b209546fe8ded0b920314899414f837e37ec1fc81b71bca349c05f814f1be5152e0d18dfd0aa237ca0c5c0ad0a9619e40c541a39a4e09340d18dff1a4e02fc6308de7006a018c31f910717de118c6168df298cb06e46fd41a39a4e02fc6328de5037209346f78dfb0c4a02fc89081a32391319e0ee8de698cb349c6308de7006a091435f4c638b920ae2630c1311bde20446f6833f02ea0cec42c414f8cda053c23180370cc637c2507c1bf141e37ea62fcc4b08c600ac1928df298bb06ec0a44c5b8482379a4e4c0c302ce272262cc5c70b9637f412b8dec98af075c11490af0429315662a90028aeb0e3c2ba4c55802e0ada481c9030275314e1bd8df498a344d48ae9173000e086a626c4291bed312e2ac8df2989307641158216988f02d40688d27119637a46f984f1844600ac1c04271850a49242788270988b0fc482c44cb89961432621c8cb1bd1310623180dd043214f46fe8c3f89fa00fc6f34c3d800e085a27bc22501a61bdc27b4c398aa20e023d9c0570f6530de88b8df4986b40b41c2801711fa0ada619cdf902e24802618cdff0b8216f249fc14b0b630cf40e9429f83ba379c2d881e9987600ac0f481e7186207940f780d301a237b414f81e51bd60a146fc8df70a2e00ac61d902d070211e42a885271bfa08fc49f4c3188de40b2617c1dd04a2087a5d0c00704292a763ca8dec938f030c0334723a43637aa381d1971bf9184e6fb853b250e0fc46f98dfb242a378c23e85008b670fbc94344fb9bc6056c86044f78452379a23fcdff01a640b4801846308fa11dc29d8dfb07f211fc6f786250b6a))) (q (q (ReplayFast.packedGroup 6 0x37ec2388df901da04e4339903102b642cc1cb8645020a06346f441db818e00a4816846301da378c06c83f122b904160628b4d049637c43fe8dfc81e301a4082826501e106361188bf1045904e60768de301b2118c238815b027104160768de301b2006c010806901661ecc05a8d2702a6442a078c27d1bfd03b60828dff05ca03b46f28021003601a405980b5248a438c0788df503b637bc06c802906660c340c640f78a9a0c92078c1051bfe0fdc010801b00d202cc05a81db1bde03b46f280ef01b237cc07880f7066637ec18690df0ea103c60828dff07ee0e94010801b00d202cc05a81db1bde03b46f280f101b20a142658dfa850b49148718333061a1d4213bd02b0782134c26341db83b6041607880ef005230ec6f981050701076e00d802100d21e346ff80ed1bca0c7c1428de901de03640148027055237ac0ed830f059609dc2c38df505ca4914871818d831a0c9e25b902a85cb03bc076802907f237ec6f980f720590b2e06c86a52282438c8f9818d07ee12dc6f9903f1be90aa618d8280850b03c407780271876088c6f9827f8aaa156c300427d804e192a13dc01b0042034c059426587e60fdc6fb8df31bea0204345425580d2095c6fe87a912020b2c129cc4b0b7909465288dee8473031c61d8b4d1be20d440328399072e37cc6fe8df90a8a15442378324845b08c43bf422780d21ecc00887a90d1a37f210cc7a91bf907ee06a826100d21baa0f2c2570e59077e03482610da21eca0cbc0690165062e0378df2826f015c034872081bb1194391406f80d2037400b834d06aa01bc6fe813f01a6400409b818b02f104fe00b868d1bda03141aa8df5069a37c46fb83cf07de04fc6fc8517071218f4208413f818a16142a485511bfe37a42e5866f067a08bc8ad406f81ba0d546fa834d1be20094034813f1bee0f9c1e783ef071621dc3d98df7018e015c6f685d104920cdc4c28def00de1b2a09fc0dd06aa0d3403480d3026e04fc6f1818b88fa30d209fc0dd069a01a41aa813701a6005c87b813102f104de238851d0f3e141c26983ea81bb0e0481684711bf203746f485590aa237fc6fe8137027e37da09bc3f3026d04fe6fe87a900d2034c4804137818e145c2e38395201d0376816847d1bc6118c1c0853b01ba37dc09b80c718a104de06e8df7205a11f46f18463070214ec1f98dff011a37f44818135845a08cc6f381811bd90376816847d00ae01a406980c11bfe023439040c19bc613dc620406980d237dc06380dd018237ec0de81bf0372378c6f78641026e442c2008134826f03046fd81bd1bc604dc6938df3015a052c0ab90f71bf2005c40340c1826e349c06e80691bee031c6f980c11bd202b41f8813f02961ac487b8de7002e01241c08df10a760e2c1138a9c827f01a46fb851507e2031c09f8de3037637bc92285dd0672074a09fc0691bee0fc409b8d27018e37cc09f853b070a118c2ab4169818e442a09bc0dd00d237dc0638df3018237a41cb838d073237e46f88dfd2012198c438853b08c611dc6fd8de30316314206ec0691bee03741f78df507e237ec6f98137183237e209bc0691bee03741f88dfb037e37bc0de8de303721904063851702ae04d619c89cc81bb01a46fb80c7026a04dc69380dd1bde06ec6f18155037e37ec28a81b70c8237940608de923be2734339833d216637b40c08de703ae08a410b40dd80d237dc0638135026e349c6f980ad248a177409f8de3037a37ec28a833903a6052c099847701ba40b209fc0c11bd201a46fb80c71be631448868463044a1e4209bc0691bee031c6f98167226a45a45a680651be200bc000834d205a1b841ba846306b2443c23b8de2826b14ec09a81371a4d04ee0ef829704f504de6f980ad07020e1400b846321ee052c09f85571bc504d629d8df3018237a41c0834d1be200dc11a87be826705ac6fc4069818237a409a8dfd046e01a206ec01721ed01a609980dd1bda01a469380c11bd206048ce8de6826730ec34c90310bd648b409b8de302aa094c8ef8dfb1bca04cc09d81b701b2118c6f78df306720c8c1c2902d064e0c0c186802b06ae189417382e5020a37fa09bc0691a4e02b40dd8def026e37e40cb853b02d237cc00b8385027e43da09bc0c11bd206ec6f781b51bca01a469380dd1bda06046f381d70d3248b434a85c5026a37f40568171052643dc19c81370a6e005401783231bd609fc0fd41978d3217ac34e80691a4e065c149814b03c9065e0348d2701ba37b40c08635026a065c6fe40dd818a04d46fe80c11bd208cc05680dd0852143c10c814b047237bc19d81d30d0619d418442398296143c06281bb036e378c320833d1399086605680c11bd204d46fe823300d2349c14990f70d6214dc00a8017005e379c0eb8169042e1a542e281fb05060a1413d8dea82d314ec0b440dd8b8203720b4d0031be503760608de900d2349c09a8dfd046605a406e82a904c905a606280c11bd202b4358814b067a0ae435686af222645cc2ee81d304a637ec2898df902e2378c5d0813281bb03046f481351bfa08cc0348d27015a41f403c82b70dee37c429b814b002e379c0eb898d071e37cc6fc902d02e2400c2318de30a76037410b4135987605a46f680c5026905a605685d908523fec5d3413580d2349c27e8de702d205546f181bd026a37ec8b9818b2269) (ReplayFast.packedGroup 6 0x318c36d833504a1019e00180c11bc6023405a806f1a4e03546fb8c431be601bc69383f107e637ec6ff855900cd037604680b5067a318a052cdff014a37ea038c1d904e1000e0608de3011a02d40378d27000637b406a8df702a601c406e8de880e303046f1806f1a4e000c6f688111bce440c0378d271022379c01a808d00e203046f1815301aa37dc05a8225048a08746fe81e70a9e44d48b48238800701bc6938003000f08f411881391bce07746f44003811a02d40608de3226a45cc889866f0c7e04cc6f880031bd2443410a853b000e04f46f984630fa1000e0378d27011a02d4337863f026637c40ab802f006a379c0ee808d015602a4001802d069a37ca0abc0c11bc601bc693808d016a4402099c06f1a4e00dc099413980de349c1128231043a37a206ec66f226a442c31f9173000e2d3410d8df10a76068a060c069000605040ad806f1be611dc0be4039a1e200e2046cdf30272017404680dd1bd201bc6938231018a01a406091770e4504e604680dd1bd203140378d27046205ac27d8df300ba01a40ab854b1bfe05ac6f18df300de21c42388df1027202946fb413980de349c6f9808d01ba37a41f7838d1bea04e45ba416b9be601740018069029211f40abcdfb07ea30da078c4c1032103766f9805b00d202cc01287a9187237f2046c06f1a4e37b40468dfd1be603746f4855101e103760378d27046a37cc02e8069186e055c6f580c101ba37cc02e808d1bfa01a405987870a9237fc2c3878882af37cc02e8069243504fe01b838d0b05037609f8df71bda37cc02e80c1011a37f40378d2700d2089412e82571bce37a406e863f21e2312439140dd80de349c01a80c7000601a44e391f1072e052c0ac80dd1bf104fe6f6808d1bfa176461d80ec826f135c1b8413380de1f3c69340dd81ba378a060c53b1be601a406041058c5a191a060c05d016600941c0408d811a01746f9408d8f52065a037cdf300de37f41138ded020a034c6fb85d1011a379c11f81330dbe18ec36d8def018a0ae419a8a50811b02340378dfd044e37b408280d31bee17446178de9046604cc36f863b018104ce046806f1bfa089c6f6810501a637dc2e880c5026e0e02046c06f1bfa02346ff82271bda04140698df70ba203143d48057000614ec2ac8de9046604cc35686b322e618cc10b81d503ae379c023802d026f0d341aa8df11bea0e2c2094133811a37fc1138ded00de37f42ac8de9046604140698df70ba20302046c06f1bfa04cc29d853d1bd202346178de6811b01bc6fe81331be614f46f4853b011a04dc0f4821e826f0234099853b18aa37ca09ac0d318a904ce6f9806f1bfa04cc507813300de37f43d4806901a2240409a8de8826702340998de9053e023410e413380de37f40998ded018a1724060806f1bfa1ea402b80030d5a1aa48b98287042e1dcc6fa81d51bce0d54023802c811b02346f6813380de37f43d48176820b01bc09b408d811a37dc034805701a601bc390408d80de37f42e88225000601a40468de31be6030435986330f2e37e41ca86970e6e37ea06ec47702850306062909e811b37cc0378dfd0ba20314112808d1bf244cc1f783f104e502360378dfd0ba203141ca8c4502ae37ea037c0dd1bc603046fb80c700de0894130825904be37b46f48de702aa0cf401f869922e642cc2ee86ad03b60ae420291a480df03046fb80c7031a37b40378dff1be61524046837b002e04fc6fa90851bf619a428a867f127d01be6f980c11bee0fcc0c68ded018e03746f1815500de37ec28a90d503b5030606081fb1bd903062b287031bfe03746f18155031637ec1fc84fd1bce03146f980c104b2315c6f440c18aca1c0c6ff80dd1bc6034c0aa82b7002e40b461c80c081bb056c06e8df908ee37ca06ec1051bee056c06981331bf613f46f3805700d205ac28981fb1bda08ec0ed86870c7603720edc0c50b6104ce0c584730265041608281df1bd90636368817780d21eca0adc00300d20522082c105018e37cc19e815b029601bc6fd83f1067a052c869415b818e000c034814308ee11f46fc8dfb02d60fc486941058006145428b8c331bf503c6038806901e1019e034806700e203c60ad81e50431019e61d8ded00ce03c419240678056019c112821e80cf0d346f8803706aa37d42c28df9072e031c082806682b701a4480807182ce0d9c6f3803501aa37dc02f80b500060884112825704aa018c6fe8dff188e19241cc8c591bc618cc34b80711bf504e61fd8231018a14ec2d986131be90416324863307de40246f8864f006e160c0bb8c30818303046f440ed8c46036621284d90851029669380a501da036401287a91bfa02346f940ed80b6310a06ccd2701b237a40348c3b01da142c6f9855901e311e411140ed80d20a3412940d9814a232a001cdf300d2000c6fb80d904f6349a06cc0f11bda00a4816843d08c60e040768de301b204142388dfb027a40c40ac80c50a7603b46f18c3b177637a413f855901e637fc6f283f90cd904160788ded018a00a41c0853b205a10f481280ed1bf2120c0ad8139206219145dd8de90aa237f41cd824a81e3000c6fb802100d21a2a001c029070214ec81680ed1bc6031c0ed8dfb08e237e40ab8d27020a04e40ad83971bda19cc81880f1216619146f480650006086a0abc15700dd0416014902d03b6)) (q (ReplayFast.packedGroup 6 0xddc3d3854509ee05443aa40b189f60ec200ec0b1003a1bf43d8401d81da02c42ac801b001e061c27284f10a0e1e2c289851705ea049c2a484f7003a155c0aa84bd0ec9155e0768559003602c42788507001e061c272878b0a26145c17a81270bde3ff22a5d0990afd00762ac80b109e2141c007847f0f16144c306801d125e0ad410645498bde3ff459b4513830e017402b84b5014a1f2c3fb4507886215242a5875e89e3061c27287b50162017402c87d50c1a122421c87d709d61f82076c7a70ab202c43d886fd0862003c00d812b0f1602ac283842909ee15140a887da816301640768057177a03b40588463095a1ed40c385490a962d62076c4630ab22d9405885ef076d02c65a980ed08fe1564058855706860b7419940ed88c615641d8855b01da17bc08140ed8f16003c2ac801b025617bc055872f0a8a144c27880ec8ab7118c265c3b10eb21e6c17f877b09961f022acc481030e1ed483287f70ab213bc40c859906fe1fb22acd0650902061c3fb87fb0b320dfc3f1455785ea2d5c26b848282a700d40a9455582b23a422a7c1671aad152e02c8057177a1eac22b815509ed15262f788b7166d12f625e85990fd513de02e805900ae3a9427b8eae8a8b017445e8e7c8a8311fc05883b1205e1bfa29fc241046a3b9a29bc2291ae9145e02e80590ef1144e007801d041d141e5aa83b1125e13ee832879889ef0e346a644f185aa11fa240c4b30901132e23f80ab00b62fd4164857d096628ba260c5ff02c90e0e2688382897b164c2ca87e8892b04845508c0288ff1f1423f8495095612cc3d88b5f0f69125623f848180b2015c0bd447f8f4e1f1423f87a300ba1d543ad857d0af616f43e184810f761bf42d387b1092e12542568fdc89031d543d380ab085212043f244958f4e1edc02e805900ae007c00783770f5e0da46d8849182b23a92241c5ef0036003c081812688ff1e8c05883310f6e1e9c30a860b0f76159c19c805d1f4911f61178d6888f7059c3ee4479945216745dc4427884e3f52239c055006511c60c0817488cb3c5c11a8d9a887b417c2f9871e886716444fc44279162371a115c52b0ae208aa209c715129906860d086ec83cb0794532836514b906860d0819b1c0d0fe6043800087ef0fcc1fc83f71fc910465a8810105c90cbe05783a7065d10167e885cb1ef5077638981dd1c060f4475843a184821f3a115c6390c86194c29c83a10456150218ac20305f1063e0db8315031d0e1e29581f5070d09ce27584e7172d07ce139895103e607d44e74109821206aa1fac04700650fae074882f020221521e9c1bb068647920dac1b503550f3e0d581b309aa2ca20dac77703690f360148b6e877b01042b143878ad214e21b9c493085e139c382436f8b262b92188c7010cb2197c3a2831086d701543704359816e1b0a188c5e506210d56039877112220fb21a8c4190bc50cee58b83378b1a2c82177c8850b262222172c6cd05dd0b2e23d8b1881df03bc62e414f8be617e42ff814e81e703cc0ca42b9976616645ee42a985522ed42038be6855313bc2038bb0853f123c4f7428d8c0e14fa12dc3bd04b508f626b823c82d713640b5428782e61a6a142c4dd143509fe03d8c4e84fb02dc5d4427b85860a820b6c16d170106d60da90a884f3182c48e427385ce1e3a138c34d06ae1182132cb91173613bc5cc425980a241a212ac4d90a5103c60dc80e7034a03c2052c0a504aa0e441c48dc084ab3ee41cb8db0814b02947dd425389de1cc2128c60d0df1092e1638346848b060c25e423f86d2303211ec4ad08b908e626d8427068508ce26c84190a5102960528fd0846318742198279100108b624a8491171a223424b8bc0844f06dc198421b94620bca10cc4ad0c35085e19091b2831747f41054177831605da10ac1af036645fc311415382a60eea0fdcdb5079a36ca0eec7131d4d07660ec81dd132d07b642d8301154907a6018803b007a35aa020c0412059079e00a8027024d079652b81df94a60dac52a41dd83da07641b2898c83b7014c14a41d98fe207b20eac3ed09a640ac1f3419181ce0642067c04b019d068e1708144832f13744fb84dd124506364458aaa831708dc4574177915e08d41148d7682d717b43114163804e004c106415b808e42120abc80f05ed04f61b787848273135c29441338052005c09240e981d203f407f88da81d3245c07d8a6681bb037472b81631aa103760a881591a7d035e2738be081ab170c2e785cd1f2503065f2891317f102d60b3881c814b0e346e1409d81aa10a2046cb0900e3166c4ef406f837e142a034c20702460bda033c2f305f203a402581a9013a13740934007836e06aa001c3e7207e134c1f640018002019c6f6806f000e349a000c00300de019c04680d700e237d46f980c11bc6349c0348de9000218fc88390f10a020dec231853b187a478a038c0c11bc601bc1fb83f5014900060348de90182378c0378d2702a6019c0468ded1be602d40318133000237c480486630a76118c5dd903123c501a60608de300de349c0a980671bda000c6f9808d016a01a46f381dd0ce2192c6fe8dff0a9603746fc86ad07361c1a034c0c11bc601bc693815300ce37b404680b500d21b5c31f864722da18ec09c8deb070e01c46f741398c8e18ec0338ded1be6023405a84f90ac215446ff8dfd0b92) (q (ReplayFast.packedGroup 6 0x243c2fa86230a3e3fec26783bf007a1d44076408586860d1c3aa811902161d4c324808501520b042438117041a00ac2dd8278810b16ec1a386490eaa042c3a982f1010903b62c586cc810b0b4c103860b211202142fa80ed001502163058041121e1aac243403d9a5e1cbc383801b007a02146e4475585ea03bc0ba42a386e2188c1f182a28ea719242bf4751846a1d3e79c838d1e591d364c8898713111b7e3fc86de8e9330ac6c2419186fe064239bc2f9008a02ea145cd91051635aa2e7c3250a3e109a0e9c0bf03a5109e2e784268e5f36446de85871b6505660ac872f1d491cc66df8dc90b0e364a061c1551d49018e18585eb0c8a018c1ac80c31c851cbe1c68eae8e5b0c2c2f586450f9d1c9e0aa8d288e47014c02a82f88e430d64390838d073238f2390ce4f072638ea38ec21b02e60be238ac0371c351c4e69491df1a551c1e6ec8dcb0b0e365a381c6ed0732390a380cdcf1b36161c6f046498c92234237cc7631b8d1bb67f18fcf0b0e3d8a34bc6b121ee048c17c43cf88ae0db434b405b879e016a359d18702b60be2298c811043a0bcc3a482f881af0e9c16e90610a621aca060c0d7018114c62fe852f0a611bae3fa83468dc3181c29646df91762eb236bc3470966086c0c086328dab03e483046d189de24da060cbd7181213cc06040d79226035c06045638ac63074408871c8d9b16344dc46cb85e60bd4028901a8d8b2e545c78bab07fa2e72361c28911a11afe6028bdf179a0ff460b4345a0ca10342c98735178e2f641bf841f17d61b94273834486bf10841c283d506bd1ace22786008cd719ac17c46938d262eaa357c347068616cc19946ad82d61852104c4190411106e04d841b0a511a962cd89d8815741743c180f901551a760218075054d174e2e983e682af08040ab4697879e0bd234ac9b70b262702346c43105e51a2e1558a14855b0ab44f94687880e298233cc86707d7166442e40e987d603a444744cb857e19e2095c12b0996235233fc58d163519e615082a709f22dc21abc32506ae116a1e7c5ff079d13fe26784fe8cdf106480c43a1806a0e8212dc4d304b50c4e189814e850b10d414240c5818a19ba339c33b0ce3164c2c58b148cdb048417a85f9020d19ae02980ba8cbf2db45a1814484c72d0415d8262877b17c41de4649968a2d0410182bb029e0a8215ec5931631024604882bc8c1f183c2fe8649086119661018315168a0b7c02e80bb012f025c59e405d85020172131c203054223fc5a2820304c601cc0a787268c9f17f42f9864b8b76158a2e5c369159914c629885ca8c930df42b1464788520f9a1e7c2df079e04f4218463d886218f2320c43500b50fa61fd83e881570d84055463d88fe009c02d463b837e0cca2dac5b50aa70a742a94635916e1cd2319c3430c5b25b40dd817a8c4b08143324619a092246a0c3c2dd030e418223ac475163d184e6008bc484d30b2413587ad04d104be0c781b7025e0bd22fdc5e9040a07fc00f45ef87a60d0c0df84888bd30bcc17c811f0861007e218801f05e917962f289e10b1a27922f2c5910b362c52113c2dd205e179411390468bcb0b7481790450631177617982f502c6231a25ec2df0979174e00b809a8ba300a423f45cf8efa36c41c58dc08b9b10c42e5c3cf05e917262fc81028b8729cc09345b5809a01440d945b3815a0b4a2d8c83703ba261227fc4ff0a4914ce2998a72810f20ac4428087109116b62c688a88b0b16fc4e145838b3616345164575805615a600b820c895f05e40bd8045200d04e625781388ac302b4285455988ba00b21e7c1230ab1024e0098093079d1176607845c832b039c0ca455b826211a22acc1110059111e2cb8a2485cb10ac08082e5088d061e0c382f28aaf10ec24145498c3a17a22a2cac70a83163456243f585aa045417c82b507ea05f228ec5991575145e13284eb09e62e4a289c09909c206ba1ebc4d9174d08e636a823907ad02ae27080aa8a0f2a9454b8aca890b115417a43c9931a164c4c741dd83ba056400dc01b090a0f241e88d3089f70bfc51c44f7837612221dec5fb0bfe0ef2278c1b70359132e0958826897b079c17b4259958a164c564400f801e096211cc00f0471055e0078156890f003c3ef4483801e2872240c00f0c3111fe007890a8863003c40743b1801e486a0fdc00f0d9506c6007904c830f003c24340b3801e02ca016c00f005905fe0078ff682a3166443b412b820203f442840ed8a02158a072c2471b0102c62cd89d4815702644e881b1074a05fa02ec0990549016e007894480b30db483a405781a201e200fc00f023e2a4200ec0e50285006e0fd8d2c801f003c00e82f9003e086c25684810905003e00f86fd003e17bc00d800f0902016c02b84ad01561474095878b0a8a040c3974057803e12043aa805900ae2ef202dc01f016217c4007801b0902016c1eb8125047a016402b815d0eba1cbc02e87b10ab6123c73f405b803e120400e805b00ae184413387988163007c240801d00b6015c00d800f0c2e12b409587ab0ea61d7c05880ed0e9a14fc6a182ed1ae903b600f8481003a11fc02e805b00ae098c15d87650e9e07dc78140b1803e12042f7876b09e617a43b040ab803e1204265401f830e139400e801f05e6145c2a0401f96aa1854055801f0036003c058857d08520ec421890650256) (ReplayFast.packedGroup 6 0x1f4059400d80060d1c007905506ce18542f691cb06860ad482282f100a2052c82387d9070a00340208426801b0d0c2df863b066a0b9c3118b2d09a60f541ee80df016e1cc40068967021615c42b68c0a82173f7c25c8d62816f08d44b3810b0a0202dc4658ea482170e4c37640df9d7e037c3988d8b0972361206fc0df061617ac32283591c41037e1268f3e801f000c00780bf8d4e0be402282d50921003e001857d001d019606f8d88806f02fc0e9868322d209f403280371c3d037e799838d1e9500e601c88e3029a0fdc5ad819d1dad00e601c8d2b1a52037c69940b9846a1c9418185eb0c8a0d64715838d1c5d00e605c90d2801f052c001833505ce1b5c2bb800f05e640bc17c821b0bfe17e42f982e105be1c3407c811909160d0c0b787a5005a0ad41a3831f0626063c16685d50bb2026c1c280390d8a0cd4085836106e2096c0b18ae9089a1b8c3778187045208d46ac8d451ae2304406fc0df02d1061e4d289af137a26ac21584e720d5058e4b38d8304823b7a085c0eb15d209cc69781e91ada0da4114828b128500e61c285410b1a00e2007c34700060b0c0b1847100060b0c36b81870aee03e4028820d008200ac192810b05860144106802b0046058c2ec80a50c2207f45b78623001e130c81141fd8586472c1f3871683ab360c1cb8f38830f000c0c382b507a506460c8822f046a368a0c8cd89048e3c7a0c3c347030e06440b184708323000c2bb8187211201440b7820d00821fbc1a3802b0baa17648e58335064a0b9c0ea83c100c61634219406380c616340c8406380c600c401b85008323006c56a4187856a000e001819103fa061c30a85f304961ac417941fd8322000c0c3825f0e6d06460fe8002830f000c27f86a7000504be0aa854e81d71d3c6c140038d86000c01ed0170c35000e01e82f30be618542bf803d00060be405d801705e617cc075403d800600f409786150be61772097c003007a18442ee857f05be083400b80eb8bfa17e42ff85bb0a6d00f601e88d9040e000c25a80eb0c2a41542f685f302d60bd41b881270052173a075c2070c2215fc844834301d60ddc1b583530c9503ae001820701d60b74830812701ce1baa07ac8a50b32221a075c003007a15fc84482070cbe0d1c8e580eb102621aa075c003025e197c01e84b5024e00a407583330b7606fc13c82770bea3fec28f886b03ba2b62001c00305f203e401e80f50966042e1a1831f0d8903d61a1831f007a12cc07c848b0d7e164c1a28bfa8083285c1bb4003807a2364001872306ee0d34020803d0966185484485f305ea03e41a1831f0d7e1a542b985c51b8d01060018723007a15fc1b88377005600a410680f506fe01042fc82f1050211c4151404186ee0d3c259860b052a1d1c3c0867b17a613d2001c041007a12cc30a85f305ea03e41a18347063e472c0c886c5084e000c39a404191a215fc02080f58c16081c30f9061074e0b740858343030e121c3008347065210fc07a87f48083422425980410c3a18841a186d90a9a472c005856387da4582020c57f2112081c2b180410c620d1a25cc4b917a518c617a82e108e30d0c62e847080830bc402045638c16158c17a85fd0c95158e0858343068e0ccc2dd8563015e121a2e3cffb06e1161e05d82f88a9b093c19945178a4e133c54f43d38c5a0f4c19f45019c5638e42c38e3e89ff0be40228491970e0ada020c54d00810f4e0bd83d312d900f632483b5007a12441a3861b0c2a17b42f982f310120bd4028812701ce147c82a85b90fea18542f982f30cc2415417a8051024e00a41928809102e0ed41a1833302d613fc1bb83bf084e255c232c4650c61124619a8649076a00f430a85f305e60bd402880f920aa205c2dc814b0dae0d0c1a3831f2396064424885010a2e1f44494813b0c621c043838dc90b8e26fa318c701046e1d2228bc385084d14062dc86df0e9a378411b8d8e89230c7c02880f90b720b9c2488517208a14022e2c24d046a3cfa28bc2e7052e140628087d106ee0d3c381846500621cb2280c4270a021194390863106151196126823508ca3d5c2c38f46892316e436f874d049a08d47ab41918842093c19981910fe90ed635981fd8d4e1c7201ec649007a15fa0ebc247048208d476d403b848208d470b8ee31dba3aec0ce8212807300e40f4834f0e920ed40eb822906161ae435b85c5220e07f401d8712876b35bc6bc85871acd07a66978d8303d235b40eb8229076a07f201cc273069e145c396830b006200d435b8e190072385a139c7510e5a00c401a8714807b00f413985bb0d55018e3a881d90922018a397c7510d9b059c39646ab85f202ec00b82f30bfa17cc2fc85ff0c9214de3b6827884e716ec01e82f30c920d0c18986d704e5145e12082351dd63b642c38ee084e70bcc2f985fd0bfe17e460e85010eda063c817863b099a14da132c51704ca09cc5cf45378b160304366853f0a6e1d2201ec03d068d15a617a80858bf2188a01ec6490ea602142dd803c822f1634442403d8686422408b803d0ad20bd407788130b1622022b4c2070c16185c25a8127005209e42fa8ffb0e69045e2ee85fd05be15a413c403d8c16185c25a803d05ea17e40778ffb1026162c44480ed8b32229a01ec297040e0a0c30590892396049c0148377007a14042a1800b14e500f63058617096a))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec30740619036162483285dd05ba1aba02ac07b010202a4323403b858617bc0d8402fa39602741f3402382a2000c306861502d2008c017857f00060eb4306861501be0df416e83430d5e0ccc10380af086100be0a8816902fe008e00183ad08ee183430a858920ca0be405d80170702206c2a8834700064194817858905f202ec00886af0902012c017866b066a0b9c1a181b700460f24210803b02c62b2402a8aba80471084011806102c6036c39387dd07a20032011c42103b2008c3668db482d305440b48187031e0d1a0cbc59312c5063e001858920ca063c16e906100a2049c07387f4831f4224001860d0c2a1624832857f0c46138c21c818f0912140c37f418f8c9e1b2a0c3c16902ff000c30690990c2905a6001860d0c2a05440b4857f05e617f48328589097a16ec43d41698b12419417c80bb002e004417985ff097a1c3c163860d20ca02cc1e0862309c6140c2448b2b0999058e6b882291b0d0546001860d125e415c2c49065068e0b0c2ee87b90bfe0b8408280170aea1f9a082c2c303620e042f74065820a019208fc59915b9042e31b81aa81bf150c237406381be018c1cd838f072a36d207bcb3b0ec61dd437c40f39f2a36a41c68f9e81c711242ab802c81bf018c06f83910712375a06fcdbb072e3f12011c023080e10344cc4023936210244ca40038006008c35382f88007008c0018115023e461c066c24b21ed008e001802301e6038c06f80f7096a042c1a38151053a0334169825d02bf18542f6810282a3000c07184e1042a0d0a07bc6a1079e1252071c00301ee05441a384db05f216d407141518006047c07b8343068e136c08585530429042e2e482f281ef000c06f80f30cda12d2079c61b0436008c80a854a816f0da4503406380c602dc1c5838d1bb902de6e983931fd9008e01180030e46415c05b837106ee0d1c7fe802b069e088c00540b7816e04842b440b789be13841b8402381e6008c00180df20ae125425a82d5068e0d0c11080b7169e1492079c0230006037c24a8239045a12a431140238006037c26f84db096a008a06fc11501bd008e30d8bf501ae086c00183f509b6138426a84df0c42043c08f8343068e0ad416685d90aea0834220802303c603dc28280a504ca00dc39c80b48037220443b840b10f9000e001843d00361a5c12586b281b7036c45084091105035e51882f480ab102c561401b8006006c26b8055010a0bca02ac01b0006054402a89f1059205a202ac0d702a2000c00d80f30216015426b8a190836057a079c1510036035c00180f302c60d040b4c3cb076d058e2ba866f02c61fcc1df4163a112002c1db415f8fe60822079d1cb068d006e00d82f30bf2000c45b80d70e2d02f617982f90bf21f1a01dc241046a155401d40b982aa353200dc15120ae006c019c57d04d1006e0a8905701ae000c21e801b0c36185c2f685f30cbe205c2ba88b705ea0c94091837501460ebc81483bf02c6029413280330b61006e00180f302a2415c06b8575064a054406b816300061844118801b0a0a099482b881712ae00ce6e282351e79006e3088417003600540f1844f0065006e30882310aea042c20b88b7077e415c21e833505ce0834091804d0cbe205c8308aa30cb602e42e0801b032d02e607581590171006e2828dc51a5e006c0af8dc1017a105427582a882c717641a3415181ae2342085c05508ae00ca06bc00301ae042a030c061007505363a88d6c82170bcc16f902f167a042c1508313067d042e17985f9087a0b04033862281af0ad406b8003087a098c2bf810b0c35045e36f86928217000c079d0830c2a188c2f9848481af000c06b80f3040e080404085cd069e05fc25683b281e7035c0018201040e02042e6834f068e0b0c8e582c101e61fcc8b040f389ba280206dc407081a222206bc3470006182c30b80d708ae114c2b440d7a396000c16182c1087a098c3058617095a10a43f9853b04020874005862301ae115417a80f3000610f432f8505102619f406d810b022e08d408cc9670b1a20f208bc3e7003635846a1819b1051042e3098d8b1e6a084c71440db9e9a3a1c6ea80db1d7104160828d8707223cc2082c3970712360207ac51f0c35030e6ef82351ea902fe43f8593110100e608281f8801f08a46c5400d8b962b52001c00305aa0034359800d001e12f40018039059209ac2bc889e8073003c01c893280c73f247e083991b6d00e6007800d00060cd4173865f068e0d0c17982f90cd617542ec85310bf2063c05d8623002e00bc025821b096a146c2bb83850a1e136426783bf007200dc0ee8aba807303ac397801b1ada00e411481d90185003e0068003001e0b540ad403782a221fa007c00f05ea17cc30a800f05ea000c8308343031e0d1c8e5800d0cbe204c15a85d9017e00dc31d8526806f0bd42fc83470c463fec28785d90baa17fc1a1831305aa422440982b5066a0b9c28d8577070a00cc23980f5002e045c13b801b00c600dc11a8836817f12d4116862b105a1644410400f80060b5400682f1056a1772006c003017e003c4998003001e0ee416a800c81bf1d541a1400d801e003430d40b78832147c30e91610015003636b816f00060d0c18f8347059a0ad482280f9001e185482a85ed06ce00343a686c5167e188c2eb846507aa108a006c003068e0b341a1800d036e) (ReplayFast.packedGroup 6 0x7ee27589a883f314fc6ba41d783f2075c23e8d6483f308ec11482411af907a6099827083cf16641b48a5a83c70da40ed41dd8dc61cec0e641db893218140e9c4ef1819073619c91b283831ba432a86390a720ba42db41b1880e281a0cdc499085613bc835418f8bf23ff2089c2ed089902560898094831b00ac47c417f8b262c920b4c58d1491049602887330249058616d82e482af00643594059886a01620a7c60704a5048616d8952822f048408b4029918200a4421412f8b3a1654519412785761b62091c5990b36275a090c5990b3624ea08bc9410b3a265a016c1570059013602685528223006410f881718290416572859315d5029e053810481b7166c505400197e62f8c000401b81b6006a082cbfd0b2e287a079c59301e3166c4f340ed962220d455740bf89aa18da05ecb2b13d606ec18d40bb966203c44f540b98632215c19840b589622fd2057c16102ce34e2053c59b0b26288a04dc16102aa394a048c80512d901f60a2815c80bb0cf47b7401980ba006403e809b1ff5006600c8b4511a1006602e85c90031017600c805d05ba2d1438d405d803201742fd827509c20734053873480bb0064048805c814f2fd449780a702b1017600c873500562344101805c814f17cc1e140a39ffa026e2f6892e81232fd449785f307860bd4090815880ff063457d405b979e165c506401980322d040514021959a166457240198bca080c10d85e5168a17cc49780a70b720064312807d00fe18f418a82df040601ec010819516d2024416c85f900060cb424584ab02e605bc3c081c10c46026c02d82d90916026c2fe85ff065a0e1405783e3174902be1af80f2814f006431285e500fa0c545a282df040601ec010819500060cb42bd88fd029e05cc0b7878105420a9413381c104fd026e165806708ea14ac2c980c1124a289c382407d8bca2d142f9892f0e6901ee259821a80db0984153406795da2aa41908a9280b7099408b8fb6805f088c13340218172096c010847e8053166c42240198032019c03680290b0e080c00c806700da00a42c3825f01a6034440d85e111a100a600c806701a6000c039807d14a200941db401980fa000c00c82dd205e4184102802917ea163c09380e713d602b459884e8805301f400c82dd20c240bc1028b45095a049c0739046803301f4001832d0052004401080af00f6006409384d7095a1bf42868522805300bc0148203043500be02d8029062a080c05d80170cd62d142fc817f000601f437e881b16da0c94017809a810f0bbc01bc59501d900a603e802905ea17cc49785f91ff6025a014c07d103600a4468857d0b0900a603e881b0dfa2db4001805b065a025c497857d0be60bcc1028935024e00a419280870a0e061c01b4087865a04147d28187014e021c71940a78ace16b204dc32d017d02162cc859315b5016e03e808500b6130417a405b810a01f426b8003065a0444091809b08b6016c1ba834f0012188a04dc5ff0c81016e1b6805a810b12b403e402f8a3e00ba03ec003010a02a41d3832f00ce01ec00c8689015e14243ab8187016a1aec3e686810fa501ee344807b00fa204c41d868f0e95021604d8203010a2d1416e816902fe196439a408581362d142f9861701360c5422a80851689026e04d8bf511a1026e04d815911a1026e04d80a38006089a04dc8d117ea02f40ff82050b9a026c1428716813702f40ff82050b9a00a4468800308ae115405391810146026c84a80b9083a05041f2818f207e00ba053c455000604bc4618623065a0284053834b033a1e82097c45508ae066a082c83b020a04ba0cdc3ed0e2d063e1968507030e216a05fc507017e061e0b381551a9105fe10184cb0af22d1a0b4c06700e6058e06882a682b312d4306892e820b11d42b382ca805f0cb4079802f1075038e59587290635033600f88408173096c269826d0059025e04b85970b2a164c4ff409788f216642cd8a02803f165c2cd88a68007007c00140678d6243dc030c04505f1007e2fc801f0d4e0bca001c01f00060ed400f80610d4e2a0a030c7b90bf6005c066801e80773d441178f8c80473e2c1178f4e8007007c353801f00060be417980450be617f483285890b85007e0018023007617e43b482f30dce01845a2801f2112019c15a857e80cf17d41be924d1211018601d85f905e61b9c2f685f700c224bc2ba9057125e000c082834680c3000c01d85f90ed20bcc30f834704ba1aba01dc03b056a1ee4011800300761da400f80610052005c21d857f09060df416e860d068e0d0c37f82c103f613da00fc5e90402081c00f4061804617ec10182bb00561c3a02ac86d0083164c433403b80463ff438b402380061bf4011402f82b202e2012c6210c3a002458185628047000c83280230bf20bd4179805100060d1c408800b0b120f3409340238046009415a80030c1a24bc2c49065005e0d1c001860d0c2a1624832892f0bba17fc82b87b906fe0b342ec803b020a40fc2e9402f8e460104335402580060094306861520ca008c2bf88d10c46080c47b809100cd0096001860d0b124194011806106fe009417a82f303b6079c103805501c614bc815802f068d0096011800300c20b7416f8025040e025a0a8c89d0b26226206fcb050b262bfa040c59316110096001860d103617fc3b68589010200941bb80548103)) (q (ReplayFast.packedGroup 6 0x3f641bf8504833f2efc4a3893903ee258a0a0c30114f103d60f989bb145607c4540408b80b21562042d05500520b2413485e301a6022c2114037805200dc04280f5097e2abc52183010032258207ac029010a03d415a8c2681eb00a40468085806e02140a080f4833b166c49c40f581ea2ac400c830112c5057e4b480191495050630a85ed006e0214014859902be22dc40441238b262ada079caa90602256a042c003006e06740cf86150c1a17b42c980f3056a021457c40f38b3600dc014818501e6048c16485e3083a022a042c593056a021452588b702822baa0e1c4fb12ad067e30a860d0bda2bcc0018a4502822b9408381c511d5067658c86150bda00a44048599116e2b720cac59b13d1050624d84ef0c0e05540a0419195720bf41808a4d003225aa0afcaa705fa0c0451d801912b1050624e8874823328fc00c895c821f2acc0ed8aaa81eb291417e8ab0806f21ac433803710b621bc12888610052219427786150c1621a42b38230806f2024014c10f0d5a00a40878219006e1ab443b888506e2164c07a8888806f04641e3810f04320dc401b80f50b3221fa07ac4a70c2a182c1c280f50bc6109c15f805681eb18542f680f4806f043c01b4119821e16742cc8848821f129c087815f0432415400181290232238447688e511a603fc1c28e830ace23aa08cc10f02820b5408c8c288313164c5794119821e41540a082d5023204ae58e85931625046608790550006057c10c8129025603ec30d86150c06050416a848b070a3a0c2b58aeb0856046436741418432043c00180fb20aa04ac0af81290c2a180c30d848b0282291c4a3856d070a3a0a0a0c2ff12ba256c0a08718830b24e417f89c481f703f407d8a3c8257057c001812904b204ac27d82b512ae2754164826906a201cc1fc8aba821f057c30d82190c2a182c2458603030a00640c4819106022aac55488df15722acc08787190dd2194c2968ab4832322b40e18954831307b44ab4185830a0bf40e188d2830b28dc5558aa910ea050621581198dc61bbc0aa846a821f25542b68ab281cf28fc52684f31481032603980e681573e941398f9e8117415c4978bf50afa09a42f8815921ee1a6c09e403b885a02aa01cc189007609e408c808b1b5a059c01c408b831200ec13c8119028200e6419811502320b840c4803b04f23ca401c8dad02da022c7518955115a07244b080c90a920652064cecb0d461b0453b8f5c8073046401d82f10076062413c811905ce0b8479480391c6e0d6432285eb060d00e68e586f31dea0a0c01c83a081170464178403b85c2046401d819f03a206240458115021e20ec5de83ad0289022e0c887a10192362412081671dca20ec8e5817b1c4e022c0ce8ec2819308a411a8a8d1ae619846cc830f1abe022c5de817b10b100ee022837903a20b840b6804505ce061401d900705be3c7c7a58e9701920a441f783f31e8607ac79d42df830a00ec173822f1d3e3e1c063829107de0fcc7bf8f7b03d707ac16f429182aa42ea0e8c1191672474c08c82e10672067e79482351b59062608c8291205e04ec08c82f10232067c7b982e120c20c34173819102da2ce474f815503120c8a0cfd061061a0b9c08c82e1167207444aa8191045e05b474b819f02aa06260c486c883a30b8408c8b3903a23ca2178cb3912a9062633a8304830b092411b8f1e82330624196906114a204640c281bb075a203208cc189065a04648178a510dee05ea08cca51065a062481782cf20c2014417090e90e522ef40c88118859f0b3c05c418994a20624177c3ad056e01e4009804505d331740bc42df9ea608bc7c74189831205ec16f42e1a02a088216fcbbd05b31cfc42742d7891e080a147c5150ffd031636d80c50d51049e093828e825704ac43c890d01f62952162c8b3129603ec41c40b985ba02e2156c49720d50aa627786b505190a9600a8bb684eb098430d41d583aa3cea10ec4b70a09009600b802b004a087413a800b165d009630f8043056e034c84580248547216c17f89568543136c326429f8966288430d860b0afd0a567808eff072e35b2145c237049a35fa0a0c14b0282461c04d40e7836606bc0738b7e828301e484280ad002605020a3c147028a02b434f428587620a9207bc38101ed0a06215860509de123414687410cee119a13fc32d001109f605682d684f32a544b5426d84da24f44bc82af134d09b613682ad16cd02ee05d852684ef187c196800904eb0e942af4273873236a203fc49700fd09c62d28079058a0a9a085c019230e169403c827106c60bdc05684d5021507f60fe897c84e316940d9426d85621a2a0f4c1e9064909ae12f82a68423009c009821084b726d412d8a7a829b09ac7e940eb81d60532135cdc5071a3ef2131c1010409096e17d8b7884a713bc11841cd89260732122c4ef03f310340fc423b9426151a118c60706562d742964227870a3f6210bc29f0e8a085a0e6ca890cae073210fc5971455066e24c819a842b0a7c0e6419b89de0a7c0cd87090e8a1bc4207840123661b9420f81010edd084e27781f8841b165c50841f98a320ffc2a341cd8e8a0732074c83f0b2e03a2075c22901d5003e0fc853f001d08261178f9083070c84275824503060c42102c33907f907fe48f860903fd07061b481c08407247c0ffc22b0dd107f64bb836912e5) (q (ReplayFast.packedGroup 6 0x3a095c2f70bd2020a084c01901d503fe075884e81e3000c075c0eb029600dc078857d0af604aa078c0f101d6259482b819712d103ae0a580ff05fa050408486fd01d600dc2b280f1027e05344b5895d12b61c6437486530dc2259a0a6c14b05fa042437e80370afa053458b8b1915e608ec2a48afe829b052c01b85650a56164c5928af915d6181438c842b0381042601b84ad001e1cfc2be81088283052c01b80eb028215f40a6415f82fe2c620a6c1c5184d050607580f1038a258209fc14b006e070c2be8258823f2abc1818b0881d7052c01b80eb0afa03fc17e8109006e15f4361411b832a2c62075c0f101d622b408d89630b360ad40c2411b81d603c44b5853b12d2169c1a1862f1ffa16544ac410986162ada07fc0f1128e052c01b857d135a057a078c2ff13262922075c14b0281030630f827e80fb01cc0b190f680e32e8c29140638c122592023c4430fa2018a010c2a7008e062a007c0210006003c15a806598462912010c003001e29142c98003001e05a453f400f8042003c03e816b202a0eb457c8aeb15922c5c2478369070a3eea010c00f00fa05ac30d86170be240541d68ac907660ebc28280c120ea046c210814d06f600ac03280211bb63fac7e38fe9046a04fa010c02107220e246ea40219f860e5c6dc400f80fa0b9c30b85f1202a186c1d6857d00e203c40848021045a117c1d7811b0dba1a440998505064a08840eb800f0bb203ac1324021821203fc07881f500e2186c2be807d05ce008430b85f104720ecc15a82030252082c7338d3707220a8a084c0ff01e207d4038861b0afa01f4173822b0042185c2f883ad021208e41d982b50252082c735410985460bfc430886f10ca16640cd885d20ea217a078c0ff01e2186a07fc61b0afa258c03882ff10cd01c615a82e70c3615f4105819f00e2047c80a83ad158a2bcc07f8b0880e3047c30d857d05ce40541d682b5041603c4038859b03ea27544ed80ff89260e1478040f18afa0ad40ce40b195d2166445b8ad880fb03c4058807d0c3502c630d80f101622b141d690150fa215f415a8af305ce082c0cf8867092e3c02078c0b102d62c5a058c16b016203c4144816b01620eb457c8b2506c208ac4b483870e221cec59085ab051a2c3c17f810910d902c615a8347075a186c2be80ff202a1f44173820b033e176414a80b08213186c1d6810901fe02420b5c2bd0b8209640c48617045609142c98b090b2a05ac56a4189875a062208dc3470f2a117c1a3811b04c20de2015c3250056088a115d0150cfe2c4a101c11f0c3615f402bc057068d047e30d857d075a0424048827b099e0d0c54f82ee8213405430d83ad0a4e0d1c333863281ff01d41a3407d8afa01f207dca6d0b2629aa04fc9190b26246a03ec3ad068618cc1a380d105dd0086010809f00fa03ec08088f10c2e17cc07c82f50b260c3a07dc0fb0042041204fc11f01f6008408483ad0472027c56f8aeb06262b8a04fc23901f2008404f811f00fa04241d680ff10c20a04432411f81f601f401080f9202a2b9c08080ff11da027c43440fb804203e430b85f1202a23bc07d8ad70b2a2c7207dc6170be203e4477823d004204241d68307101616541788ace80fb185c2f980f905ea008452586170be60bd44d640218c2e17cc07c82f50c06405430d83ad0afa008451f8a47128e28e4522807d023e28f203ec61b0afa185c2f982f50be20eb4477845f01f6214c5c5877100f9008630d857d01f2185c2f883ad004223bc22f8b8b01f61dc40a2815d0cf103ee30b85f111de117c5c583ad05d1008608480f90c2e180c2f683ad04062b7c55e8ae500423ff447280fb026208cc5718311092611b41598657063e1d148d940218042080e30d857d0c2e17cc07c82f50c0617b480a83ad040608ac567859915e508ae30d857d0212185c301901504562c4c2cc8ad6845708ac18ac51d158908ae080822b11d62b5411c81b1161108ae247842b0a5616641b4895904560bac2d7420382023ff445688ed11ce0c3c470811f891e0da410141098c2e17cc07c82f50bda17c45268b1902122bb4080859911e63ff456e410991de047a04fc6170be6186c1d683430c5a0d1c0bc82e904c203442d481bb002604241698513013e1f62140c0ff01f20a044368343063e156c0bc42818b4e0a0207dc6170be603e417a80fb062a05e442743158c2e17cc07c82f501f604040bc885e8627091455e42b38b26166c57582b313b10c4627784e715da0ea4583430f948a040447542e985d20d0a03fc83b00fe141a186c3010617164c55842af92760abc4ba40f381e6217a072c0e51b3a08d478c40e5845e0392171c57d05c50c1e569859916110c162c68b0c8607309415a807083a3164c562840d0926074458a42f18b262b14122c49304890b662d08bfe858b006441942bf90820b9c01b857d056a0b62156c57d057e0d42042c57d010903f616280fd01fe22aa11dc42f09e608ec15642e18006213a0d8c36503610b7e59391c3041d0a462fb83bc85171bf413dc4b30a52148c0489007095e004c0de814884e712cc11c4271851636bc11a8f2a84d3056c1384251902e13e413d424188a60dc201dc6e50df600ea10cc96103e72abc17d8a4283e30da411541eb83d615bc49341eb8ace15ac49541418e7e050451b41d18b460aa202cc059064a) (ReplayFast.packedGroup 6 0x199202cc317036900ee1968a51059d008e0f381de801b00ec0068023087a2af402c807911c22b2c0018aa520ca2afc1bf811d00f63fec5618205030603e48308a8e80f7000c2f685f904ee185c0b982f480f3063c1e14059801a0c5201dc023001a000c0f64023801a00ec51c400d8046143c02c800d01d61bf4061884f09da288425985650be2182c0078a47146e28fc52485ab0dc208c432984e501ce1d0c2678629098a0c8451a858b03c2292a006c003004601fc00683b70b8d003603d814d00f2003403d90610006008c37e8123044a0c0424b8039095a03cc83082dd01c6000c558836908f501e603d80230dfa000c112804300f209bc842918702b61e4c0568017021604ac1ec88250602237a03fc2250171003603f8225000601ec01184ad01e6122c02c86fd0246181c2a48277023a3fec2798c0d06ca003205cc0c1004a2dba03fc003065a008c37e807b044a185c2f8860b01720ecc0b287d1007201fc11080d48173008c30b85f300061bf403d8123044a0344079407b844a008c03d8a210c1612cc37e800301720444087862d144217cc25986fd063616a40bd410f80461bf45558a210c160164196888b070a03566d482351e4902e6112802300f628843058111017101ee276807b09fa12cc37e821b0dee145c14540b98046288430586fd070a008c25984ed044a02e4123823503aa3c6c2ec829e8173008c21e84b30006370c6c1848f045e08a46cf8d6d01aa04ec05c40d5865a019c6d440598046089402c8003032221bc37e8a21096610f457d85f315da0346247803905e9016601d8a4c804700ec02c8a4d00b22c44001819110de10f4576849900462c9482b8b1f163241941b481ff15f5016601180d102be10f402c8b0f15c6415c5858605161241941b482d715e10166068815f087a016401180d5156e2aa4558905706d2419408740d581a2057c06a8023067610f482b906502c62c4c57a8ae702d7077448f4163a0ca10f40b18ae5042a2bca0b1c43d06fe16645668acf001a076a0afc0d500b205ac180886706fe0faa06ac05901aa057c558858d1569057e180814d90ce1634435412390c20c0455540d5823a0344011843d01aa2c3c571905716161814584906515e205340b140d581a210f408e8059004613ac06a8ab715d612642168a5915b62c5c1b4865d06b61b941d2870b0b36072428c89e707d223c206ac11d01a2016482b843d20ca0354579858d15ed03967fe81c911cd035621780d516262acc57381dd0cb9035630384931512073437a8aa903e22ac2068c0590076008c0758a3703e6213c5259057148e41940688a3f039a0472068ca450b320dfc51d40598076008c001800f01d6290c4278a4b095612c482b8a3f147a291c0f18a448047008c001803b1359008e2b9803b00460c340204023a0ca008c305871f0b82016404089ad057a164c5588af315ca085c10286d51535016600188f48047089411080230006290c5268059147d008e2e082250afe03443288bf70dee16f406980d5004503462e0822505a209f41c285c51b8e010c0c080d1050901661228a4680770164091803b16320ad40ca403b85ce0164072803b02be2b142cc837f1575057e061805901ca02c4832812320ae0bfc0af8af315ca066c589415f8186016407280b120ca048c82b82ff056a160c2cd89db03362762072c12320ae016417f82e7044a216c433815f10be0da42cd88410586094413480e511ba075a0afc2ff006e030c437856520ae21a42c4886104a621aa091c2ff00aa057c06182e700b200ec058906504b2048c58b8af315ca10340d88a0706fe0032091c05901860b9c01d80b120ca09642c98af915d606c41bf8ada80b30bec558812305f6030c28782250e7e2ae40bf8aa51562262c17f9057156641945558493033616645548aa7096201620bfc2fb02d72ac42cc837f154d030e173822501861cfc10c816b099e0a2a0b5c2fb01860b9c11282190dfa2aac39f8a21154a2ae408e84f30c062ac40b18aa909ae0a2a0b1c48f047d030e17f82e7018600ec432800f05fe12cc433859310da166c15f40c385fe030c43282ff02c60dfc15a808682c70bfc30e88410b3a3fec42e40c3801e12cc1bf8306816312c4007403b801e052c08e848b0186419425884b300760c14584403b8aca02c412c8c2909ce058c5728b17081a12942cb851915aa278438586e500760c3c82e41638b260cda058d05702c6139c0588a3d148e28e43b38a44816302c4562859b056a2752058d05702c605ac5738ae50a560dcc16d8a930b1a187c058416ba0ae058c0b58b1303362c620b5c369123e1ba42cd8639070e0ad44f14163957e2bcc57a8a3f15be07d41b4852b085a12ec29c40c3823a419425990550f02058c11282210185058e466814d89d613cc57840c3829a08dc11480c31e2505367aa8243049a09247738d8b03023c8208ec0df023a0506007905716022c1c57f8ac1000603ac4319065096612c45778afd03c62b8208ec14110c62bfc08e8afd029a288208ecaad01be415c58082fb14822c1c0a0886302c617cc3068aef05ea03e408e820515c1058e57f8b070e3e2b84560906506d2076c577414d8bda1664568814d1ff62bf20a6c14110c617cc55682fb14820f0c0e488e882830c0455640c381863d540c082088043010c010413f895a)))) (q (q (ReplayFast.packedGroup 6 0xb41968083008a1a3c00c8049801a22b2022c02d000600640b1402d805a01244e980448093012c024843d20c2005e07c801680930124006800300321ef2025c02d021501268318045805a00da01dc577075a0e12016c03b005a418416e80e320ca418400c816d05ba038c2d4810e807700b401d804502f600b416e82f320c201440018019200e02ea022d061007610f401680f90c2e183400b403b805a00340ab8bbd058900b683080f905ba000c308803b017a00b201dc4ab144212c400b402d80060064006895505ba0bcc0ab82c502ce055419e83391a8e00ec0c34017801a000c00c82e712d6255408c8961040a256a008c0110c35004e27588928023005c26e843d005a01142be86170be20044009837508b2063434e817c808b405c01686170be2004c22c84df09ba05f4065807504d500b60ea84d70b12003c016821d00922abc00785891556075426b84dd09ce07740228511044d01160078421008a3faa024c58903aa135c10e800f09ba012c029842105a201240c7806d1fd63e240ee826c80db13ac0974053809616240ea84d7043a10f426e8511070a082c029819f1e05014e27580528097135c21e800f0431012656d800f05a201240b282ae8093030c2cb8f8703ba27f2022c18f01862d8a016c4dd0309005e26e8017030a00b430b85f108be16245b69187008900b622c80170c2e17cc17a81b509ba025a00bc02d08b2035c00b402d8756004a00bc4dd0b12114422c88030022085400b820f04be15f40ae8086802f137422880110b12085422c807d02ba039c06a40138b120ecc36e9075002e00b430d88fd0026032c12f806c805b2fd42104017a0ea117c36e8011002e033c2c4800f0c36401c0e782a7031610f45b68044802f116c1d9845f0dba00b400b4045977a0342016c589005a10f40ab8b6d177a056a016c6170c1617cc2c481d5043a186c0078013223e461c0568a51021a2ebc18d81f48043058c4cd4017843600442c486170c16004c1bc802080270e14052401188ba135c00a80110026022c00b8589005a117c022902d009500b622e804908b2005400880130116005c016861680a7139c15c402d8b12003c2f9802d02fa05140ae884f0e7e2fd4043404b802e014c028804b014a0a9c21085d90a2203da10ac4dd171605120dfc1bf03ad082608180d4840f00247fe4203a0921b4c0a88188840315ec05840a18c3e00348c48279014107fe0e6872a83f3000c081820a83eb058c4cd821882bf2cc40eb4103803203ac08182890199040e2be802881d3057c081813f03e6006414482d501d1057e0af81f38966003a07ec003001a03f2081c34301f2136c0d6919b020502c6058815e83e32e0c0ce8b7c83db294421441eb873e15120f3c3a30a89078e201854483c30e2c2a241df872615120eec4930a89076e24c854483af12dc28640df898e037a0eac4d101bd073626780de8393187406f4039803200e201dc0190075071600686c083870034184408b89ba022a09ac0eb10d9030e206854480f301e42f240b7927a16444d24079856a070c03c89d304d101e60e180c31222415c09a822101a61bdc03c8043054e175c1fd861f0a3e05cc83080b706fe108a05bc4b101be1e0400689830432268405b87c915e902de2a284e70f9200344c1825b016e2672061c1c30c3501e60e180d307f6151448882b713a6004400b861b096601e406141c38bb213f402182a6818700344c1821904f2030c4ae41c1801a045a023c0470a8906d62be80d4836312c406a41af925e03520cec5670a89065e30c891681ef03dc2a241958706037a04cc3650a8900261a381950c3a037c0cb8099033a06bc00491610d0906be0ca8c21032d067630f819ba3520d0a0cbc6210c3e2cf459381ae832b18842fc819505120f0c1a3829d05be06ba0cac3470576057a0c8c2890321002630e861f22c218ec004419184e6057a034c48f0a8900b6034802c831f101c2a24189873a15120c2c57d012d03f607e881e814b02942a2418383d615120a1c33d1ed904de12a81370a51007600e8143086e11820bfc4d301bd05ae59a870c82cb0aac1588a0282c7003413c415f800603520adc01901a105462b58544828310242a240df95fe166c4ee85990b26037c0068b0512be0ab456840df82a22bfc583814101be003457e906512be151457780b502d62b820a0caad001e0504259815182ca218a0a0c54502b60544058906515fa05045318a6902be29d42068a6f016e2c1a0afca6320ae29bc538836903b62c1a0a0c1630a8a054457e814102be41940a58bd117da415c5f4819b160d058e0a88afd0282419458381d117a1057e0588bc28283164c0a08b0482a3056c075800f02be128c006883302b205420afc15f02c62c1a0afc15b02bd058e0b184ef0a8a003c2458165001a20cc40d889b03f2227415a88990b36211a0b2c15b01d5058e0ad80eb112d057e075889082b70064006895e829b0e242a2413b87221512095c38d0a89048e0068968823b0e642a2411186d21512087c62d1029042e276802881e7282c2cd8bc881cf15f404340d5801a03ac41940d1801a20ca055c0ab04e2255a02ec33900b9030e249814e8183422460d40bf84b227ec34340bb81760a2a05cc59316e501fe05683c320c602fc599407ba0ca0b8203cc0790d1a080423f4079840e) (ReplayFast.packedGroup 6 0xcd440d82bb04ba0e1403b80451b82390c01883ba803f005c00180d504ba202200dc017000607cc1504009868e005c01a82bb01aa007c01a834700120d0c832801b0532188c0d381a902ea06ec077831d0dfd006e0078343006a007c01c816f000e002c0c8834705760664006800306e2108419a801a807306cc0d5817500b20f6a00fc347006a0b0415d8343001e015c1438043056e007c0d98093062e0f6a00dc96903b2008400d4035800e002c04b401b9b6a3aa40a98efa801713841a38343002e000c01c80350192202400d825700a207248cd800b035a23ec19340518036206c01c8003001e00d425a860d0aba066c2708017000606b4299849e8073003c2708343007213c40b9801b103641941c2884a8073157437f401b89c2081c1a380070b660b4c04784c8800f005c00384e101463ff406a8343012a006a003c01701d6005c0038039010a035201cd06505aa008e006895c800f0ad4003401f80862a1a003c0070afa0702003c463003e0ad416a90570442005c105800702ee045a003c347059a0d0c16a86150be605ac007804302e6001c059401f856a415c00b8003001e12d408184db03f2088441980c902ed004e00f801700a20b5407d8017007207cc521801300a20b5405f881b0006003c245802300da298452d820314bd01b600b803903e6290c01180511036000c007848b0b2a299c5428609181a13bc5454051801a004c00b89490b32253a011c013002e000c01181e4806b040c012c01701a9004e00b8a490b16004c00b8a4905aa0d72009c013007202541a184e11ffa006e01290810035004e01a80170026415c53f85c10026206c01a801f002e2a0403980511485004e03d806d006a007c007848b002e29ac53d8a8100d6290c0f98289002501ee0368035002e0ad453f407383e6004a036c035002e272c00b8591149101ae061821280c307cc06a405383e6040a028ca6b03a229fa01cc01701fd004e26c8012806b005c0b44033806a43fa009c017000604a431183550025007e00b80eb00f5004e00180fd0789000e00982b50c6a003c00184b1024e0352009c00f0026000c258801f052603ac06a801d0199007e00780030962035400f8039001e12c40848033109900e62e0800f096203c4066401f800603ac00f80338afa41b200fc00f0962007a016c027042200ba00ec81b0065004e00784b1002600743ca8346803b004c00784b1027e162402880b10afa00b4210824f09ba1e1400e85f71026003c25888b7010d00b600980b10afa01440ca8201001e00e400184b1027e162401681e909ba1cd2028c343001e00e400184b10266115400d402d843a00b200dc72b0c4618ec03f81c916de1a12009c347016218542f8881b0072003c00184b1027e162416382c900a201cc39e838503261a6c09e819501d60874210801b00263a0472688231e21014605882c90c2a17c400784b1027e16241a18b6b00a606543c28813043a108400d805080a702c4144881b0072003c00184b1054a0494017405181ba004c0284045808a04740f08db0808b371c0958fbe805b00b402240519f863fbc0ef8dd4807300e4083404b9b2e361c6a881c51ab901166e28fd302563ef201cc04509be003c00184b1027e16242fb81c901aa118410e824b0d3600e2022c4df001e000c258813f0b12188c0e4821d01aa092c3ce803989ea00b607580128043030c0a08994803303ac00bc00d0032005c010906510650086001800d00a600640e580190006005c2c4802d065a011401c8021014200347fe8623048207640b38da680730eb400bc06b0106018421e80170b5204c4001800d008a014c00c80210142012c028838500da05bc03e8b2d1ffa1af401c407d81060e1402580451f2a020c03e8021008a0e1400c80ab00c2005c025806d02de0be400180a1087a16a4098800d011607648e68ffd0071022e00c808b0afd00e6022805300321a3c01c88b5117e11a4459404b80c210f400b804b01c20522025c0830fa2006400180210142018421e8017001a011402981bd06e2188c025817e811716fc2ef408380fa018421e80170b52000c006804500a6006482b8051037a093c13e808b0136198c1b880830097012c7d1409b8006003402280530032050c7cc8f9b0a2a25ea045c01700a206f4030905700fa10f42d4800300a6006413e800d03fa076453e804b010705fc06f85bb05210146028801680c3005c0068045003220cc5b6806080a305241ef8b42802f00640068051106610f40298021002e05d2028c04500a101fe0db86fe80fb0064060406b800601aa009c013112a228a009c4f30025014e022805280db3e546d4813b1f41014e37e800300a62884305802d065a00342f6843d00323fec1b881d9070a3e52029c05300d700b419640618136051c05740538dfa056c02982f50346026a029c15b0dfa2db4028c021030d012e00c804b03f6268a025c01909ce13cc4d9402180320084069804a8043055c00c804300422a0c08a86f700fe06aa010c0190042012e37b8061056d008683280208073000c016832d003203b4347800d117100860568019004215840eb81cd05150086025843d0032000c293805100422b8c006803900d2268a010c003005a0cb400c802080a3012c03580ad015205e40a480270ba1012e056817305ea05cc00c80430006)) (q (ReplayFast.packedGroup 6 0x188a017c03f0222010a016c02f022202640164001800207b2025c00103e101260008218808b000413c404380020b2a01fc00100cd00e60008a50806f000425f403580022dea018c001155500be0008aa8805b00045b0402b8002241a013c0010659007e0008a4e8037000455b400b80022dda003cae50b1a2ba2001c0030036002c1b78aeb05c6001a00dc00b003202d4339400b8002006400b8003000a12c4008800b0a520862005c001002e002c00180050b12008c4c181dd0672053a001c00d002e000c4a3801b05c6019200dc01711ea000e338800d0036007c4b4800312b9007e00d801f00060b8c579859b13b5007e00c801b20ca2be200dc0690856002c00c800d003613b400f8027164a2c3c303820509de0bac28c870b0dca494c8248535162d009e00c84ed05c6023403485db0b3e0aa408d401f80020064276800d002e25a44c1821912de0aa200dc0690aca007c00d8962803f1594034857d162e006e08890490da60622005c001003e006400584ab00362aaa00fc00d0002182c8378954801740541d6800b070a3f42005c0010016007c2c486fd1552076c05c8b76803f0004555806915520044294800103ba2aba005c0010032003400b905700062aac00d8bf500160774034821902722aa2005c0011fa21f4400581fd1f81006e000848b09622aa4558811120921ba4321801b033a062200dc0011565006600b80d5002600562be80368027006402a400f8002005c4c1400b802216243e88356800f1a945724005801a256a001c0170c1a41940d74001800a009c02980030002003c0ac8017000e03ac45340078006009c007805300020564002859b00320a2442640058b2600042c58019114900060188001000a044458b8001000a044401a80270512419410f820d0042003c245806b088d001601a8027051241940018007000a28342cd8bca800b000c002800a800f000c0138031051203ca000c027051200c4001800101e6000c013828900024194003800b8b2e2812003c0350002000c01382890062016c002c0030042003c245806b0b2e2822000c035004e0a240189065000e003c2458001000a1854301800b0026246c0e989368027001c06180130b2e2322009c021000e003c24582030b2e233a005c0350002001430a8603004e0a2401890650026003c2458b510dca1c2c00580c30b2e14644ed84ef13d1002e59281d315f1001601890650042004c007848b0aca001408084110896179c29c8b1915e62c4c0358b16800b1594018906500060084003800f09160014498800b032d00160108007001e122c0618593124e24b41098918800300d401382890062419401080070026003c2458017000200142b288d70226002e37486e30c861bbc04f842b0c12062423380c30da1001600081ef006200840038013001e122c176844d00561ba400a864300be006c0c181e68003004c007848b16a21ba43218101006a009c144803120ca0084017802d0c06002430a8001018600e2000c56503de00d40189065004e014c007848b03ce017c002801f00023aa40e383a1049e108431f850b13023aac3348ea6800300c4832802700a6003c0b785a91cee0004005842107c21caa00fc027051241940a58021000e005c001833501c21b1c418889f02ea0b1c12b85a9009e007a017c00f0916004c5a886e90c861b8c39d8131007e07bc021801500be07aa00ac0270042001c0ba8015005d010e009800f09162d4437486430aca062201fc013006a009c144803120ca030c5ed8343063e46cc01cca3303ee304a016c013001e122c5a886e30dde009c144803120ca00b4215846a805b2f6c2c9820c8057003c0b7817120ca009c010800304ce00bc016802b0d8e011201ac0270512009c0298031014d00b60ba9065004200b473e8e891a7e1f440ef8e76805b009c14490650062014c0108017049e00b40a4403185aa009a00dd065004e006c01882d5004e0a2401a803917b62c5c30a8603004e0a24001800f0916036c20f86e30dde0a3a01cc02700a62c3a01ac02700a6030c0534031983e009a00dc347004e089400d80c30026000c164803102022baa018c027044a006c00380c311e1009e00b80d5001a07cc4b08027001a00840038013001e122c001895b12d622b403184ef180e2482013c00d20ca2572010c81b20ae048c2c9881b003b00344b1401b81d2001c0098003066a2b8c08089048017003400b801b00420074005801b004e176419f831f0042007415a83fb002e018400b80070026003c2458003016e00c40a78ae31532104c0b088b88063001c00988bf12e20b6c0184027802e006c15a8021003a082c82b83fb004e08840bb803503e600da01ac6150c1a0ad4009800f0916048405b8031006a325c0a740358026003c245801700062b8c20982e48063004c007848b002e000c07a82e5133d009e00380488043006c16a80788037005c00d81f30411007e0d08613007e1a642f581c28037093c37f4015802e000c00a80270259002e83280d4801318143038af4800f001c1a3800b0012013400d842100120d1c005804d00360604003800d003e41940188969004227d4007801702de082c2508811002e03ac006819905060a5c31181a5009602247098e251c0a07147174031868e00240c0800b009a006c00f9065002e03ac00681990006) (q (ReplayFast.packedGroup 5 0x400c84ab0012309c000848b09de002c0358c0d02222c5a005cb130002122c0888033001500160038021001a000400c84ab0012000c0078005091600440188013023e15f42778015022200b431387ff0dca195c4908745005646cc2ae8042802b15f422240138002122c00b8a43003e13bc0888c0c8023000400c80070022044400284ab00060084245801315e24124374859b0c86277c58582e3033a0fec0c4401380020064003801102220034002857d0956122c2228599159e00340088001003212ac2458007000a15f40888445125e17b40724011800e00840068001003212ac0048003001e122c00b8af3161229142778263181a1ffc47580990cae2b543a2855d005e46ca003c007001f00042588005002a00042588012801b2c642c68b2280170d2482440058002005c0d880030002122c00b800d01aa0124002801d09560444011904908561b8c377859312d2415c007806313d9000e00084b30052000c2be80010966004a001c00109660092000c3ad0006000400b9015001a008c005861b0076185c00e85f30036004400280690222009c7dd84e50a420dc2008c00b0c2e005c0008003075a405430d803b0be6006c06a801104f5009e7ec8035004e01147d0403582be07fa00dc023001a01240ee84ef1fb2011c2858fa103720c6c022400b800200f2001c00f0003000c00085930b1600d2001cbf5003600e4005800301b21cac013401b875a23f41c2805d17ea1cd413a80010016000c5fa8037049e25b4406801a806f000426c8523012201c400dcbbd00810006005800317ea005c00d81350002186c37e8af9006e013c01f8b3904c202444b683d70a4500fe5fa80010016000c0138039122a109201bc01717ea04d40008a210bda00fa000c01717ea04d400d800b0006093c00085890b0225b2000c001161e2bac0ed809d1671006e5fa801a80170eb41fd88fd17ea002c01b85270a52186c12a8385002207340528c2904c2013c0df8b39005a3eea01bc03700a62c3a01bc05507f6030c57c81dd09de011c01b83390035011e0378226806f0e14026403381862c72005c01717ea0fec09b803711fa01443e880eb044a031c00580571f420ce402580471b86024412e8fd91e020fc4019404b80ea0a6c7ed8f3b0096078c0a8910c80af08945fa88fd07f604dc3e8801700a2002c01b862d00de16f403a829b1fb23f747ed8f3b0a2a14f416c400b9ef60cf400585bd1fb9002e7bd83fb07e610140058515018a3f640378fa080a3014461440559622030c592405381860202028c1dd184d013e0348104809b3e847cf814d1f2900de0758135109e030c01b403f8022) (ReplayFast.packedGroup 0 0x1003212ac0028c290006003400280070042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34579 : (runProg 6 (evenMask 217) (s34579,get4 s34579 0) p34579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h15 h16 h23 h27 h28 h35 h46 h54 h64 h80 h87 h91 h94 h100 h103 h114 h117 h124 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s34579 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4624,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z5264 u117 117),Z895,Z895⟩,⟨Z2035,Z5844,Z2035,Z2035⟩,⟨(R (R u121 Z2964 121) u122 122),Z6909,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4846 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5407 u114 114) u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨Z3470,(R Z7155 u35 35),Z3470,Z3470⟩⟩,⟨⟨Z459,(R Z4978 u127 127),Z459,Z459⟩,⟨(R u28 Z1411 28),(R (R Z5483 u27 27) u91 91),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2434,Z6628,Z2434,Z2434⟩,⟨Z3741,(R Z7548 u35 35),Z3741,Z3741⟩⟩,⟨⟨Z606,Z5124,Z606,Z606⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5643 u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u54 Z2722 54),Z6810,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z4162,Z7720,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4734,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5294 u117 117),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5976,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u126 Z3198 126),(R Z6964 u35 35),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z297,Z4886,Z297,Z297⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5428 u27 27) u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2269,Z6356,Z2269,Z2269⟩,⟨Z3519,Z7259,Z3519,Z3519⟩⟩,⟨⟨Z485,(R Z5036 u114 114),Z485,Z485⟩,⟨Z1557,(R (R (R Z5503 u27 27) u91 91) u117 117),Z1557,Z1557⟩,⟨(R Z2501 u128 128),Z6704,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3821,Z7585,Z3821,Z3821⟩⟩,⟨⟨(R u16 Z663 16),Z5157,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1842 u35 35),(R (R (R Z5694 u100 100) u114 114) u117 117),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2826,Z6833,Z2826,Z2826⟩,⟨(R (R Z4316 u27 27) u91 91),(R Z7778 u35 35),(R (R Z4316 u27 27) u91 91),(R (R Z4316 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4769 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z984 28),(R (R Z5319 u27 27) u91 91),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2131,Z6048,Z2131,Z2131⟩,⟨Z3352,(R Z7016 u35 35),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),Z4921,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R (R Z5446 u27 27) u91 91) u100 100),Z1222,Z1222⟩,⟨Z2325,Z6440,Z2325,Z2325⟩,⟨Z3589,Z7326,Z3589,Z3589⟩⟩,⟨⟨(R Z540 u91 91),(R Z5067 u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5552,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2637 u35 35),Z6744,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3883,Z7618,Z3883,Z3883⟩⟩,⟨⟨(R Z754 u80 80),(R Z5187 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5754,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2878,(R Z6864 u35 35),Z2878,Z2878⟩,⟨(R (R (R Z4356 u27 27) u91 91) u117 117),Z7808,(R (R (R Z4356 u27 27) u91 91) u117 117),(R (R (R Z4356 u27 27) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4804 u27 27) u91 91),Z161,Z161⟩,⟨Z1015,Z5370,Z1015,Z1015⟩,⟨(R Z2187 u122 122),Z6128,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3412,(R Z7061 u35 35),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4954 u27 27) u91 91) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),(R (R Z5465 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2394 126),Z6512,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3696,Z7495,Z3696,Z3696⟩⟩,⟨⟨(R u28 (R u16 Z558 16) 28),(R (R Z5095 u27 27) u91 91),(R u28 (R u16 Z558 16) 28),(R u28 (R u16 Z558 16) 28)⟩,⟨Z1712,(R Z5602 u114 114),Z1712,Z1712⟩,⟨Z2663,Z6776,Z2663,Z2663⟩,⟨Z4018,(R Z7667 u35 35),Z4018,Z4018⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5216 u27 27) u91 91) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,(R Z5815 u127 127),Z1965,Z1965⟩,⟨(R Z2929 u128 128),Z6883,(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨(R (R Z4510 u100 100) u127 127),(R Z7831 u35 35),(R (R Z4510 u100 100) u127 127),(R (R Z4510 u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4650 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,Z5272,Z911,Z911⟩,⟨Z2042,(R Z5851 u127 127),Z2042,Z2042⟩,⟨(R u57 Z3032 57),Z6919,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z268 u5 5),Z4856,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u54 Z1080 54),(R (R Z5414 u117 117) u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨Z3488,Z7165,Z3488,Z3488⟩⟩,⟨⟨Z467,(R Z4987 u117 117),Z467,Z467⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R (R Z5488 u27 27) u91 91) u114 114),(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6644 u35 35),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3758,Z7553,Z3758,Z3758⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5129 u100 100),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1829,(R Z5651 u127 127),Z1829,Z1829⟩,⟨Z2738,Z6814,Z2738,Z2738⟩,⟨(R Z4176 u117 117),Z7724,(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4740,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z972 28),(R Z5300 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5996,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6968,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4894 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R (R Z5433 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2275,Z6380,Z2275,Z2275⟩,⟨Z3545,Z7267,Z3545,Z3545⟩⟩,⟨⟨Z489,(R (R Z5043 u114 114) u117 117),Z489,Z489⟩,⟨Z1582,Z5510,Z1582,Z1582⟩,⟨(R (R Z2506 u80 80) u128 128),Z6714,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3830,Z7601,Z3830,Z3830⟩⟩,⟨⟨Z696,(R Z5164 u127 127),Z696,Z696⟩,⟨Z1874,(R (R Z5702 u100 100) u117 117),Z1874,Z1874⟩,⟨Z2833,(R Z6849 u35 35),Z2833,Z2833⟩,⟨(R (R (R Z4324 u27 27) u91 91) u100 100),Z7783,(R (R (R Z4324 u27 27) u91 91) u100 100),(R (R (R Z4324 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4778 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z988 28),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2160 u58 58),Z6068,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3359,Z7025,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z344 7),Z4928,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1226,(R (R (R Z5451 u27 27) u91 91) u100 100),Z1226,Z1226⟩,⟨Z2345,Z6460,Z2345,Z2345⟩,⟨Z3609,Z7364,Z3609,Z3609⟩⟩,⟨⟨(R Z545 u91 91),Z5077,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1659,(R Z5562 u117 117),Z1659,Z1659⟩,⟨Z2645,Z6755,Z2645,Z2645⟩,⟨Z3974,Z7622,Z3974,Z3974⟩⟩,⟨⟨(R u16 Z774 16),Z5201,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1925,(R Z5776 u114 114),Z1925,Z1925⟩,⟨Z2885,(R Z6868 u35 35),Z2885,Z2885⟩,⟨Z4390,Z7813,Z4390,Z4390⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),(R (R Z4808 u27 27) u91 91),(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R Z1021 u92 92),Z5382,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2212,Z6160,Z2212,Z2212⟩,⟨Z3418,Z7089,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4958 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1290 28),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2403,Z6528,Z2403,Z2403⟩,⟨Z3712,Z7499,Z3712,Z3712⟩⟩,⟨⟨(R u16 Z564 16),(R (R Z5099 u27 27) u91 91),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1726,Z5625,Z1726,Z1726⟩,⟨Z2670,Z6795,Z2670,Z2670⟩,⟨Z4038,Z7675,Z4038,Z4038⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5221 u27 27) u91 91) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1974 u118 118),(R Z5823 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4530 u114 114),Z7837,(R Z4530 u114 114),(R Z4530 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4674 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R Z5279 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2052,(R (R (R Z5859 u114 114) u117 117) u127 127),Z2052,Z2052⟩,⟨(R u124 Z3105 124),Z6926,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z289,Z4868,Z289,Z289⟩,⟨Z1088,(R (R Z5420 u27 27) u91 91),Z1088,Z1088⟩,⟨Z2246,(R Z6268 u35 35),Z2246,Z2246⟩,⟨Z3495,Z7202,Z3495,Z3495⟩⟩,⟨⟨Z476,(R Z4997 u100 100),Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5493 u27 27) u91 91) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2459,Z6660,Z2459,Z2459⟩,⟨Z3775,Z7558,Z3775,Z3775⟩⟩,⟨⟨Z647,(R (R Z5137 u100 100) u127 127),Z647,Z647⟩,⟨Z1833,(R Z5672 u100 100),Z1833,Z1833⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6821,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4214,Z7730,Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4752,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R Z5309 u117 117) u127 127),Z976,Z976⟩,⟨(R u121 Z2112 121),Z6012,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3319,Z6986,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z327 71),(R Z4909 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1200,(R (R (R Z5437 u27 27) u91 91) u114 114),Z1200,Z1200⟩,⟨(R u124 Z2284 124),Z6400,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3550,Z7278,Z3550,Z3550⟩⟩,⟨⟨Z493,Z5048,Z493,Z493⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z5516,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2548 121),Z6725,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3854,Z7607,Z3854,Z3854⟩⟩,⟨⟨(R Z703 u94 94),Z5175,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1885,Z5717,Z1885,Z1885⟩,⟨Z2842,(R Z6856 u35 35),Z2842,Z2842⟩,⟨(R (R Z4334 u27 27) u91 91),Z7787,(R (R Z4334 u27 27) u91 91),(R (R Z4334 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4787 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R Z5348 u117 117),Z999,Z999⟩,⟨Z2167,Z6092,Z2167,Z2167⟩,⟨Z3376,Z7030,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z366 71),(R Z4933 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1230 u87 87),(R (R Z5456 u27 27) u91 91),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u126 Z2380 126),Z6476,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3620,Z7385,Z3620,Z3620⟩⟩,⟨⟨(R u28 Z549 28),(R Z5087 u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1694 65),(R (R Z5576 u114 114) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6759,Z2649,Z2649⟩,⟨Z3984,Z7628,Z3984,Z3984⟩⟩,⟨⟨(R u16 (R Z782 u15 15) 16),(R (R Z5208 u27 27) u91 91),(R u16 (R Z782 u15 15) 16),(R u16 (R Z782 u15 15) 16)⟩,⟨Z1937,(R Z5790 u114 114),Z1937,Z1937⟩,⟨Z2897,Z6873,Z2897,Z2897⟩,⟨(R Z4418 u127 127),(R Z7823 u35 35),(R Z4418 u127 127),(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨Z188,Z4830,Z188,Z188⟩,⟨(R (R Z1044 u5 5) u23 23),Z5392,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2220,Z6184,Z2220,Z2220⟩,⟨Z3427,Z7122,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4963 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5474 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2412,Z6580,Z2412,Z2412⟩,⟨Z3718,Z7520,Z3718,Z3718⟩⟩,⟨⟨Z581,(R Z5114 u127 127),Z581,Z581⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5631 u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2682,Z6801,Z2682,Z2682⟩,⟨(R Z4076 u100 100),Z7699,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨Z875,(R Z5235 u100 100),Z875,Z875⟩,⟨(R u7 Z1986 7),Z5829,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6893,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4566 u114 114),Z7847,(R Z4566 u114 114),(R Z4566 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4690 u114 114) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z942 u3 3) u23 23) u27 27),(R Z5286 u114 114),(R (R (R Z942 u3 3) u23 23) u27 27),(R (R (R Z942 u3 3) u23 23) u27 27)⟩,⟨Z2070,Z5956,Z2070,Z2070⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6947,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z293,(R Z4877 u114 114),Z293,Z293⟩,⟨Z1105,(R (R Z5424 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2253,Z6284,Z2253,Z2253⟩,⟨Z3503,Z7224,Z3503,Z3503⟩⟩,⟨⟨Z480,(R Z5023 u114 114),Z480,Z480⟩,⟨(R Z1495 u94 94),(R (R (R (R Z5498 u27 27) u91 91) u114 114) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6680,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3786,Z7580,Z3786,Z3786⟩⟩,⟨⟨Z652,Z5145,Z652,Z652⟩,⟨Z1837,(R Z5680 u100 100),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6825,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R (R Z4254 u27 27) u91 91),Z7771,(R (R Z4254 u27 27) u91 91),(R (R Z4254 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R (R Z5315 u27 27) u91 91) u100 100),Z980,Z980⟩,⟨(R u121 Z2121 121),Z6028,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3323,Z7010,Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4914,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1207 u23 23),(R (R (R Z5442 u27 27) u91 91) u127 127),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2310,(R Z6424 u35 35),Z2310,Z2310⟩,⟨Z3582,Z7284,Z3582,Z3582⟩⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R (R Z5058 u27 27) u91 91),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u28 (R u16 Z1612 16) 28),(R Z5524 u100 100),(R u28 (R u16 Z1612 16) 28),(R u28 (R u16 Z1612 16) 28)⟩,⟨(R Z2584 u58 58),Z6739,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3875,(R Z7613 u35 35),Z3875,Z3875⟩⟩,⟨⟨(R u71 Z746 71),(R Z5180 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1895 u5 5),(R Z5740 u114 114),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6860,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R (R (R Z4348 u27 27) u91 91) u114 114),(R Z7798 u35 35),(R (R (R Z4348 u27 27) u91 91) u114 114),(R (R (R Z4348 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4800 u27 27) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1006,(R (R Z5359 u100 100) u117 117),Z1006,Z1006⟩,⟨Z2180,Z6108,Z2180,Z2180⟩,⟨Z3385,Z7054,Z3385,Z3385⟩⟩,⟨⟨Z387,(R Z4948 u117 117),Z387,Z387⟩,⟨Z1235,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1235,Z1235⟩,⟨(R u126 Z2388 126),Z6492,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3666,Z7489,Z3666,Z3666⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z5091 u27 27) u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1701 65),(R Z5581 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6765,Z2658,Z2658⟩,⟨(R Z4002 u100 100),Z7637,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5212 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R (R Z5803 u114 114) u117 117),Z1957,Z1957⟩,⟨Z2923,Z6877,Z2923,Z2923⟩,⟨(R Z4486 u100 100),(R Z7827 u35 35),(R Z4486 u100 100),(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4839 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1054,(R Z5399 u117 117),Z1054,Z1054⟩,⟨Z2226,(R Z6208 u35 35),Z2226,Z2226⟩,⟨Z3445,Z7149,Z3445,Z3445⟩⟩,⟨⟨Z440,Z4971,Z440,Z440⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5478 u27 27) u91 91),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2425 u15 15),Z6596,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3733,Z7540,Z3733,Z3733⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5118,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R Z1763 u114 114),(R Z5638 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2699,Z6805,Z2699,Z2699⟩,⟨Z4138,(R Z7712 u35 35),Z4138,Z4138⟩⟩,⟨⟨Z885,(R (R Z5252 u100 100) u114 114),Z885,Z885⟩,⟨(R u7 Z1997 7),(R Z5836 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6897,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4636 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z901,Z5265,Z901,Z901⟩,⟨Z2036,(R Z5846 u127 127),Z2036,Z2036⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨Z247,Z4852,Z247,Z247⟩,⟨Z1076,(R Z5408 u117 117),Z1076,Z1076⟩,⟨Z2238,Z6228,Z2238,Z2238⟩,⟨Z3471,(R Z7156 u35 35),Z3471,Z3471⟩⟩,⟨⟨Z461,Z4983,Z461,Z461⟩,⟨(R u28 (R Z1415 u27 27) 28),(R (R (R Z5484 u27 27) u91 91) u117 117),(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨Z2440,(R Z6632 u35 35),Z2440,Z2440⟩,⟨Z3753,(R Z7549 u35 35),Z3753,Z3753⟩⟩,⟨⟨Z609,(R Z5126 u127 127),Z609,Z609⟩,⟨(R Z1815 u100 100),Z5644,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u54 Z2723 54),(R Z6811 u35 35),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R Z4166 u114 114),Z7721,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5295,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5980,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6965,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z298,(R Z4888 u127 127),Z298,Z298⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5430 u27 27) u91 91) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u124 Z2271 124),Z6360,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3521,Z7261,Z3521,Z3521⟩⟩,⟨⟨Z486,(R Z5038 u117 117),Z486,Z486⟩,⟨(R (R (R Z1574 u15 15) u23 23) u27 27),(R (R (R (R Z5505 u27 27) u91 91) u117 117) u127 127),(R (R (R Z1574 u15 15) u23 23) u27 27),(R (R (R Z1574 u15 15) u23 23) u27 27)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6708,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3822,Z7586,Z3822,Z3822⟩⟩,⟨⟨Z683,Z5158,Z683,Z683⟩,⟨Z1844,(R (R Z5698 u100 100) u117 117),Z1844,Z1844⟩,⟨Z2827,Z6835,Z2827,Z2827⟩,⟨(R (R Z4318 u27 27) u91 91),(R Z7779 u35 35),(R (R Z4318 u27 27) u91 91),(R (R Z4318 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z985 28),(R (R Z5320 u27 27) u91 91),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2151,Z6052,Z2151,Z2151⟩,⟨Z3353,(R Z7017 u35 35),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z341 7),Z4923,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R (R (R Z5447 u27 27) u91 91) u100 100),Z1223,Z1223⟩,⟨Z2326,Z6444,Z2326,Z2326⟩,⟨Z3596,Z7328,Z3596,Z3596⟩⟩,⟨⟨Z541,(R Z5069 u117 117),Z541,Z541⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5556,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2642,Z6745,Z2642,Z2642⟩,⟨Z3884,Z7619,Z3884,Z3884⟩⟩,⟨⟨(R u16 Z770 16),(R Z5191 u127 127),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5762 u114 114),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u54 Z2881 54),(R Z6865 u35 35),(R u54 Z2881 54),(R u54 Z2881 54)⟩,⟨(R (R Z4358 u27 27) u91 91),Z7809,(R (R Z4358 u27 27) u91 91),(R (R Z4358 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z4805 u27 27) u91 91),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1017 u92 92),Z5374,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨Z3413,Z7062,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4955 u27 27) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R (R Z5466 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2396,Z6516,Z2396,Z2396⟩,⟨Z3707,Z7496,Z3707,Z3707⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1720,Z5605,Z1720,Z1720⟩,⟨Z2665,Z6777,Z2665,Z2665⟩,⟨Z4022,(R Z7671 u35 35),Z4022,Z4022⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5217 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1968,(R Z5819 u117 117),Z1968,Z1968⟩,⟨(R (R Z2930 u118 118) u128 128),Z6884,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z4518,(R Z7832 u35 35),Z4518,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4654,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z912 u114 114),Z5274,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z2044,(R (R Z5853 u114 114) u117 117),Z2044,Z2044⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6923,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R Z269 u5 5),Z4859,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1082,(R Z5416 u127 127),Z1082,Z1082⟩,⟨Z2242,Z6248,Z2242,Z2242⟩,⟨Z3489,Z7171,Z3489,Z3489⟩⟩,⟨⟨Z469,(R Z4990 u127 127),Z469,Z469⟩,⟨(R (R u28 Z1420 28) u60 60),(R (R Z5489 u27 27) u91 91),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6648 u35 35),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3759,Z7554,Z3759,Z3759⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z5131 u100 100),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1830,(R Z5663 u100 100),Z1830,Z1830⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6815,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4178,Z7725,Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4745 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R (R Z5302 u114 114) u127 127),Z973,Z973⟩,⟨(R u57 Z2086 57),Z6000,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6974,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4905,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R (R Z5434 u27 27) u91 91),Z1193,Z1193⟩,⟨(R u124 Z2278 124),Z6384,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3546,Z7269,Z3546,Z3546⟩⟩,⟨⟨Z490,(R Z5044 u114 114),Z490,Z490⟩,⟨(R (R Z1600 u87 87) u91 91),Z5512,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u57 Z2509 57),Z6715,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3835,Z7603,Z3835,Z3835⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5168 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1876,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1876,Z1876⟩,⟨Z2836,Z6850,Z2836,Z2836⟩,⟨(R (R Z4326 u27 27) u91 91),Z7784,(R (R Z4326 u27 27) u91 91),(R (R Z4326 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4780 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R (R Z5324 u27 27) u91 91),Z989,Z989⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6076 u35 35),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z7026,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),Z4929,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1227,(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127),Z1227,Z1227⟩,⟨Z2346,Z6464,Z2346,Z2346⟩,⟨Z3610,Z7366,Z3610,Z3610⟩⟩,⟨⟨Z546,Z5078,Z546,Z546⟩,⟨(R u1 Z1666 1),Z5563,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,Z6756,Z2646,Z2646⟩,⟨Z3976,Z7623,Z3976,Z3976⟩⟩,⟨⟨(R u16 Z777 16),(R Z5202 u114 114),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u54 Z1927 54),(R (R Z5778 u114 114) u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2888,Z6869,Z2888,Z2888⟩,⟨Z4392,(R Z7818 u35 35),Z4392,Z4392⟩⟩⟩,⟨⟨⟨Z178,(R (R (R Z4809 u27 27) u91 91) u117 117),Z178,Z178⟩,⟨(R Z1022 u92 92),(R Z5384 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2213 u35 35),Z6168,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3422,Z7091,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4960 u27 27) u91 91) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1291 28),(R (R Z5470 u27 27) u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2404,Z6532,Z2404,Z2404⟩,⟨Z3713,Z7500,Z3713,Z3713⟩⟩,⟨⟨(R u28 (R u16 Z565 16) 28),(R (R (R Z5101 u27 27) u91 91) u127 127),(R u28 (R u16 Z565 16) 28),(R u28 (R u16 Z565 16) 28)⟩,⟨Z1729,(R Z5626 u114 114),Z1729,Z1729⟩,⟨Z2672,Z6798,Z2672,Z2672⟩,⟨(R Z4046 u127 127),Z7676,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u65 Z854 65),Z5222,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1975 u118 118),(R (R Z5824 u114 114) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4542,Z7843,Z4542,Z4542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4680 u114 114) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u114 114),(R Z5281 u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2053,(R (R Z5861 u114 114) u127 127),Z2053,Z2053⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6927,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z290,Z4869,Z290,Z290⟩,⟨(R u54 Z1089 54),(R (R Z5421 u27 27) u91 91),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2247,Z6272,Z2247,Z2247⟩,⟨Z3498,Z7209,Z3498,Z3498⟩⟩,⟨⟨Z477,(R (R Z4998 u100 100) u117 117),Z477,Z477⟩,⟨Z1484,(R (R (R Z5494 u27 27) u91 91) u114 114),Z1484,Z1484⟩,⟨(R u16 Z2461 16),Z6664,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3780,Z7564,Z3780,Z3780⟩⟩,⟨⟨Z649,Z5138,Z649,Z649⟩,⟨Z1834,(R Z5673 u100 100),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6822 u35 35),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z4218,Z7732,Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4753 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z977,(R Z5311 u127 127),Z977,Z977⟩,⟨(R u121 Z2115 121),Z6016,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3320,(R Z7002 u35 35),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4911,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1203 u23 23),(R (R Z5438 u27 27) u91 91),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u124 Z2287 124),Z6404,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3551,Z7280,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R Z5051 u117 117),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5517 u117 117),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6726,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3861,Z7608,Z3861,Z3861⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5177 u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1888,(R Z5724 u127 127),Z1888,Z1888⟩,⟨(R Z2848 u23 23),Z6857,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨(R (R Z4340 u27 27) u91 91),Z7788,(R (R Z4340 u27 27) u91 91),(R (R Z4340 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4788,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,(R Z5352 u100 100),Z1000,Z1000⟩,⟨Z2173,Z6096,Z2173,Z2173⟩,⟨Z3378,Z7044,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4937 u27 27) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1231 u87 87),(R (R Z5457 u27 27) u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u126 Z2382 126),Z6480,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3653,Z7386,Z3653,Z3653⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z5088 u27 27) u91 91),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1695 65),(R Z5577 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z6760,Z2651,Z2651⟩,⟨Z3986,Z7629,Z3986,Z3986⟩⟩,⟨⟨(R u16 (R Z783 u15 15) 16),(R (R Z5209 u27 27) u91 91),(R u16 (R Z783 u15 15) 16),(R u16 (R Z783 u15 15) 16)⟩,⟨Z1951,(R Z5792 u117 117),Z1951,Z1951⟩,⟨Z2910,Z6874,Z2910,Z2910⟩,⟨(R Z4420 u127 127),(R Z7824 u35 35),(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4833,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5393 u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2222,Z6188,Z2222,Z2222⟩,⟨Z3428,Z7139,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4965 u27 27) u91 91) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z5475 u27 27) u91 91) u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2413,Z6584,Z2413,Z2413⟩,⟨Z3719,Z7533,Z3719,Z3719⟩⟩,⟨⟨Z587,(R Z5115 u100 100),Z587,Z587⟩,⟨(R Z1760 u100 100),(R Z5632 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2685,Z6802,Z2685,Z2685⟩,⟨Z4082,Z7701,Z4082,Z4082⟩⟩,⟨⟨Z877,Z5238,Z877,Z877⟩,⟨(R u7 Z1987 7),(R Z5831 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z6894 u35 35),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4698,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z943 u3 3) u23 23) u27 27),(R Z5288 u117 117),(R (R (R Z943 u3 3) u23 23) u27 27),(R (R (R Z943 u3 3) u23 23) u27 27)⟩,⟨Z2071,Z5960,Z2071,Z2071⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6951,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z294,Z4878,Z294,Z294⟩,⟨Z1108,(R (R (R Z5425 u27 27) u91 91) u114 114),Z1108,Z1108⟩,⟨Z2255,Z6288,Z2255,Z2255⟩,⟨Z3505,Z7232,Z3505,Z3505⟩⟩,⟨⟨Z481,Z5026,Z481,Z481⟩,⟨(R Z1496 u94 94),(R (R (R Z5499 u27 27) u91 91) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2481,Z6684,Z2481,Z2481⟩,⟨Z3789,(R Z7581 u35 35),Z3789,Z3789⟩⟩,⟨⟨(R u16 Z653 16),(R Z5151 u114 114),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1838,(R (R Z5686 u100 100) u127 127),Z1838,Z1838⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6827,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4266 u100 100),Z7773,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z981 28),(R (R Z5316 u27 27) u91 91),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2123 121),Z6032,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z7011,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z337 7),(R Z4915 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1219,(R (R (R Z5443 u27 27) u91 91) u100 100),Z1219,Z1219⟩,⟨(R (R Z2316 u46 46) u61 61),Z6428,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3583,Z7307,Z3583,Z3583⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),Z5062,(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R u16 Z1614 16),Z5534,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2613,(R Z6741 u35 35),Z2613,Z2613⟩,⟨Z3880,(R Z7614 u35 35),Z3880,Z3880⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5182 u114 114) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1897 u5 5),(R (R Z5742 u114 114) u127 127),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6861,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R (R Z4350 u27 27) u91 91),(R Z7799 u35 35),(R (R Z4350 u27 27) u91 91),(R (R Z4350 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4801 u27 27) u91 91) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1008,Z5363,Z1008,Z1008⟩,⟨(R Z2183 u122 122),Z6116,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3386,Z7055,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),Z4949,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z5461 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2390 126),Z6500,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3689,Z7490,Z3689,Z3689⟩⟩,⟨⟨Z555,(R (R Z5092 u27 27) u91 91),Z555,Z555⟩,⟨(R u65 Z1703 65),(R (R Z5583 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6773,Z2659,Z2659⟩,⟨Z4006,Z7654,Z4006,Z4006⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5213 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,(R Z5804 u114 114),Z1959,Z1959⟩,⟨(R (R Z2925 u118 118) u128 128),Z6878,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨(R (R Z4490 u100 100) u114 114),(R Z7828 u35 35),(R (R Z4490 u100 100) u114 114),(R (R Z4490 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4840 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5403 u114 114),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2232,Z6212,Z2232,Z2232⟩,⟨Z3446,Z7151,Z3446,Z3446⟩⟩,⟨⟨Z452,Z4972,Z452,Z452⟩,⟨(R u28 Z1405 28),(R (R (R Z5480 u27 27) u91 91) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2426 u15 15),Z6600,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3735,Z7541,Z3735,Z3735⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5120,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5639 u114 114) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u124 Z2701 124),Z6806,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨(R Z4142 u100 100),(R Z7714 u35 35),(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩,⟨⟨Z887,(R (R Z5254 u100 100) u117 117),Z887,Z887⟩,⟨Z2030,(R (R Z5839 u114 114) u117 117),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4598 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4646 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z904,Z5268,Z904,Z904⟩,⟨Z2038,(R Z5847 u117 117),Z2038,Z2038⟩,⟨(R u57 Z3029 57),Z6912,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z259,(R Z4853 u114 114),Z259,Z259⟩,⟨Z1077,Z5409,Z1077,Z1077⟩,⟨Z2239,Z6232,Z2239,Z2239⟩,⟨Z3472,Z7158,Z3472,Z3472⟩⟩,⟨⟨Z462,Z4984,Z462,Z462⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R Z5485 u27 27) u91 91),(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6636 u35 35),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3754,(R Z7551 u35 35),Z3754,Z3754⟩⟩,⟨⟨Z618,(R Z5127 u100 100),Z618,Z618⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5647 u117 117),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u54 Z2729 54),Z6812,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4170,Z7722,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4736 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R Z5298 u114 114),Z970,Z970⟩,⟨(R (R Z2079 u100 100) u103 103),Z5984,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3231,Z6966,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4890 u114 114) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5431 u27 27) u91 91) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2272,Z6368,Z2272,Z2272⟩,⟨Z3522,(R Z7265 u35 35),Z3522,Z3522⟩⟩,⟨⟨Z487,Z5039,Z487,Z487⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R (R Z5507 u27 27) u91 91) u127 127),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6712,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3823,(R Z7598 u35 35),Z3823,Z3823⟩⟩,⟨⟨Z685,(R Z5161 u117 117),Z685,Z685⟩,⟨Z1871,(R Z5699 u100 100),Z1871,Z1871⟩,⟨Z2828,Z6837,Z2828,Z2828⟩,⟨(R (R Z4320 u27 27) u91 91),(R Z7780 u35 35),(R (R Z4320 u27 27) u91 91),(R (R Z4320 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R (R Z5321 u27 27) u91 91) u114 114),Z986,Z986⟩,⟨(R (R Z2157 u46 46) u58 58),Z6056,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3355,Z7022,Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4925 u100 100),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1224,(R (R (R (R Z5448 u27 27) u91 91) u100 100) u114 114),Z1224,Z1224⟩,⟨Z2342,Z6448,Z2342,Z2342⟩,⟨Z3606,Z7337,Z3606,Z3606⟩⟩,⟨⟨(R Z543 u91 91),(R Z5072 u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5559,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2643,Z6750,Z2643,Z2643⟩,⟨Z3885,Z7620,Z3885,Z3885⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z5193 u27 27) u91 91),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5770 u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u54 Z2882 54),(R Z6866 u35 35),(R u54 Z2882 54),(R u54 Z2882 54)⟩,⟨(R (R (R Z4366 u27 27) u91 91) u127 127),Z7810,(R (R (R Z4366 u27 27) u91 91) u127 127),(R (R (R Z4366 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4806 u27 27) u91 91),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1018 u92 92),(R Z5376 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2196,(R Z6144 u35 35),Z2196,Z2196⟩,⟨Z3415,Z7064,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4956 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z5467 u27 27) u91 91) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2401,Z6520,Z2401,Z2401⟩,⟨Z3708,Z7497,Z3708,Z3708⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z5097 u27 27) u91 91),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1723,(R Z5613 u117 117),Z1723,Z1723⟩,⟨Z2666,Z6793,Z2666,Z2666⟩,⟨(R Z4026 u114 114),Z7673,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1971 u118 118),Z5820,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4524,Z7834,Z4524,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4662,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z913 u114 114),(R Z5276 u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2047,(R Z5854 u114 114),Z2047,Z2047⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6924,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R Z270 u5 5),Z4861,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u54 Z1083 54),(R (R Z5418 u27 27) u91 91),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2243,Z6252,Z2243,Z2243⟩,⟨Z3491,Z7172,Z3491,Z3491⟩⟩,⟨⟨Z470,(R Z4992 u100 100),Z470,Z470⟩,⟨Z1447,(R (R (R Z5490 u27 27) u91 91) u117 117),Z1447,Z1447⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6652 u35 35),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3762,Z7555,Z3762,Z3762⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5132 u100 100) u114 114),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1831,(R Z5665 u100 100),Z1831,Z1831⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6816,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4200,Z7728,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4747 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,(R Z5303 u117 117),Z974,Z974⟩,⟨(R u57 Z2089 57),(R Z6004 u35 35),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4906 u27 27) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,(R (R Z5435 u27 27) u91 91),Z1195,Z1195⟩,⟨(R u124 Z2280 124),Z6392,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3547,(R Z7272 u35 35),Z3547,Z3547⟩⟩,⟨⟨Z491,(R (R Z5046 u114 114) u127 127),Z491,Z491⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5513,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6723,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3839,(R Z7605 u35 35),Z3839,Z3839⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5172 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1877,(R (R Z5706 u100 100) u127 127),Z1877,Z1877⟩,⟨Z2837,Z6852,Z2837,Z2837⟩,⟨(R (R Z4328 u27 27) u91 91),Z7785,(R (R Z4328 u27 27) u91 91),(R (R Z4328 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4781,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z990 28),(R (R (R Z5326 u27 27) u91 91) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6080,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,Z7028,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),(R Z4931 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,(R (R Z5454 u27 27) u91 91),Z1228,Z1228⟩,⟨Z2347,(R Z6468 u35 35),Z2347,Z2347⟩,⟨Z3611,(R Z7377 u35 35),Z3611,Z3611⟩⟩,⟨⟨(R u16 Z547 16),Z5081,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1689 65),(R Z5565 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,(R Z6757 u35 35),Z2647,Z2647⟩,⟨Z3978,Z7624,Z3978,Z3978⟩⟩,⟨⟨(R u16 (R Z779 u15 15) 16),(R Z5204 u117 117),(R u16 (R Z779 u15 15) 16),(R u16 (R Z779 u15 15) 16)⟩,⟨Z1928,(R Z5783 u117 117),Z1928,Z1928⟩,⟨(R u54 Z2890 54),Z6871,(R u54 Z2890 54),(R u54 Z2890 54)⟩,⟨Z4396,(R Z7820 u35 35),Z4396,Z4396⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4810 u27 27) u91 91),Z179,Z179⟩,⟨Z1023,Z5387,Z1023,Z1023⟩,⟨(R Z2214 u35 35),Z6172,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3424,Z7101,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4961 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),(R (R (R Z5472 u27 27) u91 91) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2406,Z6572,Z2406,Z2406⟩,⟨Z3715,Z7506,Z3715,Z3715⟩⟩,⟨⟨Z574,Z5102,Z574,Z574⟩,⟨Z1743,(R Z5628 u117 117),Z1743,Z1743⟩,⟨Z2676,(R Z6799 u35 35),Z2676,Z2676⟩,⟨Z4052,Z7697,Z4052,Z4052⟩⟩,⟨⟨(R u65 Z856 65),(R Z5231 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1976 u118 118),(R Z5825 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2954 121),Z6890,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4550 u127 127),Z7844,(R Z4550 u127 127),(R Z4550 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4682 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z938 u3 3) u23 23) u27 27),Z5282,(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,⟨Z2054,(R Z5867 u127 127),Z2054,Z2054⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6928,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z291,(R Z4875 u127 127),Z291,Z291⟩,⟨(R u54 Z1092 54),(R (R Z5422 u27 27) u91 91),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2249,Z6276,Z2249,Z2249⟩,⟨Z3500,Z7221,Z3500,Z3500⟩⟩,⟨⟨Z478,(R Z5008 u117 117),Z478,Z478⟩,⟨Z1485,(R (R (R (R Z5495 u27 27) u91 91) u114 114) u117 117),Z1485,Z1485⟩,⟨(R u16 Z2463 16),Z6668,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3782,Z7572,Z3782,Z3782⟩⟩,⟨⟨Z650,Z5141,Z650,Z650⟩,⟨Z1835,(R (R Z5676 u100 100) u117 117),Z1835,Z1835⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6823,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4234,(R Z7769 u35 35),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4755,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z978 28),(R (R Z5313 u27 27) u91 91),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2117 121),Z6020,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z7003,Z3321,Z3321⟩⟩,⟨⟨Z334,Z4912,Z334,Z334⟩,⟨(R Z1205 u23 23),(R (R (R Z5439 u27 27) u91 91) u117 117),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2290 u100 100),Z6408,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3570,Z7281,Z3570,Z3570⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5053 u117 117) u127 127),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1606,Z5518,Z1606,Z1606⟩,⟨(R u54 Z2566 54),Z6731,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3866,Z7609,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z742 71),(R Z5178 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1893 u5 5),(R Z5731 u127 127),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2850 u23 23),Z6858,(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨(R (R Z4342 u27 27) u91 91),Z7791,(R (R Z4342 u27 27) u91 91),(R (R Z4342 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4796,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z5353 u100 100),Z1002,Z1002⟩,⟨Z2175,Z6100,Z2175,Z2175⟩,⟨Z3382,Z7047,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z370 71),(R Z4940 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1232 u87 87),(R (R (R Z5458 u27 27) u91 91) u114 114),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u126 Z2384 126),Z6484,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3656,Z7387,Z3656,Z3656⟩⟩,⟨⟨(R u28 (R u16 Z552 16) 28),(R (R Z5089 u27 27) u91 91),(R u28 (R u16 Z552 16) 28),(R u28 (R u16 Z552 16) 28)⟩,⟨(R u65 Z1698 65),Z5578,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6761,Z2655,Z2655⟩,⟨(R (R Z3990 u27 27) u91 91),Z7630,(R (R Z3990 u27 27) u91 91),(R (R Z3990 u27 27) u91 91)⟩⟩,⟨⟨Z811,(R (R (R Z5210 u27 27) u91 91) u100 100),Z811,Z811⟩,⟨Z1952,Z5793,Z1952,Z1952⟩,⟨Z2911,Z6875,Z2911,Z2911⟩,⟨(R Z4478 u100 100),(R Z7825 u35 35),(R Z4478 u100 100),(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4837 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1047 u5 5) u23 23),Z5394,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2223,Z6192,Z2223,Z2223⟩,⟨Z3441,(R Z7145 u35 35),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z431 65),Z4966,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5476 u27 27) u91 91),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2415,Z6588,Z2415,Z2415⟩,⟨Z3721,Z7535,Z3721,Z3721⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5116,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5634 u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2690 u60 60),Z6803,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨(R (R Z4130 u27 27) u91 91),Z7702,(R (R Z4130 u27 27) u91 91),(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨Z879,(R Z5243 u117 117),Z879,Z879⟩,⟨(R u7 Z1992 7),(R Z5832 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z6895,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4712 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5291 u127 127),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2072,Z5964,Z2072,Z2072⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6953,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z295,Z4880,Z295,Z295⟩,⟨Z1114,(R (R Z5426 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2257,Z6292,Z2257,Z2257⟩,⟨Z3506,Z7242,Z3506,Z3506⟩⟩,⟨⟨Z482,(R Z5032 u117 117),Z482,Z482⟩,⟨(R Z1498 u94 94),(R (R Z5500 u27 27) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2485,Z6688,Z2485,Z2485⟩,⟨Z3800,Z7582,Z3800,Z3800⟩⟩,⟨⟨(R u16 Z654 16),Z5152,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1839 u35 35),(R (R Z5689 u100 100) u117 117),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6831,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4274,(R Z7776 u35 35),Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4762 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R (R Z5317 u27 27) u91 91),Z982,Z982⟩,⟨(R u121 Z2125 121),Z6036,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,Z7014,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z338 7),(R Z4917 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1220,(R (R (R Z5444 u27 27) u91 91) u100 100),Z1220,Z1220⟩,⟨(R (R Z2318 u46 46) u61 61),Z6432,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3585,Z7314,Z3585,Z3585⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u27 27),Z5064,(R (R (R Z519 u3 3) u15 15) u27 27),(R (R (R Z519 u3 3) u15 15) u27 27)⟩,⟨(R u28 (R u16 Z1623 16) 28),(R Z5538 u117 117),(R u28 (R u16 Z1623 16) 28),(R u28 (R u16 Z1623 16) 28)⟩,⟨Z2620,Z6742,Z2620,Z2620⟩,⟨Z3881,(R Z7615 u35 35),Z3881,Z3881⟩⟩,⟨⟨(R u71 Z749 71),(R Z5183 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,(R Z5747 u117 117),Z1902,Z1902⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6862,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R (R Z4352 u27 27) u91 91),(R Z7800 u35 35),(R (R Z4352 u27 27) u91 91),(R (R Z4352 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4802 u27 27) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,(R Z5367 u114 114),Z1009,Z1009⟩,⟨(R Z2185 u122 122),Z6120,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3388,Z7059,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4952 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R (R (R Z5463 u27 27) u91 91) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2391 126),Z6504,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3691,Z7493,Z3691,Z3691⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z5093 u27 27) u91 91),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1704 65),(R Z5585 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z6774,Z2660,Z2660⟩,⟨Z4010,Z7656,Z4010,Z4010⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5214 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1961,(R (R Z5806 u114 114) u127 127),Z1961,Z1961⟩,⟨(R (R Z2926 u118 118) u128 128),Z6879,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨(R Z4494 u100 100),(R Z7829 u35 35),(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4842 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5404 u114 114) u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2233,Z6216,Z2233,Z2233⟩,⟨Z3447,(R Z7153 u35 35),Z3447,Z3447⟩⟩,⟨⟨Z453,(R Z4975 u117 117),Z453,Z453⟩,⟨(R u28 Z1406 28),(R (R Z5481 u27 27) u91 91),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2427 u15 15),(R Z6604 u35 35),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3737,(R Z7546 u35 35),Z3737,Z3737⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z5121 u114 114),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1805,(R Z5640 u114 114),Z1805,Z1805⟩,⟨(R u124 Z2710 124),Z6807,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z4150,Z7718,Z4150,Z4150⟩⟩,⟨⟨Z888,Z5259,Z888,Z888⟩,⟨Z2031,(R Z5840 u114 114),Z2031,Z2031⟩,⟨(R u121 Z2962 121),Z6899,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4648 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R Z5271 u114 114),Z907,Z907⟩,⟨Z2041,(R (R Z5849 u117 117) u127 127),Z2041,Z2041⟩,⟨(R u57 Z3030 57),Z6918,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z267,(R Z4855 u117 117),Z267,Z267⟩,⟨Z1079,(R Z5412 u117 117),Z1079,Z1079⟩,⟨Z2240,Z6240,Z2240,Z2240⟩,⟨Z3473,Z7164,Z3473,Z3473⟩⟩,⟨⟨Z464,(R Z4985 u114 114),Z464,Z464⟩,⟨(R (R u28 (R Z1418 u27 27) 28) u60 60),(R (R (R Z5487 u27 27) u91 91) u127 127),(R (R u28 (R Z1418 u27 27) 28) u60 60),(R (R u28 (R Z1418 u27 27) 28) u60 60)⟩,⟨(R Z2449 u103 103),(R Z6640 u35 35),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3756,Z7552,Z3756,Z3756⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5128 u100 100),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R Z1817 u103 103),(R (R Z5649 u117 117) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2735,Z6813,Z2735,Z2735⟩,⟨Z4172,Z7723,Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4739 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R (R Z5299 u114 114) u117 117),Z971,Z971⟩,⟨(R Z2080 u103 103),Z5988,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6967,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23),(R Z4891 u114 114),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5432 u27 27) u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u124 Z2274 124),(R Z6376 u35 35),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3524,Z7266,Z3524,Z3524⟩⟩,⟨⟨Z488,(R Z5042 u114 114),Z488,Z488⟩,⟨(R (R (R Z1578 u15 15) u23 23) u27 27),(R Z5509 u100 100),(R (R (R Z1578 u15 15) u23 23) u27 27),(R (R (R Z1578 u15 15) u23 23) u27 27)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6713,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3824,Z7599,Z3824,Z3824⟩⟩,⟨⟨Z687,Z5162,Z687,Z687⟩,⟨Z1873,(R (R Z5701 u100 100) u127 127),Z1873,Z1873⟩,⟨Z2830,Z6848,Z2830,Z2830⟩,⟨(R (R (R Z4322 u27 27) u91 91) u100 100),Z7782,(R (R (R Z4322 u27 27) u91 91) u100 100),(R (R (R Z4322 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z987 28),(R (R Z5322 u27 27) u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6060,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,Z7023,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4927,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1225,(R (R (R (R Z5450 u27 27) u91 91) u100 100) u117 117),Z1225,Z1225⟩,⟨Z2344,Z6452,Z2344,Z2344⟩,⟨Z3608,Z7347,Z3608,Z3608⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z5073 u27 27) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5561,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2644,Z6753,Z2644,Z2644⟩,⟨Z3886,Z7621,Z3886,Z3886⟩⟩,⟨⟨(R u16 Z773 16),Z5198,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1924,(R (R Z5775 u114 114) u117 117),Z1924,Z1924⟩,⟨Z2884,(R Z6867 u35 35),Z2884,Z2884⟩,⟨(R (R (R Z4368 u27 27) u91 91) u127 127),Z7812,(R (R (R Z4368 u27 27) u91 91) u127 127),(R (R (R Z4368 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R Z4807 u27 27) u91 91) u114 114),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1020 u92 92),Z5379,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2210 u35 35),Z6148,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3417,Z7087,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4957 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R (R Z5468 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2402,Z6524,Z2402,Z2402⟩,⟨Z3710,Z7498,Z3710,Z3710⟩⟩,⟨⟨(R u28 (R u16 Z563 16) 28),(R (R (R Z5098 u27 27) u91 91) u117 117),(R u28 (R u16 Z563 16) 28),(R u28 (R u16 Z563 16) 28)⟩,⟨Z1724,Z5622,Z1724,Z1724⟩,⟨Z2669,Z6794,Z2669,Z2669⟩,⟨Z4030,Z7674,Z4030,Z4030⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5219 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1973 u118 118),(R Z5822 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2946 57),Z6887,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4528,Z7836,Z4528,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4670 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z914 u114 114),Z5277,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2048,(R (R Z5857 u114 114) u117 117),Z2048,Z2048⟩,⟨(R u121 Z3058 121),(R Z6925 u35 35),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z288,Z4865,Z288,Z288⟩,⟨(R u54 Z1086 54),(R (R (R Z5419 u27 27) u91 91) u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2244,Z6260,Z2244,Z2244⟩,⟨Z3493,Z7182,Z3493,Z3493⟩⟩,⟨⟨Z472,(R Z4994 u100 100),Z472,Z472⟩,⟨Z1461,(R (R Z5491 u27 27) u91 91),Z1461,Z1461⟩,⟨Z2454,Z6656,Z2454,Z2454⟩,⟨Z3763,Z7556,Z3763,Z3763⟩⟩,⟨⟨Z646,(R Z5135 u100 100),Z646,Z646⟩,⟨Z1832,(R (R Z5668 u100 100) u117 117),Z1832,Z1832⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6817,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4206 u100 100),Z7729,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨Z35,Z4748,Z35,Z35⟩,⟨(R u28 Z975 28),(R Z5307 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2095 57),Z6008,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z6977,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z324 71),Z4908,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R (R Z5436 u27 27) u91 91),Z1197,Z1197⟩,⟨Z2281,Z6396,Z2281,Z2281⟩,⟨Z3548,(R Z7273 u35 35),Z3548,Z3548⟩⟩,⟨⟨Z492,(R Z5047 u117 117),Z492,Z492⟩,⟨(R (R Z1603 u87 87) u127 127),Z5514,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6724 u35 35),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3840,Z7606,Z3840,Z3840⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5174 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1879,(R Z5711 u114 114),Z1879,Z1879⟩,⟨Z2839,Z6854,Z2839,Z2839⟩,⟨(R (R Z4330 u27 27) u91 91),Z7786,(R (R Z4330 u27 27) u91 91),(R (R Z4330 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4784 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,(R Z5346 u114 114),Z997,Z997⟩,⟨Z2166,Z6084,Z2166,Z2166⟩,⟨Z3375,Z7029,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z364 71),Z4932,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u87 87),(R (R Z5455 u27 27) u91 91),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u126 Z2377 126),Z6472,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3613,Z7383,Z3613,Z3613⟩⟩,⟨⟨Z548,(R Z5082 u114 114),Z548,Z548⟩,⟨(R u65 Z1692 65),(R Z5571 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z6758,Z2648,Z2648⟩,⟨Z3982,Z7625,Z3982,Z3982⟩⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R Z5207 u127 127),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨Z1931,(R Z5787 u127 127),Z1931,Z1931⟩,⟨(R u54 Z2894 54),Z6872,(R u54 Z2894 54),(R u54 Z2894 54)⟩,⟨(R Z4408 u117 117),(R Z7821 u35 35),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨Z184,(R (R (R Z4812 u27 27) u91 91) u127 127),Z184,Z184⟩,⟨Z1032,(R Z5391 u114 114),Z1032,Z1032⟩,⟨Z2217,Z6180,Z2217,Z2217⟩,⟨Z3425,Z7112,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5473 u27 27) u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2407,(R Z6576 u35 35),Z2407,Z2407⟩,⟨Z3716,Z7516,Z3716,Z3716⟩⟩,⟨⟨Z576,Z5108,Z576,Z576⟩,⟨Z1756,Z5629,Z1756,Z1756⟩,⟨Z2678,Z6800,Z2678,Z2678⟩,⟨Z4058,(R Z7698 u35 35),Z4058,Z4058⟩⟩,⟨⟨Z864,(R Z5234 u127 127),Z864,Z864⟩,⟨(R u7 Z1981 7),(R Z5828 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6892,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4562,Z7846,Z4562,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4684 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z940 u3 3) u23 23),Z5285,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2055,(R (R Z5870 u117 117) u127 127),Z2055,Z2055⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6946,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z292,Z4876,Z292,Z292⟩,⟨Z1103,(R (R Z5423 u27 27) u91 91),Z1103,Z1103⟩,⟨Z2251,Z6280,Z2251,Z2251⟩,⟨Z3501,Z7223,Z3501,Z3501⟩⟩,⟨⟨Z479,Z5018,Z479,Z479⟩,⟨Z1487,(R (R (R Z5496 u27 27) u91 91) u114 114),Z1487,Z1487⟩,⟨(R u16 Z2472 16),Z6672,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3783,Z7576,Z3783,Z3783⟩⟩,⟨⟨Z651,(R Z5142 u114 114),Z651,Z651⟩,⟨Z1836,(R (R Z5679 u100 100) u127 127),Z1836,Z1836⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6824,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R Z4240 u117 117),Z7770,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4756 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z979 28),(R (R Z5314 u27 27) u91 91),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2119 121),Z6024,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z7005,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),Z4913,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u23 23),(R (R Z5440 u27 27) u91 91),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3581,Z7282,Z3581,Z3581⟩⟩,⟨⟨(R (R Z516 u15 15) u27 27),(R Z5055 u127 127),(R (R Z516 u15 15) u27 27),(R (R Z516 u15 15) u27 27)⟩,⟨(R u28 Z1611 28),(R Z5520 u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2576,Z6734,Z2576,Z2576⟩,⟨Z3868,(R Z7612 u35 35),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5179 u114 114) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1894 u5 5),(R (R Z5739 u114 114) u117 117),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6859,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R (R (R Z4346 u27 27) u91 91) u114 114),Z7795,(R (R (R Z4346 u27 27) u91 91) u114 114),(R (R (R Z4346 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4799 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,(R (R Z5357 u100 100) u114 114),Z1003,Z1003⟩,⟨Z2177,Z6104,Z2177,Z2177⟩,⟨Z3384,Z7048,Z3384,Z3384⟩⟩,⟨⟨(R Z386 u80 80),Z4947,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1233 u87 87),(R (R Z5459 u27 27) u91 91),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u126 Z2386 126),Z6488,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3663,Z7396,Z3663,Z3663⟩⟩,⟨⟨(R u16 Z553 16),(R (R (R Z5090 u27 27) u91 91) u100 100),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u65 Z1700 65),(R Z5580 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6762,Z2656,Z2656⟩,⟨(R (R Z3992 u27 27) u91 91),Z7632,(R (R Z3992 u27 27) u91 91),(R (R Z3992 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5211 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,Z5799,Z1954,Z1954⟩,⟨Z2914,Z6876,Z2914,Z2914⟩,⟨(R Z4482 u100 100),(R Z7826 u35 35),(R Z4482 u100 100),(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4838 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5397 u114 114),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2224,Z6200,Z2224,Z2224⟩,⟨Z3443,Z7147,Z3443,Z3443⟩⟩,⟨⟨Z436,Z4968,Z436,Z436⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5477 u27 27) u91 91) u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2423 u15 15),Z6592,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3722,(R Z7539 u35 35),Z3722,Z3722⟩⟩,⟨⟨(R Z594 u80 80),Z5117,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5635,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u124 Z2697 124),Z6804,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z4134,Z7706,Z4134,Z4134⟩⟩,⟨⟨Z882,(R Z5246 u127 127),Z882,Z882⟩,⟨(R u7 Z1993 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),Z6896,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u87 87),(R Z5292 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2076,Z5968,Z2076,Z2076⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6963,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z296,(R Z4882 u127 127),Z296,Z296⟩,⟨(R Z1123 u94 94),(R (R (R Z5427 u27 27) u91 91) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2260,Z6352,Z2260,Z2260⟩,⟨Z3517,Z7244,Z3517,Z3517⟩⟩,⟨⟨Z483,(R Z5035 u127 127),Z483,Z483⟩,⟨Z1553,(R (R (R Z5502 u27 27) u91 91) u127 127),Z1553,Z1553⟩,⟨Z2491,Z6700,Z2491,Z2491⟩,⟨Z3818,Z7584,Z3818,Z3818⟩⟩,⟨⟨Z657,(R Z5156 u127 127),Z657,Z657⟩,⟨(R Z1840 u35 35),(R (R Z5692 u100 100) u127 127),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2825,(R Z6832 u35 35),Z2825,Z2825⟩,⟨Z4278,(R Z7777 u35 35),Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4768,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R (R Z5318 u27 27) u91 91),Z983,Z983⟩,⟨(R u121 Z2126 121),Z6040,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z7015,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4920 u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1221,(R (R (R Z5445 u27 27) u91 91) u100 100),Z1221,Z1221⟩,⟨(R (R Z2320 u46 46) u61 61),Z6436,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3586,(R Z7325 u35 35),Z3586,Z3586⟩⟩,⟨⟨Z526,Z5066,Z526,Z526⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5551,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2634 u35 35),Z6743,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3882,(R Z7616 u35 35),Z3882,Z3882⟩⟩,⟨⟨(R u71 Z751 71),Z5184,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1919 u103 103),(R (R Z5749 u117 117) u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z6863 u35 35),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R (R (R Z4354 u27 27) u91 91) u117 117),(R Z7801 u35 35),(R (R (R Z4354 u27 27) u91 91) u117 117),(R (R (R Z4354 u27 27) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4803 u27 27) u91 91),Z141,Z141⟩,⟨Z1012,Z5368,Z1012,Z1012⟩,⟨(R Z2186 u122 122),Z6124,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3390,Z7060,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4953 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5464 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2393 126),(R Z6508 u35 35),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3694,(R Z7494 u35 35),Z3694,Z3694⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z5094 u27 27) u91 91),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1706,(R (R Z5594 u100 100) u117 117),Z1706,Z1706⟩,⟨Z2661,Z6775,Z2661,Z2661⟩,⟨Z4014,Z7661,Z4014,Z4014⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5215 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,(R Z5811 u117 117),Z1963,Z1963⟩,⟨(R (R Z2928 u118 118) u128 128),Z6881,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4502 u100 100),(R Z7830 u35 35),(R Z4502 u100 100),(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4843 u100 100) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5405 u114 114),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2236,Z6220,Z2236,Z2236⟩,⟨Z3469,(R Z7154 u35 35),Z3469,Z3469⟩⟩,⟨⟨Z456,Z4976,Z456,Z456⟩,⟨(R u28 Z1408 28),(R (R (R Z5482 u27 27) u91 91) u114 114),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2431,Z6608,Z2431,Z2431⟩,⟨Z3739,(R Z7547 u35 35),Z3739,Z3739⟩⟩,⟨⟨Z599,(R Z5123 u117 117),Z599,Z599⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5642 u114 114) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6809,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4154,Z7719,Z4154,Z4154⟩⟩,⟨⟨Z892,(R Z5262 u114 114),Z892,Z892⟩,⟨Z2032,(R Z5843 u117 117),Z2032,Z2032⟩,⟨(R u121 Z2963 121),Z6900,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4618 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34579 ok34579)
