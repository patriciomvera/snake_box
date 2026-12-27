import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s28537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043618171436002656284) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 1130534357749841932) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 828753600967917590) (lf 112713566560397) (lf 112713566560397)) (lf 7449944145)) (node (node (lf 112710479126669) (lf 1026915279752052780) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 1130517866685792292) (lf 11745452199) (lf 11745452199)) (node (lf 5906251844) (lf 936849888300892192) (lf 5906251844) (lf 5906251844)) (lf 141303889002688)) (node (node (lf 85771907383428) (lf 8043645209526441345082) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405487) (lf 1130531063107223622) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338127) (lf 855785096081817648) (lf 6510338127) (lf 6510338127)) (lf 3244383)) (node (node (lf 6375858207) (lf 1035937872572366920) (lf 6375858207) (lf 6375858207)) (node (lf 113263121064130) (lf 8559964871516177481748) (lf 113263121064130) (lf 113263121064130)) (node (lf 61029808136231) (lf 8560262135479863541828) (lf 61029808136231) (lf 61029808136231)) (lf 864793387331960856))) (node (node (node (lf 1597579) (lf 1116978477548617756) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 1103512760522489876) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 909828289865531414) (lf 7449747535) (lf 7449747535)) (lf 2007219)) (node (node (lf 1302673) (lf 900822184887795764) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 1130531060959739942) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973401625) (lf 7231916400593078714404) (lf 5973401625) (lf 5973401625)) (lf 3162383)) (node (node (lf 48930482233367) (lf 9150566947541339553850) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197744825) (lf 5682263784414951669772) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332689952801) (lf 8781623053369664536624) (lf 53332689952801) (lf 53332689952801)) (lf 7113965579)) (node (node (lf 35736342732817) (lf 9150611993433217990732) (lf 35736342732817) (lf 35736342732817)) (node (lf 468422745127460934) (lf 7305649324896429572116) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 7047274597) (lf 8560289163674697580624) (lf 7047274597) (lf 7047274597)) (lf 1008916274136809496))) (node (node (node (lf 10000375941) (lf 94563771777068) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1130534358420930582) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8191327228716233981974) (lf 16040845519) (lf 16040845519)) (lf 8121024600)) (node (node (lf 5436219409) (lf 1008916274136809524) (lf 5436219409) (lf 5436219409)) (node (lf 29140413874196) (lf 1130514568956166192) (lf 29140413874196) (lf 29140413874196)) (node (lf 103972048137830297584074776) (lf 828755801064947750) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3244315)) (node (node (lf 102815008776339) (lf 918839884214009920) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 6051207673089068548108) (lf 13356277955) (lf 13356277955)) (node (lf 8302034753247350751392) (lf 936857586492899398) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 837755296490422296)) (node (node (lf 1008911880453079196) (lf 126450951569494) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107668971721) (lf 909828289731313684) (lf 128107668971721) (lf 128107668971721)) (lf 128108608659657) (lf 7114244120))) (node (node (node (lf 1138699) (lf 8043645201829859950636) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 1130496975696117792) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085524113) (lf 8560027928508030550048) (lf 123709085524113) (lf 123709085524113)) (lf 2056429)) (node (node (lf 10134659219) (lf 1008926169741606964) (lf 10134659219) (lf 10134659219)) (node (lf 34088820293658) (lf 138004682702958) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245001371) (lf 8560172046994641551398) (lf 122610245001371) (lf 122610245001371)) (lf 3227975)) (node (node (lf 88521223348365) (lf 1035933474525855808) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 7969759128750899150860) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1071978769453793374) (lf 1876069) (lf 1876069)) (lf 94563771711512)) (node (node (lf 12013887651) (lf 1035953265735155812) (lf 12013887651) (lf 12013887651)) (node (lf 981897982156300426) (lf 7969903248337021779988) (lf 981897982156300426) (lf 981897982156300426)) (lf 15906676909) (lf 8043555121041219354652)))) (node (node (node (node (lf 155659) (lf 8043645193033766928412) (lf 155659) (lf 155659)) (node (lf 11678310562) (lf 1103472078591655956) (lf 11678310562) (lf 11678310562)) (node (lf 114912724033677) (lf 7969741119849947774998) (lf 114912724033677) (lf 114912724033677)) (lf 7382827088)) (node (node (lf 112711552835717) (lf 8265123224305089069100) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 1130534359360454692) (lf 16040452263) (lf 16040452263)) (node (lf 5906137108) (lf 7969903254934091546656) (lf 5906137108) (lf 5906137108)) (lf 3219847)) (node (node (lf 10470203524) (lf 864793390150582330) (lf 10470203524) (lf 10470203524)) (node (lf 105565935583390) (lf 1130531063375659082) (lf 105565935583390) (lf 105565935583390)) (node (lf 105784551419033653416149022) (lf 936849889374634032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3285391)) (node (node (lf 14966595743) (lf 1026932871938097228) (lf 14966595743) (lf 14966595743)) (node (lf 126457663250626) (lf 6051252713483388846100) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407277777063) (lf 8560226107782356140102) (lf 131407277777063) (lf 131407277777063)) (lf 1008908577555300376))) (node (node (node (lf 873787397950750852) (lf 981870487788011548) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267569981440010) (lf 1130493676490096662) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 1044936278686892054) (lf 6375989319) (lf 6375989319)) (lf 2023603)) (node (node (lf 1433739) (lf 1116994970222805044) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 1130507971483648042) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882121) (lf 891813892295540772) (lf 66526426882121) (lf 66526426882121)) (lf 3293455)) (node (node (lf 1269787) (lf 1035930175990972474) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 6272559594774731063308) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332220182560) (lf 891817192172601406) (lf 53332220182560) (lf 53332220182560)) (lf 1008908577555300359)) (node (node (lf 87046200935750735069642768) (lf 1008926169741606998) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128106595147973) (lf 7231871355800711905300) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 8781695132953935151192) (lf 7047274569) (lf 7047274569)) (lf 1117002666804314136))) (node (node (node (lf 13221666949) (lf 1035922479140732972) (lf 13221666949) (lf 13221666949)) (node (lf 24741830492172) (lf 1130496975293464602) (lf 24741830492172) (lf 24741830492172)) (node (lf 6510223439) (lf 8781695096670051434518) (lf 6510223439) (lf 6510223439)) (lf 136905775456441)) (node (node (lf 14026940557) (lf 1117002666804314164) (lf 14026940557) (lf 14026940557)) (node (lf 4161159206) (lf 1130525564072607792) (lf 4161159206) (lf 4161159206)) (node (lf 16644833497) (lf 891813892429758502) (lf 16644833497) (lf 16644833497)) (lf 3211553)) (node (node (lf 8043492070650799079562) (lf 105560230510656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 828744804203675660) (lf 15235342531) (lf 15235342531)) (node (lf 9445746396616225063072) (lf 1071965575314260038) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 85767678558232)) (node (node (lf 2617548835) (lf 1008926170412744794) (lf 2617548835) (lf 2617548835)) (node (lf 8560262142083443769540) (lf 1071957876316946452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108541542600) (lf 119853881704472))) (node (node (node (lf 614411) (lf 9150449846254446313516) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1130512368859136032) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 8560036935707285307424) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105565)) (node (node (lf 10403111059) (lf 1117012562409111604) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 1130517868430622782) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 8560226090190170095654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244363)) (node (node (lf 990878240020267148) (lf 8486421118188385828936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026932878649893058) (lf 882806691430170636) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 55531914428452) (lf 8560181067388035842110) (lf 55531914428452) (lf 55531914428452)) (lf 94565113888792)) (node (node (lf 29140078338083) (lf 1130484879725854732) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388921925) (lf 8560262109091584475156) (lf 44535388921925) (lf 44535388921925)) (lf 7449960551) (lf 864776894657495068)))) (node (node (node (node (lf 548899) (lf 9150449837458353291292) (lf 548899) (lf 548899)) (node (lf 126455515504802) (lf 1103478675661520916) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707800064226900869260) (lf 7231916392896497319958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811091)) (node (node (lf 7527046280383705464964) (lf 8486511174787770613804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 138001058676774) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641470535) (lf 8560262115688654241824) (lf 52232641470535) (lf 52232641470535)) (lf 3285391)) (node (node (lf 84023517438318590189256710) (lf 918836585679126586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581121) (lf 1130534362313244752) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 1071957878195994672) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 85763786211335)) (node (node (lf 12819095703) (lf 8265123241897275113548) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 7674566191972782178324) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 8781650087062056714310) (lf 131407143297191) (lf 131407143297191)) (lf 1116994970222805016))) (node (node (node (lf 4630618117) (lf 9150593952646429409308) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 138001058545686) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 8191210135125922136086) (lf 14027448519) (lf 14027448519)) (lf 1859795)) (node (node (lf 1695919) (lf 981890277923356724) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1130517867088445482) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1044936279626416164) (lf 8120967257) (lf 8120967257)) (lf 3227925)) (node (node (lf 85232590831888008332066826) (lf 900825484362317888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231119024) (lf 7231790286609372577804) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025179297) (lf 1071961177267748926) (lf 123710025179297) (lf 123710025179297)) (lf 981896878281670732)) (node (node (lf 123705863954589) (lf 1117012562409111638) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668906183) (lf 8560036929110215540756) (lf 128107668906183) (lf 128107668906183)) (lf 8121032805) (lf 1026932871938015256))) (node (node (node (lf 581639) (lf 7379535393577343860780) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 1130511268944838682) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223433) (lf 828753601236353050) (lf 6510223433) (lf 6510223433)) (lf 9445854497302812360920)) (node (node (lf 11879587985) (lf 112157300195380) (lf 11879587985) (lf 11879587985)) (node (lf 16644571321) (lf 134703329247300) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 999900283486847014) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 1286173) (lf 8486484164185122619456) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 6125039685380314759180) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 972891881070067792) (lf 7181492323) (lf 7181492323)) (lf 1035913683047514136)) (node (node (lf 6644129827) (lf 1035947768177016922) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 7674728321559367811092) (lf 58829979607107) (lf 58829979607107)) (lf 61030076801099) (lf 123152416636952))) (node (node (node (lf 1663115) (lf 900814490588217388) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1130534359092019232) (lf 7449468971) (lf 7449468971)) (node (lf 712787) (lf 7674638256163890004000) (lf 712787) (lf 712787)) (lf 1153058959936815324)) (node (node (lf 14161240211) (lf 1117015860944044084) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 1130534361105285182) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853149) (lf 8781623047872106397734) (lf 14832853149) (lf 14832853149)) (lf 3178833)) (node (node (lf 2214846487) (lf 1035937872303800392) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878649892996) (lf 1044936278015803404) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 8560262132181328658494) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 112155286732824)) (node (node (lf 6778429477) (lf 1130493675819008012) (lf 6778429477) (lf 6778429477)) (node (lf 43985633099844) (lf 6125012669280108625942) (lf 43985633099844) (lf 43985633099844)) (lf 7449960551) (lf 981870486713958428)))) (node (node (node (node (lf 1335429) (lf 981870486714236956) (lf 1335429) (lf 1335429)) (node (lf 7046832165) (lf 1130507970007253012) (lf 7046832165) (lf 7046832165)) (node (lf 1695823) (lf 8191147084731138834454) (lf 1695823) (lf 1695823)) (lf 2023669)) (node (node (lf 385031) (lf 1035922479409578028) (lf 385031) (lf 385031)) (node (lf 401453) (lf 1130514568285077542) (lf 401453) (lf 401453)) (node (lf 1777753) (lf 7969741127546529169444) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 1294487) (lf 1116994970223034426) (lf 1294487) (lf 1294487)) (node (lf 35738289045536) (lf 1130534363252768862) (lf 35738289045536) (lf 35738289045536)) (node (lf 122610177917086) (lf 7969930285327948841008) (lf 122610177917086) (lf 122610177917086)) (lf 981879282806915079)) (node (node (lf 1318945) (lf 8486511192379956658252) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 6272631656766815633428) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076843046387410583718) (lf 8781695125257353756746) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1035933474257109016))) (node (node (node (lf 1155205) (lf 1116978477548781596) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 1130517865746268182) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 7969903249436533407766) (lf 14966972619) (lf 14966972619)) (lf 2040053)) (node (node (lf 3288473613) (lf 1116998268757737524) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 134702523875376) (lf 12550824099) (lf 12550824099)) (node (lf 8120901657) (lf 7969930278730879074340) (lf 8120901657) (lf 8120901657)) (lf 3277079)) (node (node (lf 120407194837147) (lf 8043699256020504772672) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 7969660049559096819724) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 972885284000301124) (lf 123709890896033) (lf 123709890896033)) (lf 1117015860944044039)) (node (node (lf 123708011454621) (lf 1117015860944044118) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027399365) (lf 7969786154746709934100) (lf 14027399365) (lf 14027399365)) (lf 8121032777) (lf 119852807929880))) (node (node (node (lf 13422952580) (lf 837764095804915756) (lf 13422952580) (lf 13422952580)) (node (lf 792728653582860428) (lf 1130531060154433562) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573321) (lf 8191327230915257237530) (lf 123709085573321) (lf 123709085573321)) (lf 9445854496202495295672)) (node (node (lf 1543675923) (lf 125351037157428) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 138002669437008) (lf 1531963) (lf 1531963)) (node (lf 51683154018330) (lf 8560145025396877279270) (lf 51683154018330) (lf 51683154018330)) (lf 3195205)) (node (node (lf 18143888187405) (lf 8486511185782886891584) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 828752500785184780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 999917876880851032) (lf 15369789635) (lf 15369789635)) (lf 837764092583575576)) (node (node (lf 15235063971) (lf 9150612004428334268512) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 7969885233938512265236) (lf 120410282221763) (lf 120410282221763)) (lf 60480320978986) (lf 136347495776280))) (node (node (node (lf 81000833945388945089052676) (lf 8486421102795223040044) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 134702523777060) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 855785095008075808) (lf 14698569875) (lf 14698569875)) (lf 770110)) (node (node (lf 1946361877) (lf 1117019159478976564) (lf 1946361877) (lf 1946361877)) (node (lf 532543) (lf 1130514570432561222) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 828759099868315690) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 4228112411) (lf 1008916274808094792) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 6493929535256949604372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 7969885260326791331908) (lf 1892455) (lf 1892455)) (lf 125351036878872)) (node (node (lf 125905692565637) (lf 134702523580428) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301387) (lf 6272631657866327261206) (lf 121510062301387) (lf 121510062301387)) (lf 131407076245678) (lf 85769020932124))))) (node (node (node (node (node (lf 155653) (lf 837755299711893532) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 1130485979774369812) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793849485) (lf 7231871356900223533078) (lf 121509793849485) (lf 121509793849485)) (lf 7449944113)) (node (node (lf 112711552868493) (lf 1035922479141011500) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 1103500666968145956) (lf 12819226795) (lf 12819226795)) (node (lf 5906251796) (lf 972878685319921696) (lf 5906251796) (lf 5906251796)) (lf 3162371)) (node (node (lf 85771907383428) (lf 8265006138411358617658) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 1130534361642156102) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376087639) (lf 882806693846089776) (lf 6376087639) (lf 6376087639)) (lf 3277151)) (node (node (lf 10805829787) (lf 9150620998433449492552) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177416278210) (lf 6125012668180596998164) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 495453140528414758) (lf 8781695121958818873412) (lf 495453140528414758) (lf 495453140528414758)) (lf 918836583665713176))) (node (node (node (lf 1335443) (lf 8265123215508996046876) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 1130534358286712852) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 936849887629803542) (lf 5302214727) (lf 5302214727)) (lf 2056439)) (node (node (lf 1433745) (lf 102260353220660) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1130534359494672422) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 7969786163542802956324) (lf 53332287348809) (lf 53332287348809)) (lf 3211535)) (node (node (lf 48930482233365) (lf 1008908578226700346) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691323553) (lf 5903624713299868942348) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332287299617) (lf 8781650074967428808752) (lf 53332287299617) (lf 53332287299617)) (lf 136348770959412)) (node (node (lf 53330676293661) (lf 1035940071595622476) (lf 53330676293661) (lf 53330676293661)) (node (lf 468422745127460932) (lf 7969732111551181389844) (lf 468422745127460932) (lf 468422745127460932)) (node (lf 66527500755045) (lf 8781650092559614853200) (lf 66527500755045) (lf 66527500755045)) (lf 1026930672914726936))) (node (node (node (lf 11074117765) (lf 981879282806980652) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1130491477735243802) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 8560262110191096102934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 991336)) (node (node (lf 1187981) (lf 1026930672914726964) (lf 1187981) (lf 1187981)) (node (lf 3557064724) (lf 1130517867491098672) (lf 3557064724) (lf 3557064724)) (node (lf 136904298930377) (lf 828759099599880230) (lf 136904298930377) (lf 136904298930377)) (lf 3277083)) (node (node (lf 120409073901723) (lf 9150503900445091135552) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 6124994649384040972300) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397716005191840) (lf 972886383511928902) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 864776894657298456)) (node (node (lf 1008911880453079184) (lf 136347495776342) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564335817) (lf 936849887495585812) (lf 14564335817) (lf 14564335817)) (lf 136904835915977) (lf 136347495612440))) (node (node (node (lf 106507) (lf 8412580083304722071596) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1130500274231050272) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 6494001599448057430048) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056413)) (node (node (lf 10403094675) (lf 1026940568519524404) (lf 10403094675) (lf 10403094675)) (node (lf 32438948806682) (lf 1130511271360757822) (lf 32438948806682) (lf 32438948806682)) (node (lf 120410684874907) (lf 7969885243834116915238) (lf 120410684874907) (lf 120410684874907)) (lf 3260743)) (node (node (lf 720662262378037388) (lf 9150620994035402981440) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342661) (lf 828759097855049740) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139018789) (lf 1071984267011932264) (lf 57731139018789) (lf 57731139018789)) (lf 1008900880973791256)) (node (node (lf 15235113123) (lf 9150621013826612281444) (lf 15235113123) (lf 15235113123)) (node (lf 981896882577490058) (lf 7969930269934786052116) (lf 981896882577490058) (lf 981896882577490058)) (lf 15906480301) (lf 8412490002516081475612)))) (node (node (node (node (lf 548875) (lf 8412580074508629049372) (lf 548875) (lf 548875)) (node (lf 126455515504802) (lf 1130493676355878932) (lf 126455515504802) (lf 126455515504802)) (node (lf 130306155323533) (lf 8781397859094644441110) (lf 130306155323533) (lf 130306155323533)) (lf 7382827056)) (node (node (lf 112711552966797) (lf 981879283881033772) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 1130496976098770982) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 8560226086891635212320) (lf 52232775721031) (lf 52232775721031)) (lf 3227907)) (node (node (lf 1237015) (lf 9150449853951027707962) (lf 1237015) (lf 1237015)) (node (lf 864796144299262110) (lf 1130534361910591562) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195727) (lf 972878686393663536) (lf 123710025195727) (lf 123710025195727)) (lf 3252619)) (node (node (lf 10671579287) (lf 1035940071327055948) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 6125039689778361270292) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 8560262136579375169606) (lf 135805324288199) (lf 135805324288199)) (lf 1026922976333217816))) (node (node (node (lf 1089541) (lf 9150566931048665137180) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 1130494776001740822) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 1071957876451164182) (lf 7449731143) (lf 7449731143)) (lf 2056419)) (node (node (lf 1695883) (lf 900825483422728244) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 1130511270018580522) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106505241) (lf 936849888569327652) (lf 48934106505241) (lf 48934106505241)) (lf 3326223)) (node (node (lf 50031738724379) (lf 9150620990736868098106) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695649) (lf 6493920523659648335884) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212121) (lf 936853188446388286) (lf 123710025212121) (lf 123710025212121)) (lf 102261695397895)) (node (node (lf 87046201075363972919820304) (lf 1026940568519524438) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490512069) (lf 7305658332095684329492) (lf 13490512069) (lf 13490512069)) (node (lf 860263) (lf 8781695136252470034526) (lf 860263) (lf 860263)) (lf 112155958018072))) (node (node (node (lf 13221798021) (lf 94565113954348) (lf 13221798021) (lf 13221798021)) (node (lf 26391299260428) (lf 1130500273828397082) (lf 26391299260428) (lf 26391299260428)) (node (lf 53331750395977) (lf 6125039693076896153626) (lf 53331750395977) (lf 53331750395977)) (lf 141303956185305)) (node (node (lf 1319057) (lf 112155958018100) (lf 1319057) (lf 1319057)) (node (lf 4161159190) (lf 1103509463866605616) (lf 4161159190) (lf 4161159190)) (node (lf 16644776136) (lf 909828290939273254) (lf 16644776136) (lf 16644776136)) (lf 3244321)) (node (node (lf 8043618172539944263818) (lf 1116998268757917760) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161633475) (lf 6125012663782550487052) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 936859785516154954) (lf 1859683) (lf 1859683)) (lf 981870486713761816)) (node (node (lf 2885984291) (lf 9150593986731289870426) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 7969849205141493235732) (lf 1663051) (lf 1663051)) (lf 1117020816129425608) (lf 1117012562409111576))) (node (node (node (lf 1155211) (lf 7527172396562072010796) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1130514567882424352) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322158224) (lf 828759099197227040) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007277)) (node (node (lf 12013723795) (lf 1026943867054456884) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 1130525565012131902) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224362949183415074970) (lf 8781587019075087368230) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260747)) (node (node (lf 990879889489035404) (lf 918844282260521032) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 918844288368394372) (lf 909828289194442764) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474425541) (lf 8781541996272953114686) (lf 128108474425541) (lf 128108474425541)) (lf 1116987273641295896)) (node (node (lf 55528894275619) (lf 1130485979237498892) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 8781623037976501747732) (lf 44535388921869) (lf 44535388921869)) (lf 909419) (lf 900805692213329948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043699236229295472668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 1130500273425743892) (lf 3288653861) (lf 3288653861)) (node (lf 8707854109071898132620) (lf 7305703369191469744150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811059)) (node (node (lf 7527046286980976582794) (lf 1008900881645305900) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 401455) (lf 1130507971215212582) (lf 401455) (lf 401455)) (node (lf 52232641372183) (lf 8560289137286418513952) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 10604437650) (lf 981886979388653626) (lf 10604437650) (lf 10604437650)) (node (lf 35738356162593) (lf 1103509466550960216) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373598) (lf 7969885249331675054128) (lf 123160269373598) (lf 123160269373598)) (lf 7113736203)) (node (node (lf 14966579351) (lf 8486484170782192386124) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852103) (lf 7969714097152671875092) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394310) (lf 8781695123058330501190) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 105558888153112))) (node (node (node (lf 2483200005) (lf 9150611967044938924060) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 1130507970141470742) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 8560172038198548529174) (lf 14966989007) (lf 14966989007)) (lf 1859763)) (node (node (lf 927837191354318986) (lf 1008911876090232884) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 434227) (lf 1130522265135022122) (lf 434227) (lf 434227)) (node (lf 6510288921) (lf 1071957877390688292) (lf 6510288921) (lf 6510288921)) (lf 3162391)) (node (node (lf 85232590957989897477251082) (lf 8265042170506912530496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620231119008) (lf 7305577262904345001996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490641) (lf 891820490707484740) (lf 141302345490641) (lf 141302345490641)) (lf 1117004865827602439)) (node (node (lf 123708011454623) (lf 1026943867054456918) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564270279) (lf 6494019607249497178132) (lf 14564270279) (lf 14564270279)) (lf 7047258185) (lf 1035940071326973976))) (node (node (node (lf 13490069637) (lf 7527109346167288709164) (lf 13490069637) (lf 13490069637)) (node (lf 95119232770189) (lf 1130514567479771162) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 882806692369694746) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445854497302812360888)) (node (node (lf 14027071633) (lf 1117004865827602484) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 134703463465030) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 1044936279760633894) (lf 50033349713947) (lf 50033349713947)) (lf 3309867)) (node (node (lf 18143888236565) (lf 981890278997311552) (lf 18143888236565) (lf 18143888236565)) (node (lf 5167980613) (lf 6493974566855176880140) (lf 5167980613) (lf 5167980613)) (node (lf 7181459523) (lf 999913478834339920) (lf 7181459523) (lf 7181459523)) (lf 85769020735512)) (node (node (lf 11208532131) (lf 9150621008329054142554) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 7969876226739257507860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 61030076604459) (lf 1117015860944044056))) (node (node (node (lf 1155085) (lf 918828887755554860) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1130494776941264932) (lf 4228243495) (lf 4228243495)) (node (lf 745555) (lf 7969786161343779700768) (lf 745555) (lf 745555)) (lf 7449862207)) (node (node (lf 7748434236364146507923) (lf 125351439925300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1130514570298343492) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 8560289140584953397286) (lf 15101305037) (lf 15101305037)) (lf 3211601)) (node (node (lf 4228128799) (lf 109958277021768) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 8781695091172493295628) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 8781623061066245931070) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 5771788312)) (node (node (lf 29140078338053) (lf 1130494775330652172) (lf 29140078338053) (lf 29140078338053)) (node (lf 42336164282380) (lf 828747003898052630) (lf 42336164282380) (lf 42336164282380)) (lf 7449960527) (lf 1008892084880834588)))) (node (node (node (node (lf 1597573) (lf 1008892084881113116) (lf 1597573) (lf 1597573)) (node (lf 6979715108) (lf 1103496267847827476) (lf 6979715108) (lf 6979715108)) (node (lf 5436465227) (lf 855785094336987158) (lf 5436465227) (lf 5436465227)) (lf 2056437)) (node (node (lf 647215) (lf 9150620983040286703660) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 1130517866820010022) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288983) (lf 828755800930730020) (lf 6510288983) (lf 6510288983)) (lf 3260685)) (node (node (lf 10604437650) (lf 8265123232001670463546) (lf 10604437650) (lf 10604437650)) (node (lf 4362469408) (lf 1103512766159634536) (lf 4362469408) (lf 4362469408)) (node (lf 1843297) (lf 8781587024572645507120) (lf 1843297) (lf 1843297)) (lf 981879286095626284)) (node (node (lf 53328528793625) (lf 1008918473831350348) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729796874309) (lf 6493992585651732906004) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 8191327260602071187536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1116998268757737496))) (node (node (node (lf 1220741) (lf 837764092583641132) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 1130525562327777302) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 7969930271034297679894) (lf 16040714443) (lf 16040714443)) (lf 2007269)) (node (node (lf 5435957261) (lf 918844280247222324) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1130507971886301232) (lf 12550824083) (lf 12550824083)) (node (lf 53332287234073) (lf 8191327236412815376420) (lf 53332287234073) (lf 53332287234073)) (lf 3326231)) (node (node (lf 102814874558611) (lf 8265060184905422045248) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 8191020978444014092300) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 999906881764573252) (lf 123709622460577) (lf 123709622460577)) (lf 1117015860944044043)) (node (node (lf 123708011454609) (lf 1035953265466703958) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107668906181) (lf 855785094202769428) (lf 128107668906181) (lf 128107668906181)) (lf 991337) (lf 123151745466392))) (node (node (node (lf 1638532) (lf 9150422824656682041388) (lf 1638532) (lf 1638532)) (node (lf 1062946280693907620) (lf 1130534358689366042) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556937) (lf 6125057710773940551712) (lf 123709085556937) (lf 123709085556937)) (lf 2056411)) (node (node (lf 1812111379) (lf 126450683002932) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115739) (lf 134704671424600) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033282596890) (lf 8781505954281794551846) (lf 50033282596890) (lf 50033282596890)) (lf 3227973)) (node (node (lf 15944663597068) (lf 1008911876761583680) (lf 15944663597068) (lf 15944663597068)) (node (lf 112713432342723) (lf 7969732107153134878732) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 1044953873154637912) (lf 15369789603) (lf 15369789603)) (lf 864785690750451736)) (node (node (lf 11476983971) (lf 1035951066711900256) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 8191246162823429537812) (lf 120410416439491) (lf 120410416439491)) (lf 60480320782378) (lf 774704901304713244))) (node (node (node (lf 81000834017446539126980612) (lf 9150503889449974857772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 1130507971080994852) (lf 11879702695) (lf 11879702695)) (node (lf 119860928987282) (lf 882806692772347936) (lf 119860928987282) (lf 119860928987282)) (lf 17249018081)) (node (node (lf 3556974613) (lf 136347495776308) (lf 3556974613) (lf 3556974613)) (node (lf 4362592303) (lf 1130517868967493702) (lf 4362592303) (lf 4362592303)) (node (lf 53332690034775) (lf 7969786166841337839658) (lf 53332690034775) (lf 53332690034775)) (lf 3178841)) (node (node (lf 6375596059) (lf 9150593976835685220424) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 828744804740546580) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616135) (lf 8560181070686570725444) (lf 61029942616135) (lf 61029942616135)) (lf 126450682724376)) (node (node (lf 94569074278532) (lf 1130507969470382092) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 6493992586751244533782) (lf 130306155323595) (lf 130306155323595)) (lf 16040706222) (lf 1116978477548339228))))) (node (node (node (node (node (lf 286725) (lf 9150422815860589019164) (lf 286725) (lf 286725)) (node (lf 319523) (lf 1130488178797658132) (lf 319523) (lf 319523)) (node (lf 130305886871693) (lf 7305658333195195957270) (lf 130305886871693) (lf 130305886871693)) (lf 7449747505)) (node (node (lf 95118293049477) (lf 94565114232876) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1130525563267301412) (lf 16040452267) (lf 16040452267)) (node (lf 48384015106068) (lf 999900283084193824) (lf 48384015106068) (lf 48384015106068)) (lf 3187075)) (node (node (lf 10470203538) (lf 8412580091001303466042) (lf 10470203538) (lf 10470203538)) (node (lf 864796144299262110) (lf 1130517869235929162) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087631) (lf 891813893100847152) (lf 6376087631) (lf 6376087631)) (lf 3318163)) (node (node (lf 10805829783) (lf 981896874993303628) (lf 10805829783) (lf 10805829783)) (node (lf 126457260597442) (lf 828747003763834900) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805726957799) (lf 8781560015069509140550) (lf 135805726957799) (lf 135805726957799)) (lf 102260353220632))) (node (node (node (lf 1597587) (lf 8412697168098940895260) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1130488178931875862) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 972878684648833046) (lf 6375989323) (lf 6375989323)) (lf 2023651)) (node (node (lf 1695889) (lf 1008908577555300404) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 1130500274902138922) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 855785095276511268) (lf 66526963769431) (lf 66526963769431)) (lf 3244303)) (node (node (lf 396334361072549908) (lf 9150593969139103825978) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 141300197744817) (lf 6051198665889813790732) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332622901328) (lf 8781695110963702595632) (lf 53332622901328) (lf 53332622901328)) (lf 918836587893719098)) (node (node (lf 53330676293657) (lf 9150621000632472748108) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912455614661) (lf 8191093040436098662420) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274597) (lf 8560289168072744091736) (lf 7047274597) (lf 7047274597)) (lf 1035937872303685656))) (node (node (node (lf 13221601413) (lf 1008900880973856812) (lf 13221601413) (lf 13221601413)) (node (lf 26391299309604) (lf 1130493676758532122) (lf 26391299309604) (lf 26391299309604)) (node (lf 1712209) (lf 8781623039076013375510) (lf 1712209) (lf 1712209)) (lf 991320)) (node (node (lf 10805715085) (lf 1035937872303685684) (lf 10805715085) (lf 10805715085)) (node (lf 4228276247) (lf 1103500667773452336) (lf 4228276247) (lf 4228276247)) (node (lf 136354476007624) (lf 855785095410728998) (lf 136354476007624) (lf 136354476007624)) (lf 3326235)) (node (node (lf 120409073868947) (lf 981890277923536960) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 6272568601973985820684) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 999907981276201030) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 900805692213133336)) (node (node (lf 1008911880453062800) (lf 8412724223781565628506) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15638077641) (lf 999900282278887444) (lf 15638077641) (lf 15638077641)) (lf 136904835899593) (lf 1008926169741606936))) (node (node (node (lf 221195) (lf 8486367059599694495788) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 134702523744288) (lf 3288719403) (lf 3288719403)) (node (lf 8265082710607389065360) (lf 828753601639006240) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2105589)) (node (node (lf 12013707411) (lf 1035947767908483124) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1130512370872401982) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 8191246172719034187814) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3342663)) (node (node (lf 990879889489084564) (lf 1116998268758081600) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 7969786150348663422988) (lf 125907571875973) (lf 125907571875973)) (node (lf 57181383442500) (lf 7969885257028256448574) (lf 57181383442500) (lf 57181383442500)) (lf 1026915279751708696)) (node (node (lf 8338730055520019054755) (lf 1117018059967381604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982089117834) (lf 8560226080294565445652) (lf 981897982089117834) (lf 981897982089117834)) (lf 130307430383788) (lf 774704904928591900)))) (node (node (node (node (lf 286739) (lf 8486367050803601473564) (lf 286739) (lf 286739)) (node (lf 15436406946) (lf 1130494775867523092) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132676) (lf 6494019608349008805910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7382630448)) (node (node (lf 6346382602072256233604) (lf 9150566939844758159404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 1130500274633703462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 8781587015776552484896) (lf 52232775720983) (lf 52232775720983)) (lf 3252619)) (node (node (lf 47830836387863) (lf 8043699252721969889338) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565935485086) (lf 1130525566220091472) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195679) (lf 999900284157935664) (lf 123710025195679) (lf 123710025195679)) (lf 3187075)) (node (node (lf 12819095707) (lf 112157300277324) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 828750302298767380) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288167) (lf 8781623065464292442182) (lf 135805324288167) (lf 135805324288167)) (lf 1035930175722176536))) (node (node (node (lf 1409392645) (lf 8412724189696705167388) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 1130496975025029142) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 7305766419586253045782) (lf 7449862223) (lf 7449862223)) (lf 2056403)) (node (node (lf 1433759) (lf 918839882200645684) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 1130512369530224682) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426882073) (lf 972878685588357156) (lf 66526426882073) (lf 66526426882073)) (lf 3178773)) (node (node (lf 50031738740763) (lf 1116994970223198266) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197630113) (lf 828743704692031500) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212113) (lf 972881985465417790) (lf 123710025212113) (lf 123710025212113)) (lf 102263910383674)) (node (node (lf 87046201075363972919787536) (lf 1035947767908483158) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119311039013063) (lf 7674593213570546450452) (lf 119311039013063) (lf 119311039013063)) (lf 8121032807) (lf 981896874993221656))) (node (node (node (lf 188423) (lf 1116987273641361452) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 138001058578458) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448841) (lf 828750302701420570) (lf 5436448841) (lf 5436448841)) (lf 141303956185273)) (node (node (lf 1450129) (lf 981896874993221684) (lf 1450129) (lf 1450129)) (node (lf 3355754518) (lf 1130534360165761072) (lf 3355754518) (lf 3355754518)) (node (lf 136354476007624) (lf 936849888703545382) (lf 136354476007624) (lf 136354476007624)) (lf 3277089)) (node (node (lf 8043618171440365453450) (lf 8265123235300205346880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235375299) (lf 828747003226963980) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 999910180299456586) (lf 6913040483) (lf 6913040483)) (lf 1008892084880637976)) (node (node (lf 2886000675) (lf 1026940568922259546) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 7305793440084505690132) (lf 58829979623499) (lf 58829979623499)) (lf 136355080093896) (lf 1026943867054456856))) (node (node (node (lf 1269899) (lf 900814489246040108) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1130517866417356832) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229187940496) (lf 7231916398394055458848) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2007261)) (node (node (lf 14161207443) (lf 1035951066443415604) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 1130531062570352702) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305051) (lf 8191327237512327004198) (lf 15101305051) (lf 15101305051)) (lf 3293515)) (node (node (lf 1302559) (lf 9150503904843137646664) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 936849886958714892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 8781587032269226901566) (lf 128108474179749) (lf 128108474179749)) (lf 102258474123288)) (node (node (lf 3557138469) (lf 1130488178260787212) (lf 3557138469) (lf 3557138469)) (node (lf 42336231399437) (lf 8560289130689348747284) (lf 42336231399437) (lf 42336231399437)) (lf 909415) (lf 918820090991247388)))) (node (node (node (node (lf 1138821) (lf 918820093004709916) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 134702523645972) (lf 7046750245) (lf 7046750245)) (node (lf 8707854107422429315212) (lf 7674638250666331865110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987)) (node (node (lf 7527046286980775231620) (lf 9150593961442522431532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477615) (lf 1130511269750145062) (lf 4362477615) (lf 4362477615)) (node (lf 423386749323591750) (lf 8781695102167609573408) (lf 423386749323591750) (lf 423386749323591750)) (lf 3178765)) (node (node (lf 10604437650) (lf 1008908577555529786) (lf 10604437650) (lf 10604437650)) (node (lf 4362584112) (lf 1103512765085892696) (lf 4362584112) (lf 4362584112)) (node (lf 1008928926708908190) (lf 8191246178216592326704) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 85769020735495)) (node (node (lf 14966841503) (lf 981896876067078220) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874311) (lf 8560009907512451268628) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 8781623067663315697738) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1008911876090232856))) (node (node (node (lf 4630683653) (lf 1035913683316555804) (lf 4630683653) (lf 4630683653)) (node (lf 837765199746654346) (lf 1130512368188047382) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040730831) (lf 8560181045397803286550) (lf 16040730831) (lf 16040730831)) (lf 1728691)) (node (node (lf 1187857) (lf 1026926274868150324) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1130525563669954602) (lf 3959857203) (lf 3959857203)) (node (lf 8120901705) (lf 7674728330355460833316) (lf 8120901705) (lf 8120901705)) (lf 3211543)) (node (node (lf 85232590957989897410068490) (lf 900825485704495168) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231053472) (lf 7453151215494289850380) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025113761) (lf 909834889216999492) (lf 123710025113761) (lf 123710025113761)) (lf 123151745466379)) (node (node (lf 106113677893777) (lf 1035951066443415638) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638012103) (lf 7674611227969055965204) (lf 15638012103) (lf 15638012103)) (lf 860261) (lf 112157300195352))) (node (node (node (lf 1179780) (lf 8043618180232095678508) (lf 1179780) (lf 1179780)) (node (lf 97318390243469) (lf 1130517866014703642) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 936849887898239002) (lf 114912858317001) (lf 114912858317001)) (lf 9445854497302812229816)) (node (node (lf 14027202705) (lf 119852807929908) (lf 14027202705) (lf 14027202705)) (node (lf 2031801) (lf 138002266783818) (lf 2031801) (lf 2031801)) (node (lf 51683154083914) (lf 1071957877524906022) (lf 51683154083914) (lf 51683154083914)) (lf 3350935)) (node (node (lf 18143888236557) (lf 9150566950839874437184) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778593349) (lf 828750301761896460) (lf 6778593349) (lf 6778593349)) (node (lf 7181459491) (lf 1044949475108126800) (lf 7181459491) (lf 7181459491)) (lf 1116978477548142616)) (node (node (lf 11476967587) (lf 1117012562409242714) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 8560172037099036901396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 58830516477995) (lf 1035953265466703896))) (node (node (node (lf 42334217805837) (lf 8043699245025388494892) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 1130496975964553252) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 8560081971703559094304) (lf 6107619411) (lf 6107619411)) (lf 901214)) (node (node (lf 1220629) (lf 1117018059967332404) (lf 1220629) (lf 1220629)) (node (lf 4362592315) (lf 1103509465208782916) (lf 4362592315) (lf 4362592315)) (node (lf 15101304989) (lf 8781650069469870669862) (lf 15101304989) (lf 15101304989)) (lf 3244369)) (node (node (lf 6375612447) (lf 1117002666804428872) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 6051207677487115059220) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 8781695118660283990078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 119852807651352)) (node (node (lf 55528894341157) (lf 1130496974353940492) (lf 55528894341157) (lf 55528894341157)) (node (lf 43985633050636) (lf 6125039690877872898070) (lf 43985633050636) (lf 43985633050636)) (lf 16040902862) (lf 1026906483658752028)))) (node (node (node (node (lf 1204363) (lf 1026906483659030556) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1103509461987557396) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 882806692101259286) (lf 5436465223) (lf 5436465223)) (lf 2007267)) (node (node (lf 81605370723245044590002182) (lf 1116987273641803820) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 1130522264866586662) (lf 4362477613) (lf 4362477613)) (node (lf 5973401673) (lf 7969759141945038684196) (lf 5973401673) (lf 5973401673)) (lf 3293453)) (node (node (lf 18143619768341) (lf 8486484160886587736122) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389105) (lf 1130534363923857512) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 8191327243009885143088) (lf 53332690018385) (lf 53332690018385)) (lf 1116987274916986924)) (node (node (lf 35736342732825) (lf 9150593979034708475980) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745221) (lf 828752501322055700) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 8560262142076933308496) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918844280247222296))) (node (node (node (lf 1351813) (lf 864785690750517292) (lf 1351813) (lf 1351813)) (node (lf 26941055131685) (lf 1103509462121775126) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 8560226081394077073430) (lf 14966972615) (lf 14966972615)) (lf 16712130791)) (node (node (lf 3288604689) (lf 109956934729780) (lf 3288604689) (lf 3288604689)) (node (lf 3557179428) (lf 1130511270421233712) (lf 3557179428) (lf 3557179428)) (node (lf 66526963769369) (lf 8781623046772594769956) (lf 66526963769369) (lf 66526963769369)) (lf 3162395)) (node (node (lf 120407060603027) (lf 8412634137495366893632) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 8559955859918876213260) (lf 5033730115) (lf 5033730115)) (node (lf 141302345375905) (lf 1044942878038360132) (lf 141302345375905) (lf 141302345375905)) (lf 1117019160754192486)) (node (node (lf 864779649745649808) (lf 125351439925334) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270277) (lf 882806691967041556) (lf 14564270277) (lf 14564270277)) (lf 860233) (lf 125351037157400))) (node (node (node (lf 1638544) (lf 7379562415175108132908) (lf 1638544) (lf 1638544)) (node (lf 1062946280693907596) (lf 1130493677161185312) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724066449) (lf 6493992592248802672672) (lf 114912724066449) (lf 114912724066449)) (lf 2056379)) (node (node (lf 1812127763) (lf 7114244148) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 138003608961118) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 7674728331454972461094) (lf 122610245066955) (lf 122610245066955)) (lf 3162439)) (node (node (lf 88521223397517) (lf 1026926275271098432) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 828753600296828940) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1071975470918910040) (lf 15504007331) (lf 15504007331)) (lf 900814488306286616)) (node (node (lf 12013854883) (lf 9150621011627589025888) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 8560181044298291658772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 58830449360938) (lf 7527046286976412385308))) (node (node (node (lf 81000834017453136398098442) (lf 981879282807259180) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 1130511269615927332) (lf 12819243183) (lf 12819243183)) (node (lf 5570600981) (lf 891813892027105312) (lf 5570600981) (lf 5570600981)) (lf 17249018049)) (node (node (lf 3557007381) (lf 7527136375461634375738) (lf 3557007381) (lf 3557007381)) (node (lf 516155) (lf 1130525565549002822) (lf 516155) (lf 516155)) (node (lf 6510338139) (lf 855785095679164458) (lf 6510338139) (lf 6510338139)) (lf 3342681)) (node (node (lf 4228112407) (lf 8486529204579442917448) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 7969669061156398088212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 7969930296323065118788) (lf 61029942616103) (lf 61029942616103)) (lf 7113965592)) (node (node (lf 125355869642914) (lf 1130514566540247052) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 828752501456273430) (lf 114912724082829) (lf 114912724082829)) (lf 131407076245678) (lf 7084387479601361141788))))) (node (node (node (node (node (lf 548869) (lf 864776896133988380) (lf 548869) (lf 548869)) (node (lf 843815) (lf 1130491477332590612) (lf 843815) (lf 843815)) (node (lf 130306155323589) (lf 7674593214670058078230) (lf 130306155323589) (lf 130306155323589)) (lf 7047094321)) (node (node (lf 112710479093893) (lf 1116987273641639980) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 1103509463061299236) (lf 12819226791) (lf 12819226791)) (node (lf 5503483924) (lf 1044936279357980704) (lf 5503483924) (lf 5503483924)) (lf 3195139)) (node (node (lf 10000416900) (lf 8486367067296275890234) (lf 10000416900) (lf 10000416900)) (node (lf 105565935583406) (lf 1130525565817438282) (lf 105565935583406) (lf 105565935583406)) (node (lf 6376054863) (lf 909828291610361904) (lf 6376054863) (lf 6376054863)) (lf 3342687)) (node (node (lf 12819112095) (lf 1008918473160179788) (lf 12819112095) (lf 12819112095)) (node (lf 126457663258823) (lf 7969687075554907602964) (lf 126457663258823) (lf 126457663258823)) (node (lf 131407277777095) (lf 7969930297422576746566) (lf 131407277777095) (lf 131407277777095)) (lf 981886979388424216))) (node (node (node (lf 1597603) (lf 8486484144393913319452) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1130491477466808342) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 999900282413105174) (lf 7449731147) (lf 7449731147)) (lf 2023635)) (node (node (lf 1302667) (lf 102261695397940) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 138001058709546) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348761) (lf 882806693040783396) (lf 53332287348761) (lf 53332287348761)) (lf 3260687)) (node (node (lf 48380659310612) (lf 1026922976736215098) (lf 48380659310612) (lf 48380659310612)) (node (lf 141300197744801) (lf 6124985642184786214924) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332622901280) (lf 882809992917844030) (lf 53332622901280) (lf 53332622901280)) (lf 981886982677020730)) (node (node (lf 87045020344130017658339344) (lf 1117004865827848268) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119310502125765) (lf 828753600833699860) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032807) (lf 8781650096957661364312) (lf 8121032807) (lf 8121032807)) (lf 109958276907032))) (node (node (node (lf 11074183301) (lf 1026915279751774252) (lf 11074183301) (lf 11074183301)) (node (lf 26391299309580) (lf 1130494776270176282) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535523156041) (lf 8560289131788860375062) (lf 44535523156041) (lf 44535523156041)) (lf 141303956300009)) (node (node (lf 11879456909) (lf 109958276907060) (lf 11879456909) (lf 11879456909)) (node (lf 4228177943) (lf 1130522265537675312) (lf 4228177943) (lf 4228177943)) (node (lf 15034163400) (lf 882806693175001126) (lf 15034163400) (lf 15034163400)) (lf 3178785)) (node (node (lf 6862900449933387776138) (lf 1035933474257289280) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 6493929530858903093260) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397715736690848) (lf 1044943977549987910) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 918820090991050776)) (node (node (lf 1335331) (lf 8486511200076538052698) (lf 1335331) (lf 1335331)) (node (lf 15638143177) (lf 1044936278552674324) (lf 15638143177) (lf 15638143177)) (lf 136355080093924) (lf 1026940568519524376))) (node (node (node (lf 352267) (lf 864785693569187884) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1130507970812559392) (lf 3288719399) (lf 3288719399)) (node (lf 941365585509941392) (lf 7969741125347505913888) (lf 941365585509941392) (lf 941365585509941392)) (lf 2105581)) (node (node (lf 14161191059) (lf 119853881704500) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 1130514569895690302) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 7969930279830390702118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195211)) (node (node (lf 990879889489084556) (lf 8043699260418551283784) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 855785093665898508) (lf 125907840311429) (lf 125907840311429)) (node (lf 57181383442468) (lf 8191246185913173721150) (lf 57181383442468) (lf 57181383442468)) (lf 1035922479140667416)) (node (node (lf 1351717) (lf 1117019159479009382) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8191327227616722354196) (lf 1679437) (lf 1679437)) (lf 1957999) (lf 9150359765465805717532)))) (node (node (node (node (lf 548883) (lf 864776897476165660) (lf 548883) (lf 548883)) (node (lf 15436464295) (lf 1130496974890811412) (lf 15436464295) (lf 15436464295)) (node (lf 8117504253868195217548) (lf 828759098526138390) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 6979977264)) (node (node (lf 7526974222789667537028) (lf 8412724198492798189612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 134702523793446) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8191327234213792120864) (lf 48934106488855) (lf 48934106488855)) (lf 3260675)) (node (node (lf 5838675991) (lf 8486421110491804434490) (lf 5838675991) (lf 5838675991)) (node (lf 105015844126878) (lf 1103509466014089296) (lf 105015844126878) (lf 105015844126878)) (node (lf 123160269373646) (lf 1044936280431722544) (lf 123160269373646) (lf 123160269373646)) (lf 3219847)) (node (node (lf 14966579355) (lf 1117004865827684428) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 7305631310497920057364) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608413863) (lf 8560289158177139441734) (lf 128108608413863) (lf 128108608413863)) (lf 102261695397912))) (node (node (node (lf 2483134469) (lf 8486511165991677591580) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649251) (lf 1130500273559961622) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 7969849206241004863510) (lf 14027448523) (lf 14027448523)) (lf 2056371)) (node (node (lf 1695903) (lf 105558888153140) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 1130514568553513002) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510288969) (lf 999900283352629284) (lf 6510288969) (lf 6510288969)) (lf 3195157)) (node (node (lf 85231410240267290920763402) (lf 7527172407557188288576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 869299194036617376) (lf 7010429357724455305228) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025179345) (lf 999903583229689918) (lf 123710025179345) (lf 123710025179345)) (lf 918839882200645639)) (node (node (lf 106113677910173) (lf 119853881704534) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027399367) (lf 7969741118750436147220) (lf 14027399367) (lf 14027399367)) (lf 7047274569) (lf 1008918473160097816))) (node (node (node (lf 319495) (lf 7084387488397454164012) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1130507970409906202) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223437) (lf 7969714100451206758426) (lf 6510223437) (lf 6510223437)) (lf 136904835801273)) (node (node (lf 1712273) (lf 1008918473160097844) (lf 1712273) (lf 1712273)) (node (lf 1573049) (lf 138001461477438) (lf 1573049) (lf 1573049)) (node (lf 1794139) (lf 972878685722574886) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 8043618172539877081226) (lf 8412697187890150195264) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 7969687071156861091852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 1071967774337515594) (lf 7181475939) (lf 7181475939)) (lf 1026906483658555416)) (node (node (lf 3422904355) (lf 9150612001129799385178) (lf 3422904355) (lf 3422904355)) (node (lf 58829979639883) (lf 7453367392674450538516) (lf 58829979639883) (lf 58829979639883)) (lf 136355080077512) (lf 1035951066443415576))) (node (node (node (lf 1400971) (lf 8043681230626878980140) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1130525562998865952) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 7305703374689027883040) (lf 1728595) (lf 1728595)) (lf 1941725)) (node (node (lf 12013756563) (lf 123152416636980) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998013082) (lf 1103512763341062206) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 8560262118987189125158) (lf 14832853197) (lf 14832853197)) (lf 3342667)) (node (node (lf 2214846491) (lf 1008916274136924232) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878448541828) (lf 972878683977744396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 8191327250706466537534) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 109955995041816)) (node (node (lf 6778363941) (lf 1130491476795719692) (lf 6778363941) (lf 6778363941)) (node (lf 44535388872717) (lf 8781695095570539806740) (lf 44535388872717) (lf 44535388872717)) (lf 909359) (lf 85767678754844)))) (node (node (node (node (lf 1204357) (lf 9150503880653881835548) (lf 1204357) (lf 1204357)) (node (lf 7046832167) (lf 138001058529300) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898083468) (lf 7969786155846221561878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 6577340466)) (node (node (lf 385041) (lf 9150611975841031946284) (lf 385041) (lf 385041)) (node (lf 4362477613) (lf 1130512369261789222) (lf 4362477613) (lf 4362477613)) (node (lf 423386749323591702) (lf 828753601907441700) (lf 423386749323591702) (lf 423386749323591702)) (lf 3195149)) (node (node (lf 1237138) (lf 102261695627322) (lf 1237138) (lf 1237138)) (node (lf 4362584096) (lf 1130531064717836382) (lf 4362584096) (lf 4362584096)) (node (lf 123160269275294) (lf 8560181059691454447664) (lf 123160269275294) (lf 123160269275294)) (lf 837764092583575559)) (node (node (lf 8191210140627843104918) (lf 9150566957436944203852) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333745223) (lf 6125057704176870785044) (lf 57730333745223) (lf 57730333745223)) (node (lf 8781695141208057757862) (lf 8560289160376162697290) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1026926274868150296))) (node (node (node (lf 4630814725) (lf 9150620974244193681436) (lf 4630814725) (lf 4630814725)) (node (lf 837764100167843978) (lf 1130514567211335702) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893198023) (lf 8781541974282720559126) (lf 13893198023) (lf 13893198023)) (lf 9224480056518695862450)) (node (node (lf 2214731789) (lf 105560230330420) (lf 2214731789) (lf 2214731789)) (node (lf 483379) (lf 1130534359763107882) (lf 483379) (lf 483379)) (node (lf 5973286937) (lf 7969885242734605287460) (lf 5973286937) (lf 5973286937)) (lf 3227927)) (node (node (lf 102815008792731) (lf 918839882871832640) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027619828400288) (lf 7674512144379207122956) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490593) (lf 936856486981271620) (lf 141302345490593) (lf 141302345490593)) (lf 7114244107)) (node (node (lf 123705863938193) (lf 123152416637014) (lf 123705863938193) (lf 123705863938193)) (node (lf 119311039013061) (lf 8781415872393642328084) (lf 119311039013061) (lf 119311039013061)) (lf 8121032805) (lf 1117004865827602456))) (node (node (node (lf 13422952580) (lf 8412553061706957799468) (lf 13422952580) (lf 13422952580)) (node (lf 130304007577741) (lf 1130525562596212762) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 972878684917268506) (lf 123709085573325) (lf 123709085573325)) (lf 9187586568371679461560)) (node (node (lf 1204243) (lf 123151745466420) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 134704134553680) (lf 16644571321) (lf 16644571321)) (node (lf 51683154083866) (lf 7305766428382346068006) (lf 51683154083866) (lf 51683154083866)) (lf 3178821)) (node (node (lf 15944730714125) (lf 8412724209487914467392) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778626117) (lf 7969714092754625363980) (lf 6778626117) (lf 6778626117)) (node (lf 15504023779) (lf 1071971072872398928) (lf 15504023779) (lf 15504023779)) (lf 94561490010136)) (node (node (lf 12013838499) (lf 8486529217773582450784) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 7674737328758622568468) (lf 120410416455883) (lf 120410416455883)) (lf 60480320979018) (lf 1117018059967332376))) (node (node (node (lf 80999653353768227677749252) (lf 8265060173910305767468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 1130500274499485732) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 8781442900588476366880) (lf 14698569923) (lf 14698569923)) (lf 901182)) (node (node (lf 29139004497941) (lf 126450951569460) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592315) (lf 1130534361507938372) (lf 4362592315) (lf 4362592315)) (node (lf 14832738461) (lf 8781695105466144456742) (lf 14832738461) (lf 14832738461)) (lf 3260753)) (node (node (lf 2080595991) (lf 981894677043822664) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 6124994653782087483412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041038983332) (lf 7674737355146901635140) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 123151745187864)) (node (node (lf 125905692565667) (lf 1130500272888872972) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 828750302432985110) (lf 114912724082885) (lf 114912724082885)) (lf 16040902830) (lf 1035913683047710748)))) (node (node (node (node (lf 1335435) (lf 1035913683047989276) (lf 1335435) (lf 1335435)) (node (lf 25841543503907) (lf 1130531059751780372) (lf 25841543503907) (lf 25841543503907)) (node (lf 6376005711) (lf 891813891356016662) (lf 6376005711) (lf 6376005711)) (lf 2007251)) (node (node (lf 1187979) (lf 864793387331960884) (lf 1187979) (lf 1187979)) (node (lf 532529) (lf 1130525563401519142) (lf 532529) (lf 532529)) (node (lf 8120901719) (lf 828759099465662500) (lf 8120901719) (lf 8120901719)) (lf 3326221)) (node (node (lf 48929945346069) (lf 981886980462428218) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389089) (lf 5534689831825006821388) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018337) (lf 8560262124484747264048) (lf 53332690018337) (lf 53332690018337)) (lf 123154631229492)) (node (node (lf 53328528777241) (lf 8486529206778466173004) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333810761) (lf 7010501419716539875348) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 8781623070961850581072) (lf 1908841) (lf 1908841)) (lf 109956934729752))) (node (node (node (lf 1613957) (lf 900814488306352172) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 1130531059885998102) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 8781587010278994346006) (lf 16040714439) (lf 16040714439)) (lf 16645021926)) (node (node (lf 5436088337) (lf 981894675969933364) (lf 5436088337) (lf 5436088337)) (node (lf 3557179412) (lf 1130512369932877872) (lf 3557179412) (lf 3557179412)) (node (lf 66526426767385) (lf 8781695104366632828964) (lf 66526426767385) (lf 66526426767385)) (lf 3195163)) (node (node (lf 120409073885339) (lf 8486421113790339317824) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 8781316788803793485836) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005191888) (lf 1071964475802632260) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 774704900767711256)) (node (node (lf 1008894837821505680) (lf 1117018059967332438) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638012101) (lf 891813891221798932) (lf 15638012101) (lf 15638012101)) (lf 136904835916005) (lf 126450683002904))) (node (node (node (lf 13422952580) (lf 864785692227010604) (lf 13422952580) (lf 13422952580)) (node (lf 1062944631225090188) (lf 1130494776672829472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 828752502127362080) (lf 123709085556881) (lf 123709085556881)) (lf 2105595)) (node (node (lf 5570224147) (lf 136347495612468) (lf 5570224147) (lf 5570224147)) (node (lf 32439015923739) (lf 134705745166440) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 7969876236634862157862) (lf 122610245066907) (lf 122610245066907)) (lf 3211591)) (node (node (lf 121506572230797) (lf 9150611986836148224064) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311491) (lf 828755799320117260) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 1044957171689521246) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 918828887084204056)) (node (node (lf 15235080355) (lf 1117015860944126048) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 7674755343157132083220) (lf 927853687049044106) (lf 927853687049044106)) (lf 15906676941) (lf 774704903586414620))) (node (node (node (lf 95118293082253) (lf 1008900880974135340) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1130514568150859812) (lf 16040468655) (lf 16040468655)) (node (lf 5973254165) (lf 909828290536620064) (lf 5973254165) (lf 5973254165)) (lf 17248821441)) (node (node (lf 83417800140907063963435012) (lf 864793388808405050) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516127) (lf 1103509465343000646) (lf 516127) (lf 516127)) (node (lf 6510338135) (lf 7674728333653995716650) (lf 6510338135) (lf 6510338135)) (lf 3211615)) (node (node (lf 6375596055) (lf 9150611991234194735176) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 8191029990041315360788) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 8560226106682844512324) (lf 57731273252903) (lf 57731273252903)) (lf 136347495333912)) (node (node (lf 1026915284114751620) (lf 1130525561656688652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 7969732112650693017622) (lf 130305886871749) (lf 130305886871749)) (lf 131407076245678) (lf 7527109337371195686940))))))
set_option maxRecDepth 524288 in
private def p28537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c5238a8b031a3a0235bc0b51d691a3657b8a2b009a080c75b826b0cba027435086a50d0a1a3436386b70dc22a547258a5e953b181454d4a95809a3adc754811d0242283454e803b00b60ecc1de8055078e2a5c54a80a1014a2a8419d8eb30af60df2754cea9009a197432d8111060e0c440d6851b0a1e13fc54f4eb98032390275bc65b084e10ac54c8e05152d3ad605c8e5113e53aa606b80dd1d513ace32d84930a322a7a758c0c101393abe2be858116013ab611d823d1c9e2aba755c0d30a76070a754c71b148d3a9e0b8817714853a9611e89f08d2f1c3c34b4ea38e1e1b42750c43d1d0522662f588989d3f05bc0aa809d00f23a76350870d0d293a6e035803901193a6632e85eb12513a5e02b8e958cc63a4e01c803b02d13a46213842b15f11a4e372809d0d261aaa747c6a501393a363028ab09d170cec04e83790d4a3a2638586e09d0f013c0288a969d0b0cfc249837c9d07196c28c4e819c5e0a0c01182389cff196c213842b1582381455f46eb80da1baa73ec03d1bc139ee01d80549cf301c473bc42f016539d672282089ce71c2c35b4e718d6e1c2c3524e6f8c0a2952735c06500ce2922732c5f11091391e03581611c8d1ace38686b295ef2bdc72ac28704112bde57b8e538142391600c80548d871c243614af7850e3952511c65d063a0c1a101c2031c7e3942344ce3f00a9080e10180a71ca5080e50082031cce397c53880b704fa018c3308e6b156e097c7328e53032a06440c68b191482296c0aa8689023a288a344c04d1c8a2bdc344809d04da08245514e538406399c13e865d1ca5288e51180471c1139961018e6704fa19747328e539ca60c2a732ca010406399c72f8a7100461c6c52d81551cd62adc330825f03a62a8c136804f004e02dc57b80630cb602bc0ca819107ca2c645208b0b1c8a03742688e649cdb1c3c35f4e6b9402080c7338e5f14e202dc57b827d00c608ec32e865b049a08e45448023004e00bc38d8a5b02aa01dc34a86850d7a39ac18580af032a06441f28b1914822c2c06e84d1026139ae1018e531ccf198432e825d04c201bc1418e669cd30984733c1d504711b7638686dc9ccb04c404e8e638d7e398638786a29cbf061c32e827d06460c2a101c20315c1397636381a88d13037402686889cb702f40d38691813a1a443634e598cba196c72bc06d0295088e32f865d060e0c3c13e8336840719741118203159a0c7418580a10549080e7278ab7040608f4544823f1c922802344c6a10d461a9434286890d1a1b1c35f86b7035204c427d81109cab19741874e498086390606180548e370634717471981c2044a357c70f0d5d080e101865d04460c3a101ce490405088e720828704fa2a8c566821303fa2a22101c65b0e361c641018e4f156e02840ca8191031a061c58c8a4114b603741118b0b1c0a2c0c249887c9ca70c745704e4f8cba01bc7274df580e237d2724c6630cbe196c05080a7015e06540c681871632296c538850309fa13447248b0b07c21f7c43f816707fa1512728c03900a91bae32e865b0dd5393e141823484072bdc5388e4d15c107f60fe80190405393632e8e4b863e0c1a57bc16d0cba196c0b7817114b629043f0c06d0dd703a40a746918e1a1a82111ca5b14e2392472280650cc6197432d84d11116215411187e10262059c0b286bf0d86010404886890d220f9c35186eb07a6027419e80bf15ee10245884e4982a2054c0aa8a231402391e020808c9c8b196c21484251c872c0c7028b0a9c8338fc71b80549c7f197471ec0a101460c3a71dc2871c73074c1044e378cc218ac30d803d007e15d271ac341070938ce00d802703f538c601f8dc89c5f197432d830980da053a183c309015a0c1a0efc1dd03be18da716c10f040e3022715c081082d38a61ba84949c4f02c428b4e2583b200a2711c4711c31388608782ca9c3f06e42a44e1d8cba0bb417782b90465386e27b8081036e059a70cc4a71c2f043c24b4e158c5618746e14e13850608c2236c2810465118e23180a508d90b2617c82c89c231274707c471090138360eb81d505e1382e17682f100de075414182329c13033402a4e07878e016a6e7c3451b9d38160388437068a0f92701ce030b4216c44d24e039342169c4cf46598cf61962178c65d05e1380605280af037d37fe06580569bfb001c0018001083a0e4c247837702221b8c35cc7090d7137ee0c9811a9bf302ac01441d983ae076431b4df7886e0e026fac43907c937ce328863d071137c606983c300ad37be065818503792f6e22080b296ff2f9c5bf848f17b537b60c485109bd718f432b4de9819606140df4de7819601526f2c0cb077a015a6f1c0e10205071627984168383071405081c09bc30f1402c4ddf898619626eec6390cb1376e29a8dd9886611aa6ebc0cd00b137561df80589ba7034419482ac9ba309fc2fe4dcf80e210dc1ee453d8a7a14e433845338a6614b43384513886611ac05085148a1f144c057850e9b8b10c46e24dcd831214d421985149b9710c41d783829b93033c1dc80569b8f10c41d783809b8b0ebc2354dc389ee19c26e0c3cd09a936fe1e685da9b7b18b430f85e31b7713cc3384db9879a136a6dbc45908c202ca6dac4ad0c8903c607881489b670a241044db1853a183a108c1db050208426d7c29d048936b622684511339) (q (ReplayFast.packedGroup 6 0x1c3c3734f5780de09e405943e180e20f827aac5eb13913d4e5458ee913e53d4636f86e10e1e1c2c37386a507a602741f5826d1e9f27ec7748aa89ce3027473881109e9b196c5748dcd14cd3d2e0638f469d33196c1f2c07107c924462f68e98921f198c330807307d6104c32e89110be2243a7a4c433087a2bea7a3c27b01653cbe5828b110ba63cba7a2cab71dd228020e7c6d1039d3cbe1b9862b0c4619747978a9a9df30a2477c41d1814a02c415441cf85ba09bc03284d30ba608a40e881cf0c2d3d0e2208f41851217ea79fc4411dcd3cae7958ab09e7b02c428c4f3b8866146279cc26904e62a3279bc65b1e6b110428c4f338af624a2798ca9f163218ac311865d15fa3cbe2ce8f2d8b0224a2774c2791dd12bc62e886168407080c5784f2b8c0a2a92794c0a505593c9e11f884e9e4b10ec2fd4f23850a17ea355c6ab01393c8651d84d1146d390e58c84d11c853c7e385868a9c87196c7214f1d8cb62b945758e0509a22b9a725ce4b09a22ad278dc0a1015a0aa2524c0611492296a1e8cf0b15d6061c537401184de0b740078011026a0f4411442c5858a185a748ce911606108c5854f1995d6064c5194f178d420272427c31305ba213a78acefb04d22aa2789cf1304ea09dc5494f13954609cc57844918922185a788c67315513c3e2e9891e9e1b290432d862b0c46197411489290da216743878e050d4628dc213809c9e1706240ca8a669e13196c32e82fd12013c1e28188fe9e0b0ca45484f0386820daa780c0af1dff02b42fd4927815a029c32e81c7039a249a77ecab71dba2a2277dc26f04ca2aea77cc5910bfd3bde05682ac9deb109404e4a2f95760b1c5174ef39ce61b02730c2f912111c16009809d1cc21a1a354c6a9044a1b4e38286d281c303846fd4ef19de2296a76ec1d51db93bc616e8ab68db71c2c36d4eef83aa0972776c18502291b9636a86e49dd70c741564ee980d6197412782349dcf09fc2fd4e9d9d3a0272772c1d503f53b8e3878ee18d460272731c2dd013a398c0974edf954a0b7455d4ebf80de3afa76ec65d00de093411b4edb88ea13ec26b4ecd815a3b3276cc0670449280e501809c9daf09f412d4ed59c5e038c0b54ed38cc21974130825f1da309e411c4ebf8cba3afa767ce730d953b3605082ac9d9703441564ec98df21b5434f4ec788623b161a083809d87011c083469d8da61c1434e4ec184f60ab275fc1db050208e23a9c7530efa03e43fc475381f603f43a94ebd8a36143a75dc2550551044e13d820880c3018417e81129d6b005c01c816b0299281607189231c5d1a4634881aa94071c243534923814239ea0a5c0e1022d044e03082f91d5a0bcc32d865d123e052c5018a25140a038408981850326295c33984fd14b63ad44914a059406018417c8ead0cb6281475e8a570a1e198c32e8ebf02ca3aea75fc65d03723aee75d878e9d7b196c32e8ebd123d3aee07c88029d6b198c32f83350a8a397e13f8e4e94071bac0a580611406038c71780ad015e063c51d86730bf62902501c65d0dd6052c50188a70cba03ec3c74a4d88e612e4241491784f638e20a5c65d0f1e043c48b40618cba3ad40308e5f149e2b3c5268a190f1e0b3c08e814b0652299a526c65b0cba247c0718e2f031e3af4575414b82962aea030c65d1d6a229c18380611d7619743318a4d140a0c7c0b280fd1005018644c8a4d144601845254ebd8a06245a0a5c06d0cb6197c32e828f066a060c0a7814b002e06d402a4ebb8e3638fc75bc01700a93ad615b82e09d670a7c18a4eaf8d52027272fca4f0dd628ca58bce5f1ccd24b615a82be924f08e455445a38cb6197448f892d1246249c49484fd0b462c5a756c65d05fa2422754c4ff0cf13a9e15a82bc9d4b2b9c2138af09d0301b432e8237046a008c0568e2e8dd7062c3754e47818a391a727c4350bf5292652485d314a5393622085fa9c0f10d40594a95831a0c3a503c0c31d3527a614585fa9133038c38d46858d0a22644f4815313d922660ac815514091a165038a4302ae27ba030c06105161974187828b0d091a260c881128d0b02bc2fd406180c205b43428e2f002e379c030868502da38bc071801700da196c32e814b0cc639040b5468582da1a2400b8e950e2a044c3424715863e032c0de46859d4e28940b78a2680c30a3c1018061009e09ac38a80bd1d022264034809d0d421a1434a8689005600e401e803f1cce393c52e821313e229f41f6807a94bb297475289f49133080c44c86051c99226603082030cc6198432d8899152a381c03883e507c2006c1a18e41082d381e3028b0495ef00f47034a958cba02bc058830e91332bdc311862b0b3a080c32d80cf00aa017400a801b007200f41e28e671d5e226454a842f07c93a0632d84190842109c216842b1c9a2bf40ca85189c9b196c7028b05019e0ebc02e4e4b8cb62abc7028aac8e2b018438a8202952b3ab453f4a5d848608fc53a47159c9a1c5402a80cf141b18145364715807a1ade1098a5c8d1b064408c4061840609ac57b865d0d6e018434681911c9a0c1c1878311015202c41418a8b02261bac5238a5f02de3adc331865b004a03841f28a0d02ca2a640a985d30e2a20a404e84d10d422a7c34285150d8e146c0d5468d95ee018435b82030cb628ac346817102fe297c54f8dcd1539018632e806100ca) (ReplayFast.packedGroup 6 0x80c57285810c4618ac2ce86630cb6042c0c28f1914ce13447b185d315523d3c774815502ce209a489c11b12262a6451b80af1dce2a1458549139482046c0578ee70c4618ac2ce8e8700ca028405680a70cba247448981891ee228d410e8edd046a08e411d81c7147e2a5c5158a5f1ea629cc19f80dd02aa00bc05b80131d3a01da51fc2c7145238dc10a8a3e946b188c315859d0cba38dc51a8a9715162a8416e85d31e65244e48e811b015e3b9c05080ad014e19744898f490259290608d80af1dce2904581ca99161628dc542c1930ce62c1a520c11b015e3b9c78986230c5616747488e8700ca05b432d865d123a29040c48a8500e63ba47b88a351ea62a6c52f82dd0ba602fc771891e946b0b1c51a82dd14592a16311862b0b3a3dc477e8a9b160627ca520c623123a046c0578ee70c5616747438065015a029c32e8913032e04b476e8ee9046a08e472f823b038e03745208a8509a23bf47828f08923b046c0578ee7015a029c32e8185032624740968a3b9e6208e2096cf111569046e0968a47149e046c393412d9ea21974096806f04f208e451d8203019a02cc58483731ece3d943008aec961304b410e8a3b1e9e3b7453d802f1526013c7a88ea504062b9c0328f130cba01bc13c8239038e2b9419f8581023628cc06e817700261a1c38786a30dbe027474280bb016e3d345754a3b9ea21974096806f04f208e47748a3b1d423cfc08d8f671ed62c24585860116093dae72f8f6f058e2a6c3008aa09ecf033400c8f45876a016279fc0d5086202ca798c0cd1c8928ee7a88f13025a01bc13c811b14763d747b98ee900de3b7413c865d046a08ec11c80650c4618ac2ce8e911d0e071c10e8a411dfa3d4c54d8a7307d602ec0178a911d3e3cc452f4efd858e28e44f58b0385fa243a520c06514822c447a28efd1606037479f4a3b82363dcc32e812d00de09e411c8f51019a02cc221811b00323e5c02c8db705fa28ea7aec0d51eb710cc059411b8cba04b40378279023608e27a8c12d1dce029432e806f04f23d267228238950b2c3457e8a8513fe3cfe19f802f07d602ec03d8f1f80263a7678f86989cbf198433184130cb619747908a3913d628961f582fd1219046e011811a8e4b3a7403d412d8c56188c32e8725144a29240bc8f5b15ce2a4c55482031d42174c2ce8ae51ec616040968928944b28945278f3f1ecd289679f8f5a8e4b39ac32d81190e4a29245128e5f1ea22b9c10180cd0ba62b3c7988f490a323c761b9865b1e3a3e4c1d78059007600e474a868510513d2621e8f489e6303341948f3103793d467b982dd0cb619747a88f5d123e3dd42e98f6e9ebb196c28c8f969ea30dcc21e8f491e5b3e5c7878f090ce60ca45704e5f944a1c9452486230c5619742ce8e5f15ce2a4c5728203019a16042e98f8d1ec5397e08c8f73144a1c9452481191ed639ac4898e830866397a786c2f90ff9397e16e8e5f0c4618ac2ce865d146a2a8c2e982f915220ca44844a358cba0b1c51a8a411eea3cb272fc2dd0cb61974786891f0ba6397c5514f0d85ba3a447438e5f15462a6c7c88a5e9cbf3a1c0e682c7146a289c51c8a411eea160405f8f0c92270b7448e891309a23e1c58c4a2582323e52398c03900b10b6e16d84d315e11c9608c8725149e291c393c2c714491c9608c8f951ea20dcc21f8ea11cbe09fc331865b0cc20334059806b08261c945738f1d15d21cc44fd47258cb6197416e87270e5a1c9479083cd1eb93d4672f827f1cd63a1c7738f3f08323e645738a9315ca2bac5198ae9067e124c2688acf040e0df47a88dd31efd3e6679f8e5f05ba3e6c7cc89138cb61974784891306521e1c0878a309f37198c32f854514763e667908f971ebb0b1c54c4a3b9eba28ea7cbc4d11e420b1c54f4f959eda2aa27c9caeb14ce198c32d865f0a8a2ba429089c89f1f05545004f859632198c32f8f849f1b24a409588351e633a5402a491d85ba24742e986731e612476311862b0b3a0334331865f16062c64268891d1c6e3e162a28f8f16213d267c2837308623e3432f86630a8a10647b58f4915d62a7c58c8a6f161a3c3c0278f91817e3b8e77181ce9e93196c2688f491f1e299c10185210ba627227c7c65b0cba0b74339891b0a4229c27c2c0a50c56188c2ce8443088a38dc7c28f8d95ce3e2e5838f898ce62c2a7c2cf8515d62c6416e8f878ba63cc27c2c6230c5616742688f49123a3d8c2e98202923b196c32e82dd0ce62474551857f163938de1e285c91c6e01627c1c1151f03005c6f34f7f95d202fc5334f119e222ada02fc03f00bd3df601c8e409ed73dac137826d15253dae7b58aa895bb2b542688adc9ef709fc1564f798832108c77c8ae49eef0c4c0d34f759eea290278acac1154a174c5664efb9df63c545524f758ba628b27b9ca37153128ee54f82c714753dc65208f6f858e2a8a7b6ca8b058e28b27b5c27315153da60118112946f0b1c51b4f6782fa060451d86eb14ad3d8e54982030cb618ac311859d15ca16044e84f0985f23c227b0c3131e1139fe73f8acc9e573cac55b4f499e923d847b18f650ce63c3a7b2cae908622b927b1cf61162210c45814f61886a10fc57d4f5f85b62bc2787c65b0cba2bf455a8b191c0a0b747878b068e630fac3984f5d8cb6197448d84ff12253d6e0bc817b15d53d6606a8f568dcf))) (q (q (ReplayFast.packedGroup 6 0x1ac3318661044a08a411d85d3012210346ea860716391ff67468ab6888f042c08d865f066a216433186610cba09740b387fd088e27bc32d8f3b0216046c32f833510b2198c0b387fd05ba198412e89eb13de196c28c81cd009e0b7479c817900ca10f4486870f0d461a1c4f9cf2f15f5243616e80650da2073c112823f14011ff632d865d156e29844fa831305b7055440487fd05b6203a42cc65d1e2a3b7c730411b8cc2042c08d806f050a197411a823903aa3ae41304853842629fa1e7c6630cb6197c32e8a631592030c26880b3086a15145618521129a0bdc48d411b9e02046a099c10b1eda0f3c4fb81328a0b0ebc02c444794be3c9c4f9411b82163ce40bc806502362a64557804f039a0b7442c83d1155e2b04331865b0cc2197412e89fd047e02e442a82250da21c3c351809d0a0a2c1c6e68b05082610744298af9088e0fbc42883ab15e5216655782dd1582196c32f833514d60c4c79a87178cb619744808f07160d046e085865b023628cc6e68a2d13ee0f441e746a98cb6373408c8f96879f0b740858f3902f2019432d86610cba0974486823f0172215438b885909a20f3c54f809d039a1aa24fbc2dd0cb63734330865d15921344395825b14ee215412089f70072391c6e48df114262af423f8ac6945b196c6e68f3902f22a945458ab5009e109426883d10cb6373455a80d300ca27d405c809d0d4e1c243818a35037e146c29d8509156612342458a2d155a04540128dc6946b3a546f34a33823610d432d851913dd280e0bc80650cb62a944fa8a6102aa02e418981ab101e202436683cf14052896353809c93df197c08583351efa24724f6cac9124f1344784491d8cc6198432e825d02ce247416e892713d613445378f2713fd27ae32d865d12022154189823f13dd249e32d865d14c627dc564815509a2200248ec65b154a27d45308ab502aa0c4c26888088237042c08d8a8b05ba24741e88a8d15162a6c33186610cba097420989f307d608fc429491d82362a2c16e810b151a196c32f865d066a297c189890109a23cd454f411b8216046c79b890e9227106c758490f82660f4601c8de68267198c32d86610cba0974209813305ba24341e88ac3161a08fc2688854921b198412e865b0cba27dc4ff84d110aa2974395c03d1bcd0f4632d865d07d6214c486823f09a22b22099c65b0cba27d455a8ab109a2289208dc10b1e72196c32f833502363cd4061804f02f201940cb82dd039a1c9c351870f0d7e1b44112823b1d360f440a88133025e037479047278d0e2b0c5368b0d017a3bd2343c41b013a030405f8a6287a3030c3318e9b0e3205920cbc65f0cc6151432d8aa514c22ad4558831302571344290894c8237197c08583350cc6196c330841302ce3cd4330825d0cc6196c32f865d0a8a046c16e83d109a22004486891b1202215403a81a313dd046e32f86630a8a2a944fa8a61156a2ac41f583130a4224ea085c65d0236029c056816d0216293c5298a4700d2013c1398f011492296c76e8ee9046a08e42138a4513da08ec00c802f02561c9405b8a43030a1c9a095c3ed07d629446e48a548217046c05680a70cba042c0958a93032e2aa476e823914f63d9c10a8aec832f04ac48e8ea504063c4c08d8a93124e2b9c085816d0142174c34381971e161cac1d78731009e01944fd80b7013a1a8c38786d100b2089c01e824114f51cae08d812b02162a4c573891d0406174c3438623032e3c2c0c48ea51e26249c027806502da02bc05080a70cc618ac3308f7f013a1a8c38786d1044e08ec395803901223d142068595106b0d041d583828e572ba457386630cc227ec209816707d6055440a4197832e2b3c19482ce8d0f02840c281931e3904ae0958a99146e24740958b0b150a046a095c91d0216046c05680a70c56188c32e812b0472009c4f5865d023602b4053812b0472009c331872b03123ba40b38edd043a188c343891d021602bc30d862b0cbe19842098f670b2a15c41c183b30ca2244c17e8835058e2a6c4878f5292272c445008b1d07d6380a095c11b0e560624343891d0216028409583af0e62244a491c5d31cc1244e331865d02ce3db416e8f710ba6200c491868482570624489812a8e57188c343891d02160dcc08d80ad014e18ac32e81971e5a3ba411c80270e5627ae7b385951b951cae7b38f6a8d0f247408583730236028405680a70cba06140c98687075e3a5c4f58019007208e439549eb81420162395c65b0cba1cac16e89eb1e1e19cc4008f8f14e127ae32e84d11c8629bc4ff85d302aa200a395cab70ce62ad2343c11b0326061448e8f1302160dcc0b680ad014e197451d80650cba1a1c16e892916323c3c5378b0d084e174c0e780bf0e1e1a8c395809c925313443398f84923b3c0408d491381423942095c6630cc2197420981671eda0b7441a82c71536297c09589f2906b19745138a39025627aa343c65f0cc6151432d865d156229847258ab50a420bf448d43d18cba27fc5378b0d025705541f587fe8217019408d816d015e3a1c7738e911e26244c5738a9304062b94493833f0b02042c51980dd0256174c5548f4f1dba29ec01780130d0e1c3c35186df013a3a1405b83d08257188c54980af1dce080c57285810c561674331865d1ec624a4268812b15d620d40c4892302c9042e54980af1dce) (ReplayFast.packedGroup 6 0x197c16a820d0b8619441d9859283ff003400880cb00aa00646d9419783a636ca099c011001a3afc08580cb155e2a9433186610e56015412d803b00723a5401f8a0f13ea2974555812b882a055c1f687dc8217004400680579d7e198406889170216015a04ec13315a9015e068827b055100460068ebf1cd6198408d801115ce2aec55480570406174c04e80cf0256016401d803d00723a5412d8a5d0d0a1f92095c20315760f141e8409d80222b9c0068ebf1cd6046c14680578512393c7bc8a6702de2aec05e8ebf1df604ac5728051013a1a9c38487031552197c331865b0cba2ba47a084410a8a2bac26885211f26246c28485d505be1242008c65f02360cd40068ebf0cba00445608a6b155e0c4c16e89090e2e3d0c2f58b0a8023046c0068011032e033c02b82dd058a1414006811b0cbe0cd4008819700ae0b7416281ff00d60b7416280cf1d7e186c32d862b0c4619846e48059078a0f0c2c9856f044a0b6c12d809108b6143a16dc1d304010896311865f0c36194416e8663044a150c2d18f150ba60c4c53841ff9d7e198412e82dd019e186c31586231b9201641e285930ade07fc488866104ba19745668a7114ba213a0ffc1d303fd015e067865f066a3afc77d8aa5156e29841898057075e1cc453086630cb619740b382db13e9015e75f8aa514c20c4c3398ab5017a109c0bc8e6b0cb62ab4028809d0d421c3436384d300d6015c28744d380a219cc55a86630cb6059c75e8a02832f003408d865f066a3afc0088f2b05ba0b140cb80550cb60f3e05080a50a31065e0cb892905ba2b2453783130449004600682891c9e0042162c6630cb6198432e803b00723a5401f8685082a200440183cd0ffd0046006812b0512046c32f833502f23afc77d8e6b1e8202ac05280af088224740cb82c5079e00e439386a30d4a1c3c38586bf0da21b8400885f71d7e04ac16285790b12134c1c5805889a7134c1bc8afb0c0e2c02269c42308362bea223c03f00a9046e08d800c858b197c33185450cba01445568afd15f629a416e85210e5104ae21f8ef88237245c066827b1d7e1984154810b9ca2097a006c11b001a042c5238a4b0e56084c522411b801a291c0858a4b023604ac1628a5b1cde292a08dc10b001a293c32f8335148e292c521831302360b160678213042e291473e8a588237295c5218a5300c2198c32d865f0cc229542a28521129a0f3449d8f7d08250036085800d02362a4c55d872b042629ea08dc00d02162b9c0328a6702de046c75284471576299c05e8a93009e099c04e86a30e1e1b44101828d019e0f1426980591552005416244d384ce07342e98227047a08fc53d8e4913f5111e1018abb07a3180c57642c5819e198432e83c51cfa016400c803904c208da146c203157618145744235850a17fa096c03d00b104ae2208eff1d05046e2f38676801b042c08d800d025a04aa099c65d05ba248a096c12d026508a62698616826704cc32d8dcd04522a7432d8dcd0e561ff2114c28d031218ac311865d1e2a3b7c065872d0166244421e859c826704cc566412b82363e2c006812d023604ac1148ab505ba0be41124229924e04ae006810b02562a64560872b10a504ae085800d02560f4403786610cba073c051872b04c2391411b41338e56111a096c06f0cba032c3958055003200e47698236825704ac085800d0cc202840c281af02661cac12d8e9a8257042c08d800d025608a408d810b0cb6197409682dd0ba6243c354891e8453196c330865d156e3bc458c872b09a2096c544823d10a904ae55289f7121d003608d800d1606003405680a70cbe042c19a811b0cba04ac0c98229046a073c12982c514be1adc53142c59e12134c34383131d5a111c2e88691058a28aa348c213058e28a2223c44715451a1e5178a8c8453197c19a88590452297c1638a2684530c4c7568f751ede174c1638a8a8257197c0858335025627b2112c65b0cba240448484d10ba62c62006c65f02160cd408d8f3902f2196c0068a9915822c2c535804f062608947c48b07121a2b0453580bd00ca198c32d89fd02ce073c0aa80b1101e14542f9851b0d2108965608a6b06262c2c32f83350cba2abc16e85eb12110036085811b001a08a409582250cb61a1c28c8aa308662a72343c65b0d0e243628c806f0cba02c4219823504a61ff6302821315011a1e32d86870a31015e28d80c3007206ac0a8808f08b6015a343c06f0cba02c411a8253088f084c544412b8cbe042c19a811b088e1a1c0958927153d1a1e32f8335124e29ba095c0c30072197c19a865b06261a1c09585eb12a504ae32f8335124e0c4c3fe850502551ff6269862b0c4619742ce8afd0b02241c7af89608d0f2c642688f60888f197c19a866302ce111c538867314dd111e32d865d0626111c49382db13fd111e32d8b19140213440aa88088257197c19a86630a8a04ac5068a7082570c4c09589270c0a2c32095c65b162204ac58c42298cbe0cd479c817900ca196c5468e7f159a249c56482250072030c28c804f086610f45618abf0d0e0cfc2c086a50e161b8402c838b06f1089632d8f3d039f01bc330865d1cd208d2006c65f02160cd408d8f3902f20194146885913de111c03580c3016610cc21e8e870ffa0b744f989130d461c3c35f86d1044a00340e68135039e2a8a112c0c30072)) (q (ReplayFast.packedGroup 6 0x8841714b058152027c1564b03802a007c1004b0188d6104a57ec4fd09ad2bee2f58d6095f302a404f82a895e7055c5ab4aed808a0242575c5f10ced07860f081e30c6d2ba631b81e305e12b9e03382651d5d2b9628b8ae3814211a2570c58106f52b7602080c7049e024256ac18d05ce051a1ffc4f307fe19c2567c0d1159b06240594ac9887e0e1a563cb71005a2f1a561c47309ad2b062a78568957f0fac1f48b30957b0a7418a4abb859e195255bcc35186e15f46024ab589a20f4a2c8c59104152ace2e983d4956305dc06e812e955f01bc14180b2955b036406e8b20955703bc1844aa9809a39c2553c177025e3bcc0884aa5814a028c2fd40958aea177c2f08094954710ac2bd83789543062c074811486170634173830a8d470b9c3514a9f8bb20bcc10e82ea953b17ac33a42af84ae031c04842a7855e028c1534a9b89ee022c0b54a998b7616d447a4a8d951a0cda54bc4411ba12a561f48524952717b433a4a4f85e6293a546c9110a912a2e238849b09052a262a68566821319f433841058212005c0824a858bd619da540c28306190dc6064846886d30da400d837094f703240484a77808a1004539c34306d529c632886250ae129be15982bc94db13f42934a6b8cfe14fa534c4f90ce9299e15982f90595298e2f585da94c306e41994a5f89e204fc2734a5d8ab600a252dc4fd09b10c2e141830a94b3156c2ac802894af06dc0d880b294ab127c3224a5383aa08ca528c4410bf1293e0cc83329497153c2ee4a4988e6136a523c28305ce2a52521c06b018a02ca520c01703f528fe27784ea90b30d041d3838080ef069c42c8076947701140474a3987c20f941a181c4946f1a5c36f4a3582b201da519c63b040128c627a816a945f00e40474a2d84fe28ae21a85f8945303a477645478bc610522a0c5470cd21502513c27d0551286603b88590351284e0668a0f807e375234ec26d039a1a72506c0bb00620fbc03d4a05855202c42334a038082041a500c3c300b927fe267851093fb10cc28b49fb863a0c324fbc27d061927d67be816293e73bdc0de49ef86920d1c31b49ed80ce09bc731432d865a19c24f5c0d5055924a620f86cc924f033473d49239d6e1a2248fc6b31cb90a9613f82a4923b0c8c48dc27d1d95244e18180b2922309f40ca8f5c921f0654429490d8a46114a484c33b06ed14ee0c8853a920306a403c88598d2e1b2242ac43d0711214e1458bda909f10f41c3480f8682200e21e83809003008c08347fd87de01e23f2c3bd00b51f760678de08e6310c41c0472d8a4606a2394c1110d72004a347c68f07ce0d62393c51f091a06a476781108e4b1b3472e47179c1a07ea38ac1950a211c3e01e80548e1b15fc385c33b06f11c261b085df1c2a15ba383c0c908120242381c34106d91a7603b869d044d1bf6145830c8df3032c73d46ef8c9e1732375c0630e491b8605b8e9e8db318e46f946d58cba382a368c6391bbd04be032812e80f7018c03d422780ce089a098c065026104d6032813486f301441bc407780c601da1eac06907a90dde028837686fb01441be437b80a20dea088c04d02210f4e03483d280f3018c03c407d80c601f2345c70b0d151ac638586b08d9b1c3478b46838e1a1a0a35fc6d50e0d1af636a86fc8d6f1b5437c46a98e121b32347c70f0db1004e34780128d171a2c00946838d06004a353c04702011a960c3871488db01bc23646a380de384a32cc6390cb11a8631c8dea8d23033c6e2468781a6376a1eec07107b902560358094812301ac04845718c7615c21efc07107bd0f8e03883e2847301bc11c423180de08c2119c06f046508de037823685db197417646518c721942273c65b09cd13a632d84e889d7196c27544e58cb61392047c06b011d0236035808c812701ac049456f8c7615ba2bbc63b0aed15ce31d85728aeb18ec2ba46538c72194a32bc6390cad195631c865485df197417742eb8cba0baa078c06d01e105260368148828f01b40a3414d80da0532095c06f0255186e1a28df68bff00f46eb45d5819e39f22d1c03f1bc914ee1458e068a0b177c33844d38bc6096a248c1851f050f462f1840c85bf14ec0e042db80820402162c16100820422146c1890a6206fa112c1890a2d053e7008516823713fc43e409d8daa1bba030c03d1c11015e34a80118e1a1af2006c09d15aa003404e8ace801b003404e8057030604a403080111d7e196c32e806d029e008c10482890235004600686eb013a004202bc05700190276006806d0cb6197404e81831f02053a085c0230411027632f810b066a0b3a02bca05013a198c02a8e410142015a101c25f018e0ab20ffc0231ca638ba099c0a100a904ae32e8ed08217196c32e800d00da042c0c1814f002e04aa008c011146104ae068805482372a9c2e98ae082170034704809d807601b4331865b0cba3ad202bc16b1cb100461638a90801b003475f80111492046c1448e3914960a2452285f70432162452c4011813a003400880571576032c75f8aa915ce198c330872b00aa29ec12d803b00723a5401f823d143227ec0958ae2813b04cc008800d021607fc101809d15c1080e1448f091c9a2b720ffc0cb0cc6186c311865f00ba015474a81c1037a0b5c26181890ca20f1429f410b8022032c006810b0cbe0cc402e8055003207fc30d862b0c46) (ReplayFast.packedGroup 6 0x15dc2b8836714b9125623884ff0929377e2778fdb07ae04fc7a884e70c6218d436a82ed0aea10041b381671bbe39727f3c6330da93f9624f84b512dd1d1607d87449bbf02046ef4fe38be223b25a7c1f514dd0fce1ab8a4b07e609045a74f5189e23d42741c34b1d053d7e24f84b113653d767ae8f5f1e9a04fc6ef4f5d804600947ae4fe18086023a2afc34d0abd3f7e222853e9fbb079c15e4fdb88f205142734fd9885e0f7a7ebc4ff0a4d3f561a2843707bd3f4e01f83c89fa302c41864fcf834606743e64fcd8a0619e27e5c3e5085e105a7b8cf7110153f26057830c9f8f00941f24fc589fe26aa7e1c27904713f060118025047202c41f24fb1815a02bc7d84fbf804a006c0834fbd88a216f43044fbb86c23b727dcc45d01653ede31c867b0ce13ed63188592949b03ec5264fb3826e059a0f1c1e303aa15c27d8c239004e0f924dbc49f136d3ebe1b08e029f5b062c07481489f57034c2354fa99f3627527d3c5bf0aae3e8a7d2c503136d3b9e2df8ee69f4718f42c94fa18bda25827cfc2f911553d9e2598f669f3b13f42288da29f3711cc7244495890212541c685249f333db424e88d69f2f140c4da474381fa03ec3a145b78b6e190a7cac01b04013e4e30c86709f230a8c13041098c7204227c7c0ad03853e361aa8e109f17116c261853e9f13170c2ca4f8786c6105a7c2cea911b93e0e1b381f90ae92f165dd8bc90ce62f127c0c18301653dfe1b384168e9b03ec07e874c9ef3126c4e14f75853e183a7b9c27905593dc60cf87969edf16cc7314f6d895e126c45e4f6b895e12c424d89749ecf12bc24d879e9ecb07541004f6397262f8c2908be69bef11c46fb4e87896212cc3bf4a198cba3a1a4f6c0b714311c9e0ba872682f305e44f6469388521a4a480c0b7120128ce3358a3295cb10cc572485380d6214a774c02f1dd139d613d8e749cb317ac72c4e8582f63a12570c42b15c11ff605d87fc892f11c424b4aa781ba2a9a51ac02d14693d4e2788f5283bb07741064f2188363c823f1c18f0fc53d860c78efc9de300b47784edd89ee3b726e9c27f1ba52a262d08a888b230a242c84923819a248a368c67b0da1053632d865d029a009472b80af07ca06340064f4d9e9a02447afc01900363d7611980b107bd3d4e09f84e89ea304fc7a7c4e70c6a0bc27a6c0a3014a08cc01383de9e83110414280b28e4310f442c47138e261c8239bc62905d51c4e7a087131e8a1cda7a4c1b91cbd3d1607d8b0a963307c458c47218e423d06034806714c53cf613d820e9e7316940f78a889e6f008c00b82009e67074c1064c4f887608d238ac4410e292d3e1ab8ac095e72d3c5798c4e9e6316cc2d485b913c526062f685eb13013cbe06682ac9e5b0bc412686d492ff16f42dd897e9e5716842d985b1130525f64bf85a712f9214e06188529e4f0f0c73f4a2f818628ba6f1c03b1bc53c8619e83e907a53c76178830e9d3f161c74f446d83b611b278cc0cb1d5d3c5e01b839b0ac60d623f1c43909c214522fbc5f70fb607c43f145f783da07bc3fa45f58bea02c42fb4f158bda19da789c39907de02ec20e84a11d423a2437a84b308a51a4e0328051091605ec3498ea0821b0cec20e83ef006228343758699021a3a241bb4f11819a3aba787c05d00b60294785c01b07013c2615986169e0f13dc0b54f0582ba023a77fc4730901240601689009dfb13840a44efb82e202f45544ef983f615d2573ced90da62b9a03bc159016e01da5a7c15902a62d3a77bc17f1deb124c0884ef387ee0daa778c159016e01e2480c15912013ba6121807a9dcf155c2b74ee385f219da004c6e31d121ae4747800902211b862ab85708b37019437045978b3618942cb4edf82e2312a76ec5e30116105a769c33f07a5364651b80789b1f17843384cf581f61222672cd8f19e633942bd8cf49b1f3b4c6c7857d1b213b4e2bf85811b553b466a285811ac13b3e17c86789d7f13c409f81649d7b13c43384eb98bc215da75ac5570b313ac607d8a8a9d5f0f1c02e4ead80320822752c4f102d53a8619d838f06ed39fe01c8e7e8fcb00fc3f24e9f887e0e0a74ec0af014a070a74dc0a5014617f274bc4011d230d0c1ee4e8d83be0822743c08d1b860242742c4d102693a0e1a686369cff030c02c4e7d88760d341ef4e719ce203f407d874e9ce31de407c87f497432e845d1848f16e939be32e86709cd719fc3384e698076016a242c355090a18442b44e6386aa39862a785649cbf13d42a24e5d830e2aba72cce490c22175a728c1f1058111f6308847d0ad1393e337816702ca01040484e038aae380a725c54f0bad392627e84d49c8f17a42a885d69c87178c045825c9c830d741b280289c6f0be418b4e2f9982332c2e98cd49c2b18f4709c67d0ca5382e07c8b0a9c0717042b74df78aa2185a5afc24316bd37ce22785249bd7116c2a44de581ea121a6f0c06b003a00540368ddf820e05a26edc4f708252e165c68b8502aa2cb26eac06b00de097412c85e11605373615980f7057d372615982be97b701ac0368bda9b8b03d40b44c378a9e159a61ac5bb0c852f6e27a81b902cd2d5e2588644963b027c00a8054963316d42b34b1181f60afa586c4b308e6120a585c4710942120a24bc10f0942125a584c06b003a0054036810702c52c1e00a801f03f528ce519825e85c7)))) (q (q (q (ReplayFast.packedGroup 6 0x167c2df89db0bda182a1b3c4f70bbe3f9c1b083670ad6409a26dc081025204fc26d867d1c921e540948f7913bf0acc15f80fb0f89136e09f812909b6277c3ca4f7988e636e426b8503130d277e4ef894d16af0acc17c8a6f0592084c18a49df88e629246dc8b5720551e564e484731f49136e09f80811c92136c2f5879513bd3d46771894c93bf17ac09f85df1fca01b481d86770ae20bcc6ef47958252277c2398a4907961e52586c5eb09ee0a7481d8b0c8f2b13dc2ef859f0c161824222840d06a2121c07d8795052e1d8a5abc5d11e11136e27b813f1fca04a403689c91126256c239903b053a136c26b83cb1fde2c362ef860d0c1611142cf84130ae201cc0f3824a93bf22244a6829d0b7e193415385f51a2126de052851681030204097873909f226dc4ef8a9d1ef240fa4efca9d13bd26de5ab812f0e7213e454e89b6952b04fc27885290a4a066427c81671e9e3d342744a55861a3872526c43907bd1cee1a98e108e7304fc2788f5109d104be097873911d2295446a4739825e1ce404088d311e211cc47d90631b811ce60978b5714aa235a166c8ef205a233a0f9c0fb161904be04082cd025e4074446412f88e6293454a812f03e60f346e0851d07e211fc6e441f3a03a21ea097ca4d152a11cc0a882d9133a1cec39c889514de0acc0f981e9025e0afa54acf7913bd29365268a9515fa40e483c4a95a05a2672526ceff13be269c7d484fd15290b361668b5714992a9e3338576953f2a7c4a84a4d94aa26a2166c08116ae0b322aac5570ae50b364db907d14aa21fc52a84731b7201940a882d9149a2a9c1598617057a0afc166855503e6013c09749b7936e191283fc3eb0c1941f680e8876953f2bac2f88551153d3e967d284d68aa713f454e412f9b82185c6dc817b0aa6036c097507b86a6120283bc4af20ed41e64d385dd09fa0acc11485d10ce904be09786c3002541de1a98efea0e705940b480c5012141c62398db8a0db17ac30450598032009c1b5504999da1b542b84afd88e62bf281dc55b0ab24142813cced0bbe15bc2b8835f1c1a41427bfc4f70bbe021c7bf4fe589ee177c00d808706ce3f2a77cc5eb1f793b9614c82449bbf3b940fd82b905d533b6319855b200d2c061768443057241420f1c10720b10206040813f0e6e324427b85df0a2e02ac1eb843d08822c0451f835f06c20d9c31386310c6a11e401482f108da078c2ce85cc9923029c8134b0188660f5c20647378bbe377c7a9456b80d601c404f80ab16010c8668e821319d9020677c83210101110e036905686430d9c1908443200e04ec08344438576041a190c367100102068388ef906ce0d7c72484f70bbe412404084430ad60c9c39b83208ad741b477c444383c64142195cd9d192214846d2432189ee412481d408189ee4124838850f1df20d9c1b0835f1c9215ac2b6907306560c840b2816b20ee04dc0408a77081240ec314863f0b0a162c2218fe520a141ce77c84f7209241c41b0836706be39247b5906d064e41dc81d862905da04ec839503ba0a2008c23d903aa0ef11b483ad04b05d541b61b084f71cfe05aa7f2c1e5045e02ca7b5cf6b1fca41b2839cef906c2131408b906aa0e31a04724506f80da007c803506d92f612744dc506b984a333c1638d2c9df3177c8368faf1df218fc27b85df1f9641ac035808720764142836c5df1df213dc2ef8e7f1f9541ae318863508f615d409d86d49df3009c00d85591df11c7e38f9050a0d3113c22888ba89f713ec292506191ba1df483084751c31419e2a885e90bb1419642188e7116222fc472829d08a217a468d506389f6237a830c8e709f6237282fc4390a2d41762f58da309ab13fc27e88d4897b0f3426a44a5894a1ddc25688d6894b12f42528772a0b7401c0b28169003206d40485059a08a0bb40c38164a0af0bb4177806f20954156036806f05dd414e04f80a703862c22828d04b209f00a4826c13b200d412e15c82bb00514126036806b02d1411e2288db0926f3b6c26d8937079a2522822c16502d203140e15043853a22727e5cfcb082941064498abd12b540fe6f989a6a07b0d0c1ef503b8c76197415c855b0c6d40e61e68e58a06f13fc54e50358b7e195a819c1b5066940c627f8944a05f04a4176502d8bd60f346df8a850bae0874179861105de04a46dc502b9dc624ea7f3c56f1fce15da814c5990b2a10fc1c05027815a065470e4faf8bbe3eba724c63b0bbe3fd252dc1e714dd177627e8a5b1c9204a430885dd0cf2400610e900089ab11d428184d4a04b140c33a50238bbe3b9a6e2c4f102d205947a683d7148509261608dc50491408603981689b8b01cc6e2501f81ea06640b2501d83da29ba7cec953126a3e847ce501b8936406627f8524a02f17b480ac29d0c19404e07e8dc89ea313c47a88f5d0bbe377a808c88b169e27327e2c4fd1f89403e17c8ea8a01b2d3c446500b89fa3b3a804c50309fa26e2803c2f105da0a0c11950058c520bb2801c12920030bcc1774d77873e0e741cb8d769fff068c71b4ffd85f20c527fdc1f114dd38ae27b8e2a82bf057c12f4ff981f6120a7fbc35709013fd632e8dc29fe717c433a49b38a0626ca23ec47d0c2d3fc600d80549fdf19cc18a4fed8c3218742c94f9b9c8e23947cd88ec9ceb033473a4feb84262c9a7f4c0190225397627f867494bb) (ReplayFast.packedGroup 6 0x13ec724873706ce19f44cd44db889e2502257c12f027e078c04084fb1c9219f41b3859f0c9a16fc32585c50bea136c25785eb1ab913ee097831b827e13c439c8c9110ce1ce404084f10cba042433e813f1922145c05580b1014a10e470e8e4f09d60c7c31386530caa171426342cd81da045a097c1e3025e23bc18d8875025e078c47381e311a2113c3be88dd096613ea097c1e3025e23840f185eb09aa19d2097c31b03c6154c1668fe5025e177c1b085c50ade156c2ac871e859b154c0f182cc90eb0d847f285df025e17147f3856f00da40ea289c43907c10c6e18d812e892b0a64305444b885e0f8218dc1e3092a16fc18d867d1c92118c22588cf11de23841e68f9a8897112c46888c720ee239a225c5f50aa6233445f884311ca112c2f58299040e346c79e8cea863712542df859f03c60c6c724864b0a2623bc45988451fc60a5a289c2a70bea144c45f88b111ce210c25785eb053a3482289c2a70bea13f4289884b118e22dc47b84af053a17b469045138bea17ac26d84af1b4e144c2288d9e89b720fc53188aa863712542df859f03c60c6c44488ee8637118c15385f520ca136c456831b11a112560f18875092a13dc7f285df0ad6256c47788b3108a23841b3812914920f2c586495b90ea12540f1895b11ce210c45f88b108a217ac80a495b86ce13f40948ac2892b12540f188cf092a078c466849510ea078c80588ac892b078c24a4939893a12dc3dd4495892a23bc81688e0892b125426dd07709b6231a24ac8bf095e125446a487583c619f472488751182233c47083531f323bfa43ac875119a154c468487590ea41dc81c88c690eb22fc1a98e1111a9136e1e685dc83c702040f1867d1c92136c09f84f10e7221d4803905b10030064400487589e204fc31a82bb09d610e41ef801b0dfb041c83944db8dfa020443a84db12b624e44d7844f2035256e37e84db207224fe81b901d10f91bf604081e310ea136c33e8e490dfa265449cc2b309fa11cc30b86790a960bcc57e8129200a274237ec67d1c921bf42f58879130a264c448c4ff152521e627e86748dfb19f472485570c7a1bf457e812913a121d604081e30cfa392426d859f0b8a16fc43a873909f221e4227889090f321e444884511fe625a2448ca950c1212bc4c048799526268a43ac67d1c9217142df859f10ea21e4227906c90f3113c3048981095e0d4c77f848901f61f2243ac87510f2114483648798aa6259a43ac96b12b6268a435c13f09e222423cac04502d11bf680e887486370c6c37e886b153e21e237ec29d1b62182c22885e912d10c6e2278f7483c7078c18d84f1027e1ce46768c9106ce21bc31a82bb09d610e41ef801b06861e54839431b83c6136c18d893f0dfa154c2f58ee310c224e422782990c1924fe18d84db15d624fc6ef85f10aa219dc2ec82f3043a0bbc0948a809bef39042b74ddf92a22c062f58ee2927f177427e83cd1fe63b3c49f4aeb83c60d9c0368aeb06be04ec2ef8a5b14b92bae7f285df1df12a0657e82b3150225446fb894495030be47718ea90be226b24c8c2f915d50c6e0f184db0102264431e8557150204a44e889530636222a4e8c47309fa2744333866f0ca21264241901f0a4d2746824857105623f7237ec0810c7a155c2ef84f71fca3ebc1b385710ade15ac09b835f20a2377c0e986fd0b29264658089d1132204a44a9888b19da0c6e14e831a932313f44c84b018bbe3f941b3812900da3d4458049d195fa26544e889531116113c80b4f5186c23be681d856e96032bf44e8895312ee222c2d48a6295032bf44a9900f135d219e43786350d0f417c27541e38102078c43385bf0b8a167c26d85eb0c12113c228892f14c621aa0f1c0810b8a177c27b856b03c604fc39b8ced19221a1c38b857506be25e6825886e8d0f13dc0438f7f0d0e059a437c2f115020bb20f1c4f7010217142ef856b1fca136c2cf85bf10ce078c094886f0c660ae40fd857506be412a0f1cfe5010213dc2e285df0ad633b438b857506be412c27b81e3200d21be4bc8afd1df221ba54fc5e91f79298e14e8db10c1611444c0497995fa2a7c2f5829690cf02042df88670e7213e44c84867810217144bc84630b7e167c43384da939300640f1c02303c5219e43385f5132213e417c8f9c92f302044bc8737133713e42df89919d9e3e8433a497989b602042df85df0b8a167c7f28979025233b438b857506be2c0417988679322222c8058866932319dc7d09047130125e657e89d112ee256e2f68fbc912318d423c90070032078a3cacec30ae5136e44885eb09b640b44ef8a690e71136e04084db0f2a19f472488910bd62a7433b84f905e61ce41778991043a3de42688a6291234074449431b856629bc18d82bf03ce066407a85710cde05923cac79512b622447d48738912317ac815902d1ea10a6e14d829114492226040859f0b7e17ac444873909f23fcc4ac8891052f0a5c30548898bd6182c14c8877205a22224adc79509b60204449899b12b60a744bc89c90e72379627c8ece9393224c4ad829d19da27242398fa5043a091412381e700e615c42b9866f06a237940b44fa585de0bcc82049798b3e1714307844d12f11e5604084db0f2a3e9439b8fa989f22a727d2cfe50102136c3ca85df19da1c5c2f5857506be2c0417986768f2b224c4ad829d06ce)) (q (ReplayFast.packedGroup 6 0x17ac33b82f305d608744ca42ab8bd619ec27a8f8b1322062428c843d088210e420c845b09860e2c1f3851b055636546cf8d8d01820cfc22983d30dce1bca155c67b09ea130c7c58991031206dc28c80b108820aac69048438c7a26ba1f9c08109ea149c42183f3037226444a3812912c2135e239887509ae25ca4b0c08110860fcc0dc84f5132224c24a3c081037213d40f144d78a06135a498cf6f0bd640943cfc8bd025e1e7a1f9c84307e602044988875023625ca1f9c3f3108524c6239867b09ea3e2c4c884f9031221bc38fc12909ad0fce26780810cf613d47b7871f0c7a17d42f5902507e6217c43684c31f16264417c81891ae63f4428c43f38cf60fcc4b889471bca3e2a38fcf6f099e18e404084f50e3e04a409b89a30bd62924812893110da25dc4b085631dfd268e33d84f50986116c7c589910ca214640ae859f0872268c73049af8cf6130c43cc5c30ca1210e43c88931085264633d84c31bd5210e42187c9135e3d1447348438a9e272443e84711e12210a449c13f05da0c04181873691170be478a48798bba21e4449888b115b0be455e48938bba2c0443cc9531392218239bd06f010204fc70d80b307ae142c7a945dd8a4e020427a813f10de06c40f145d1983a193c619447d93621cdc4cb446f810213d432e85e51f6d0fce2d085e912c1058622f84570165046e28183f2810302040b0811b1ebe19121f9c4751f9a0bcc81784d6845307d444941618b6e046e08d808102c227644f282290c6a0ac41f989cf08e61774578887887e727947d48a5e8453058408d808113b227941f989cf0bba21e42e88229137d0fce09f82ed05e63aa44df41618236058444a8b4f11e1058608d8161109a22742a783f30c6a264444684731e110fce08d83f308fa22321f9c11b027e2644443846f09fe0fca0b0c161056218d4456811b11f6153c4c888e9049311cc30b41618236058412489d508fb13f457e812905da0bcc33c42498a9e09240fa82b308fa0b02124c11b0aa623a20b0c13f05da0bcc0b088fb03ea09220b0c13f05e2087417682f314960f2c0b049d188e627362a78616939317ac2da8960849313c409f82b3049219e410e84f91e9d26a6764845293470d442074961986e182c11e899492bb09945734893958211fc16144a38972127c3dd411b8946046c040888f203a23aa251c11b094623bc5a7889292730bcc7e644a38946046c4ae8939023625845a788d692c3046c25184db12bb153c47089a912930acc49fc4710c2d24e626d887e8a4f008c82644db8a062a72251c13f132218d4178821d0bd626521f9c6790c2e0bcc1f9411b8236020429384db1272273425189bc9273020429384db1271149e08d894909b624fc4ae84a303e61f02251c4fd0cf20bcc33e8edb094604a40378e1d04f20cd40cc849b0a4d25765a7888a927f154c49f494989b6135433a85eb20c2239a49ec12902c924de159886b81f6394226dc11b132218d423c813f200e0064176830106060bcc17881071b8a05867a984f90cf1046e435808102c2046c26d8fc51d9d136e4ae893d2072253a114cea91db608a4179812907e70ac41764363879a0fca08dc16110d60d8c805811a89473b6c8018ea8823721ac0b083630946046c4e844a39dc617ac5a788e686c70d8c4cd85531292136c23a89370cf204a41798525152619d417682ef094625842f386290c6611b47c4893492ef0f2c14e824b00e636bc56085d306a225dc80a4161934621ac0b081291392020476d8939137927260408fc5153a27324d1c161025221ac4d189c902363b3a4e8ca9d1115272657e84f71d9e0a7427f84d5135e07d42f5824b1582392c80a807306a20f2c4bb49a386c62bf44cdca9d12a524e67e28a9c823713f408d416182c224e427b9053133603d415882be8be713f427f87b886c713f481841619272414c15d84f7134621ac49c84d509ee414c4cd82bb022e18a4287815105b23e140b083631eda27446208d6f18b229540268ab102ee0a2c03280a30162098c3618da7038611ac2f98c8f1b3602fc512436389ee041c00d808706c63f2c3338aba82c321ac49c8f850576414c0b089c913a33e1428780ad014202bc155846b0bf6280c51f89d1107d28fe26a85eb053a348a501c8ab13a3114482e49c989aa143c52a89c9059e34ba4e4c28b059e2bea4d1c2f31c3a028c05681c303c5266e0b2899b2089058682984f702c2078c4cdc0ad030e387249cc4f7127126562a785d893271974574900690d721ac09f89910c6a0bc44c98c9110dd264e278813f1eba13a24c8c4f1027e297c2758c9120bd21ae435813f147e297c1eb8c910a2d26162028166930307d461b4977888a103a4b7c0cb02d525ae07d879292cf0664293495b8aa217a44a0c2070b05058627b81e3208a070c755810702c2029400d836307ca103a49cc9c9200d233622a8fb8915b07d415e43f1879a0fc2444c871169e231a43ac3551dfd12164bb87c9111603ec0fa848490cf032c02e473983e22a2239bc3571c1d1c7e32e900705e2008c013847b03c112be2578be08dfb0d5c77f464d86ae3982257cc39023a32221b3c01900461bf218dc44d07e1078e0b28a0302cd04be1598b10810304bc09f81e3095e0204477831b1c920d9c33e85bf1166264447644fb927225bc25087a0895f04bc09f84af0102) (ReplayFast.packedGroup 6 0x67c4034d7184fe3ca46e8490d8726243269cc343149910b621684210a49348e144820e9a3710e41ee46ff8a1204c473686fe99f70fa43044b5b8a9e2d6c2b34ced809625221b8c3fd06e1327633d84c30ca1326e2c0857d1a8d3246176862105de01bc7fa85e31c391bb60c1806d01a639da369c6d30dd9322619e80370025077e0ef820c98b30fa478b4c578712009c1064c39883a123c7504c33832a3d6a612c0cb0a913076211833f06ed2f861d2880e96df03a47b04b65827e18d41764b619a6216046944b5f827e0bb206fc0df01b2120a170c2b505c1185e15a861696b726540f3821d04b52d3e2798f8a95f7047457d4405811610124c8c4f31321224e2788892961b19fc7a44afd8bc63e0a429c19510a5295605c8ee8946b02dc51a436389e20d8a208c5e114a90436026810c80130134004440f882219bc2074afb82e2239a578c03d1c492bae15182a101652ba601d805895cf03f44964acf853a0c62561c27f159d2b06130825f054208e255ec07f1f212aee01f805a956301ac0388414953f189c31480f28887029c054830d08852a560618090950306e45184a6388e6121a52ac55b03ee15c2524c0a31f1d29060c18308947f05ac0b38a1981c63b0a501c18702c52746014813b20ad27363398ca4938701b403782f0935f33e45af8c9a934f349c69d86731a7d25260388948934706541764985930a33ec5b28241194526164c2823d04862d824c2cb5b047e32721b1c13d06c525de3388ed502cd25d628b84e88ffb00c43fe497383aa08da4b2c221048925860c683089133008c520471b82ce05ac036871b01c62264024800d12930d0c014494787c615641a185749227147c339851d1919239e06c8110910b221442648bd8ba6089a38dc0270046196c184871b015e227e74c800c87ff13c41ff48899a5a35643398d5c87ff11e409e83ff149a13aa1ffc4f107fe139c1ef813d1bf104e609c84e68f830be43e040ed81da18da442c8a9044223ea38fc71f1aa51c1e022870690fb36a46b886731b4921b621984648f830bf4485471f9aae19cc69545f388ea140c71445dd8116376a293c7750a061dca242c5f30f8a140c3dd446f8092041a22fc4f51f6d101627b854687ff13c427243fb8c9e34da1b3c07f02cd0d8e23c84e685630bf444f4249832a0c32114c29f1171046e180891280af015c08d808109ea126433f81b90a861cdc2a4845708be146409f836302ce1884043840b1431046e08d80570452127c25c87608453127c25c87c10ee616c44c0411b80ae08a424c80810cba046c12486670cca101429985dd0c6a297a124c11b010213d432e82490bba18d4310889307f619c208dc3670a9e046c15983fe8237237c474846f0562046a202c08109ea04fc202886f0c6a297c29b8888880b020464881b10a81092624c808109ea14fc27c8737049214644a380ab016211cc38f8a548493020427a865d027e21bc31a82b10c42224c2428671080a05a407a82be845308a402b8527110a092424e88708a4f2584436422980ae08a44a48249810219ec27a863910fa3e2c31484f904921774094852715864042293c8dd0236239a114c0810cf6126427a8961045218a4328859f1302268c24e8527115d08a64b085dd045225944b8811b117925c624e84b70ee5259645f849d11a92586040867b09ea3ea47c5494992921f0424e87a690db21b43b0849d0eb921b625b84a110d9252625b84a112e5251e4d884a10f9524c67e98054912704fc27544d79a1635443028d5c87e7028c050830c86cf22745a788fa8493020427a865d10de32440d8824886c704fc449836680af191402b42ab88e611c44a242498492059a02bc3f305561884158808109ea197402b85e50ce2135c1b1900d08e63bfc1ab89cd134d0d8e46988fb109a0d8c47444d7810219fc31a84f5027e297c275850d0a1614dc03883df02ce295400d80a30121092627a86710816397a02bc621056218d404084f50cba015c0dc867f0ce2135c4988249127f270c7a287d88493153c1248960926304fc4c284ea91130aec09f81e289af23ec46f854f127d015e158848500ae0ffc2a789c313aa25942818ece87ff092480640578576188431a808109ea054432e82d9027e297c275850d00e20f6408a904b05a6078c01580870a6e14c429a8b6f07fe35446128c571a721ff402b8ab0890b22e458088fa88df23a44e888fa855711bc04084f505760aac44481b9128e2644094813f1262135c242493191ba1df423e88e691130aac040862910fa24c44ba901108e62222498c8dd08e22222155c08109ea0aec15882ab0372251c4c8813f126207c415e4931926225da155c081056225c44e882aa90fb19ec2618aba8557153c1558b4f129221f2155c2ab12ed268e29388aa92ef3dbc45f4975810225c633d84f50cba3edc3148635027e297c275840502ce14c455d488989020d5444445279d9e36c427c8fde88fb140c43a43f387e611bc293847d0dfa046c4c74527827e0d9e803808109ea0d9a1f9c3f30a4d1cde09b8c908a4f1cdc44985271386046c4ea45278e6e020433f81b90a4e13d44b8847302363dbc4ba845b1e9213e438f81e292e3224c4b0c9c9111921d62388e168e6f21d44e1896502362754821889d010213d409f900705e208bc10e87370362059c039824690eb))) (q (q (ReplayFast.packedGroup 6 0x41861d98f0b00b1411635d86e506f5394e0568e5304111a4e05080ad00aa00643498209164d1a4e59c891b1646048458f818b1642028402a803d164a09cc349821516791a4e5078b3100ba0ed41e28b33166e02fc34943ad875a186a126c24d0551374e8228b3e9237374c48d8b3d0e562c9410c8e751655372e1d78b931b9541763008b36a08b180c5954dd3964e246c59e8dd3167e4114801d0031655416e10a8b24a08b246c8224dd3964e374c8308b2a9ba709fc82e491b92362cfc82d8dd298b30cf462c4dd3965a374c5954281a0a62cdc1408b2900ce09ec5958289167e013413186cd0d8e02c405686731676145c28d85350a5e2c8c59c8313024206b2829c27b16560a24829508784f609f45939085858e2cba826d04d166d03b607580eca107180459e5081819e2cdc0668b2b076a40fa83ec059007a2c941099011165541e606680b2a0e7019c1378e8e9eb3099c1368b2b1eb22ca281fc6071679163e83b80bf00a2106c034903f1656076c2c78e8f02e605d40b78b2f16762c840368605167e2a94487503fa07e2cec5098abf1662033405f841b1e22015459c8017121a1bd47448c391bf62c7a81fca13157e02fc20d852108a61bd47448c1d09163c4459c458f88360cfc74483790af202fc028806903b6163c59d81750a421b3437890730c0a028c0528feb8bfa2cfa2c7d03f03b60144034841b017e3b8437386cd0de2163c05f841b1672243455f89ff877e2aea2c7c3c715ee2c942c78b3320f2146c3f2805d1662028405289ff1e41163e427858f1fd541e620d86f10fca2cc455f838d08a5076e131826504ce09ac5948b2703b62cfa83bc38d166200fc1c5805aa0e710742298a0f157d41be1bc857f1679419659282191655418e1c080a500b1416e82d8b2720c31cac82fc2131649416e48d8b3f0512162410580191bcd246e2f3905b163e246c82f8b2a9237246c13d905c92372c9c59682c70652246c597505f819601741e29050a0b7032c82d8b37078a017282dcb3f019606148298b2b1bce005482d80b120bb3b2c1948b2ca0b73d1c7ab8b2712462ca2829c605167d41463028b36a09b181c5954fe99fd20162824c3ab00bd40fe0b8816f207e2c7a823c5d5208b180c59e5043842e084c59e8b250c0a175459b4e0589c23812820c607166d40fe5508b209247248c59e9003842a01845924923a0220ed45998a13166203340338275009e1604215833b09222c8c4918b2f00ba0e2c1e2837920062cda5fdc3a91d3d2e1603f816a969b2d345c2490585f20bf4482490785f2241a481c2fd12052d065a08241047a2d1a5a0cb41047e2fea3edc81101fa22e239fc73f01f203ec3ed473f8e7e03f43ab413989e204e281dcabf17a12f7e81d8bdf07da2cda81dc3ef07d22cd2551c33b154540c62478a6486df012c1b749f98c720b5c4fc502d893640c431c902ca06318ec31c849b093e07c44ec502f887e0e22816c49f11e140ae5548009204f003c1bb49758ea203ec3fb45158a2a25d4059501f81de051a574c0cf15d1405e066805ea02b0e6c6c35011819a0172806c019004e0db2805c2f706292e1e227852895e72bcc5c349758156029c038806d12e92e6e120823f1735370e2f18dc2956318a431985928ad7177c2b5836115612d460ab8b50a00b3a241bc50038dca3d3a7f7c0ab014e145a7f3c2ad04b129762ef8a5c9fc7177c2b74fdf84be3d5c1304fdd845a41d27e8c3d70a1613927e6c25f018e023a7dec5a70c153ee603083369bdb13846f64fa99e8e165247ac8f503de21327d0c8eb03de2112447c1f103da223a7cdc61305793e1631d86390b9d29967d08f85097229927c5cad71e262b4a532c1231f363e2c07a847f0c723e9416b8adf15a229940db8a0e9f4b3df45404fa18c721f0c7c286429f3b06e42a14f9b8c7212e47ccc0fb01f21fea7c8c6dd0dad364605d8c1d07d636427c7c17d11cd1c0e01f87029f1718e425980fb11e13e263bf81f50fad0b4e31c82d315a13e1631d86390b7616d44df4f838ee603f43a442e3856a0b8a67dc5e919f6391a5adc28f16b53dfe6e8859c87f70fec6be4f79845a0bc27b7c5e10ae13db606581be9587110456149a3831e268a7aec52103553d6e33781669ea313b427a8148952b19bc12e485780722a5241dc85703e220ea626c89f068600324f4c44113d12d367a88c4d16993d4e2ef85769ea305645a64b4b82b2054c5a5490785fa241a7a7c173017e1aaa142c28504713d2621883869e2f3c5c6588d0f0426334a78bcf17043208546614f17993e085c64b4b8397062c9a398c7311727006c02c4b8796722e1c0aa8b9297072e0c0aa8b8a969b2d540a98b4c989b055c6264ee98b763ba277cc1ed03de23d2774c5b50b56278a76dc0dd02213b560f082309d8310e474841db83b616241054bed97da124c5ee4eab899e0522750c2730d9939de05080af08cd39460c781469c53064c08c4e25823a2cb270bce310a9128060678a0083f700f410081fb0bc215ba417c82f0ea206944064e11819606140e14df9819e0f142358e7f08c610bc20a4deb8cf61522396c0bf0e59377e2ab85bf0ae137460ed82810411371671c803d1b63028c02a4daf841e02b408c4da7819a3b026d2c03b020d366e06581c29b2b10dc1a283889ae713fc3c9c793034a068c3a447938f26) (ReplayFast.packedGroup 6 0xe3455d8b30840b10740b881210726123c102800b20550c2e1828b2b05ba4142102c12107260812182cb1d06160c1459f430b85ba2cdc48d8b2302da3fac1408b330b1e2cd2182d01114260b7459b891b16460ed459985ef0b1e2cec8028b3485bb0f1435e42818876400a102c171091e00220bec41d071a1c2a09ac41d00ba1f9402d80a3166200641c6833b041615e41bc410b86822fea079c0d51c0d026e0128735166603cc590809b083210a421182811675026e845820505ba2cfc09a86c1167627ec0be810b164e1cd45998275163e013404d80d7002e05c438642dd802e0b747048b2a85bb042c8218b26840b042c5938275163e081459f82c7165e09f4745420582160b720bec6c1167605f477a908d13f62cdc59580b1122105f613a8b1f02fa05c4845417d82162c9c6e98b2f02fa09f41458b2b20862cfa0bec17d04ea2c7c0858b27165a374c59787351666123c59c80f31642013404d816d1dc23a8c1028aad16560c74185830516520b6476c823b054d2ab61098217155a2c926e9c275163e042c848417d8d822cec0798b21004a01a459a843902f90a0659a817d89c20f92085c10b04f62cac8468275163e0a1c597817d05012ac621c8dec93f700740b680b51dea02cc2198b368d83008c3608b271caa2cbc3608b271ed22cac8468275163e05fc011828104111b0613a8b1f058e2cbc3608b2b156205b44fd8b2c956309d458f827d210904d60798b21004a008c0338069165204d459a46c184ea2c7c0bf87351666124c026809b01ae005c846891b1646410c59f86c10e1b2aa435581210dca2ce4386805a8d83008c0338b29050a03cc5908275163e0b9c8424135887608e40a283e481e703cc597801d0d822cac558816d211a3a1409a8b3f0252009400b8f231ba52ab657b8b3c81e703cc593827515591b0609a8b3f003a05b413f86c120f23a1609a8b3f04ea2c7c0bb80650e6a2ccc026809b083210ec22084350d562cd459d8b370dca0cfc249907706ed374e187904b1e392ac609a8b3f01e60b765938275163e0a2c842413581e62c9c745813504ea421c58f413581e62c9c7458275163e03cc5938b2d058e3bac59740f381e6008c10640f38046395459780f3167a162439a8b33167e10ac13a8b1f02ee0194026809b01ae0094011816d1ed22cac84682091ba23b840588b291cda0b7409a84cf07ca2cd47428519167503ce13a87350252167c0798289021503ce54f8ab10b2618c4079473584ea2c7c0118735165e0b1c5938f5904120ebc8298b368e6b3d6439a801d02da0dfc1da9081167a02cc145827d1ba53d66012801720c5394e0528380922309d458f801d02da244239ac0250e6a0e22488c91101aa2cbc7a390908e6b09d458f809b01ae009420c843d086e10c459d8b35166e05fc0348ef51ca62aa41c28735163d394e13a8b1f087a2cec012848d070a0ecc59c473592360ecc84d8b228d8300740b680b51dea02cc21a8b3684eb05b408c409b84c6008c1048263003a05b45938267165641e45938273165e098c0b6830f04ea2cfc21d8b35087e2ccc19f844116761cd459b826d1652099c5958273165e026c06b82d905ce2c842688e850d821b14744809d1e422cc4509907720dd1cd613a8b3f02da10d47ac45ef8bda14840cc84f9166610742228601167a0f1c59c8541091617bc39a8e52a00b2cc4599833b083a0144038838b1dea05b421c9061167e246c59180cd20f23d1c7ab827d164e2ca4597858102e64014839506182da10e4801c27f20f1161e2c38d949fd710fc0b6827f163a41e2377c5790afe2cf41e386ee9dd703347754e0784fe381a745d0431655394e77a80511236284c5918b3102ea0e3474548bd84e222f2556c2c7163d002600483768d7b033c02e416da0062cdc7298b2702da107c59d8193032a3ef2349c3b30c3505b68018b371dea394c593816d1fd62c8c84a8693165e06440c68195163e2ab459d90610d7a2ce42468aa904ea19da35ec6bd21122cca830c6bd1666394c59380a102422ce41d9907c8d27400c59b8ef5212a3fac59186bd1666394c593804f02da02bc0508273144a1aa48498b1f03262cec290909d035a4184349509d814202b41888313055a2caa349c1930d262cea84dc121167142567298b2700ca2c840c5818d1f793fae7298b27030a061c7ded085163d3bd605f908a8d7b1af484a4ae1871a242235ed003166e107435e8b1f03162c84032816d1ca62c9c0278185164602fc0c88b2f04e63a3c7448193167602bc056838b0e1a2ce4245837b15c215e47f546bd9ca62c9c35e849316760654842470d87160f1c1de8b3d0e1a2cc235ed003166e3bd459180bf083a394c593804f02da02848498b2f031a2c8403286bd1f7a3a3c744837b212f0e2c02e4fbd9ca62c9c057827504da2cfc7918b288d7b1af459c8e53164e02842bf8eaf16793bd67298ef5164d1af67298b270d7a2c8c77ac18721091af62479003166e0e4c20e8e53164e013c0b680bf0a46048477a86bb1ce61b9435e837706f62b84260800b1d1e099c7de50039ca62c9c84b8b3d2136400a77ac1211ca62c9c77a9084a137425c59e8e532133085c5935097878a4256050805ca127394c848c2c7164d423e0f08238a11b02f4845c91b16453bd60b68191031a065458f8aad1dea2cea844c0af0142)) (q (ReplayFast.packedGroup 6 0x2cde6958d010c0a34c2139c0fd01f61d02137c27304de3302344c0eb0d112cd682a8e1c840b02fc10243ff80460ffa38dc65d0e35015e2b080569667108c76948fb8c3a23ea598c0d516412b3e33f8ace82db13cc0b64ae1883a2b82597c0cd1fd10a9606a82a4965b13b47e84b2b80d63d2a1b8c42f06e1110e21d8f22804300842214b298cf62d3a3f0c18b0fc104361c6810c87ff005c1ff4443802a110a585c61b1d8e104a551c1fd0402075454a4a8d818a28ea4dcc0c51e0925060bb8eda8e4f0484393493d87222a8a47dc6250c6618ac4dc48f7878a0efc76e48ef850e083a17ac2f5056d2376040877d8bc63fd214ec77d11ba11c446e829d11de13fc70c48f38bda18220cbc63d1f4e3ad40cb86e091a3170c70a48c79bb210cc0508516829f06240a748b785fa3aa2453c5571d6a3d0c2c9419b83361baa14ec8dd053a13e424b877c8ff313e454942b7856e3882256c67f09ea2a3438643a389ea387a1d0c0f512790a7614e867b186a23ea14ec3a1053a190c47d43a196160a7625684c3118e16f424c829d0c12179c2f688f707460e841aa83731f4e23ca256c77d053a234445b8acf0ff212b447d810501f225045f180cf114d250625088dc914f229c421805c895b1df44a084ad0c8125064a08b0b8b7623ea567c4f51f3925062cf86510c7a16ac47b48d1862223442cf85bb11f60b3c32c48d1853a3dd218cc5e31cdd0a763be8445053a14fc27a87f901f20c62453c8f70bea17b45f5484b8a9a250218ccb0b11b90a763be8b2911a2237424c8471053a246c3fc429d888a13cc2a28199037222dc6da88fb1656212c14e85df11e6015c45382f7159d0a7622284f30a8a06e445b829d0c7206647fa88a705ee0c62595c5a31db92ca624c844d118e130c32288fa964f18ec6c744ad895a2372592c5eb0bda279a591c4ef0bbe0f641af8414964310d4235424b80ea092a27dcf6709f501ce0398b411689070e06881c2938f043c4e34b1f9ba2083c14382ea92b716ac4ad4af79f36159a571c6271f691c5664b8ca5058e2ff2145c71502ce0654145844115ab146409f830e959b05c40d4471589e213d438a4abf8b12348a213c3611ea50cf6213833c80e701cc5a08bf90486303255ac073047e26ba4f7c9ef07012ace011802720b229741b64aad86ae22ea4bac97501f203f43bd4093818a024a530c42f07b928c62128ab4940702bc571404182ce01040b24047808e010c0b449fb8ade15647e5414981c605224e3c0f7024926e64f7838488333cc420c41398a1a04e20b6c6190c4605b24bec03d00b524a6227860892470d5c2b2491b81f2120a48bc0f901f61fca488c0f901f61fc239ac4b90e6922f6038843915991e0633383308e6b128425989b8896326b427f89c68947128c3e9849b0f85128e25884a28e1b19fc530470b8bc6119a26cc3cd09b11bbe2f085748d8b04ec178825302c51b061a883cb08091a8e0ca85168bbb178c2ee4181883e060436645ef97e605545a4458f85f20bf43c0409d883e02ec1f584d102621b14361809d0d360f4c00380788a6319a40b5452f831a280a288c0bf12510cf619e8ab288333cac4be4379808a25221a4c40115d90c2e1738ad50d460c242788b84860b028c10442818a622ac213ac38b0c3509362978dd882db178c735413584fe02ca04dcdd1122e097a004c1350af20c2c004828116550026185809b167e002459e8b1d02da09d459b8435049909d6004903e826b002459e830504ea2ccc0048b3d026a2c9c2bf8281042e2caa140c2751666026c59f8009167a2c7448d8b2302da03cc13f8281166e02cc59a8ef5083a0e54220833f16760de42908e890dea114c2238abe8617002459e8305819a033c826427580122cf404d8b3f1fd62cac13a80cf208109d604d8b3f1fd62cac21f8009167a2c740b6824d81660a2484c409b80122cf404d85790af62ccc82e81db819e372a04dc009167a026c593905b03b62cdc04d8b27019e411c595824d1652248c5968b1f058e2cbc13e8eea849b09e4126409b813604d60048b3d1e7a3ccc832409b826a2ccc2158009167a076c59b8e3116620e4419d83791d1201442f3891b1646026c0b6859704ea045458f89171ba238ec0b88b2b16522cbc846907284eb179c00481350b2e37440048b3d03b62cdc7188b25026a2ccc2158b3107220cec1bc86df1d46033c58e816d165241940e58f4704f610bc59a82a9047622f209ac13508622cdc0edc009210504d60048b3d163a026c09a8b2b042e08645938b25007a074c0148341069207ea09acb1d02da03347ab90791e8e2ca413e8b2712463ef2004c30b167e00245998067876a002e74f801b00b500261858b3f060a2cac0ed82dd166e3bd448d8b2304ea2c7c0b8804d083a081459c83c70012389455d8af716622c940058e8f1d1204d40be86ef164d002e0338b2904262c9c2c4821080130c2c59f82dd166e246c591858f166a10ec13a8b1f013605b400484931676002c0328b211ec2138451885108017246c5918275163e0b7459b8ef5060a2cac0ed820516720f1c20e8171009a3a3c744813515ee417c593400992362c8c13a8b1f05ba2cdc77a83051656076c1028b39078e10740b88009083240aa004c3051656076c13a8b1f05ba2cdc20e891b164605c477a820516720f1c00580090833) (ReplayFast.packedGroup 6 0x29846e783c8936726cc25885a11f8926ce25885a1136527be331865b0cc2003462689ee9a57308c69582c7199940ae050830e81ab15242a180d50866119a5efc27b1d192f3e103875092f72f7c81d8bce92db00941b647a192da113c4bd479d8f3a113c3d0501588a211343d74ec98cfa3b22802d0050afa15fc6a45005999215ec66a4e559aaa34f41f78b7099bf338c66f838d19cd2d461038b508227044c72a833493df105c1f0458b8b1627ba0dfc0a3015a06fa6cfc4330a85281606a8a049a3f367c6d48d1f0c0a3672801c4931a913f062df8e148acf07bc2b3891a89030d542b286110901248e2d0854d12453eee32d84f1164d04f609e802899db3b547218edd0bba0754037804b068633b44e883631f81163622d8fba83cb10440fb822d0b1a07927fac2fd1e29396e1158db6885b113c4948b871be6183c216826b02ea396a7f5ce7f142609827e7c7cf089e1eca7e1c56d1db9217e14c885e9dd73b547758f049f3b097c7e1826092df017473f8e6912dd3dc61068f2b8032016a43bcedd1292177241ec1f103de20f23f5c45110ed1d1679587450fd5202e2f68d5c8283202c7e78f7112ad007600e81409e3b13dc78e4ab3803e2aca486c0bf1219322605f8c8894bb3d7452e43a38cfe0e8a72bc18d1cad0ffe01283fe8e37198c38d4f5d8ab23e7274ac6ff1d2904ae33082610256097a37fc017029a198c32e865b007200ec520430b831a0c2a0bdc17b0dfd043605d810c832f16fc0cb49fb8bbe27ea362c2bb0d892ad61478ab495670064559451182ea1442486c41d121932260ba8f5c8c8701a464445ad8b5a190a405c80b0e9e06944164fe99a7a351c1c68d549fc3189c5fc4fd18946356a7dcc4990a92128a7cbc2171a153a2e3958fb89b3f3a2c6cf4ef5837213d454080e302cd31ee17e88a298ef199c12d4b0d961a0edc567418582321a340c2833296ab32146408b5518f631f477a8bf6989718d43148e8d18ed2e0e7e289b28283009400b907520ae08ac0a080b296a32e0c5a58b51189512c625884fd1f2d3ef62398dc09ee73dcc12d4fb5820a00227d0c1bd0a813e761af8fe29d6b155c75a83412051229e27a8e6a8e43178473543a58aaa0e941db86e10cde199c2aa85490e4215121d2c6e10cde199c2aa85490a860e944534b3d8bc22cf27ccc0a3016211a2390c721114d2c865528b209f2336544984f81963a167c7208a590add3dd6417819d03461f3a7b9cfe104b93da64be8abb0aed3d661e68e469ea703f42414f4b89da19c24d9c9b3138926de05089b6965b145c0c784ea8973096c021825c896b12e425a876e893f127c25c8772826b110409a43db8a1613945968b0d07b63f627a3c08b09ee059a5b5c67f03720cd2256c1b917b612b456741d984ba076402149c7833e129c4e341bd814a02bc0de4a27944e0cca5b4cf4716d60fac1f48b6896d734d41f78b6a9e8f2db46a583ed1a6d3d0e16a870c948329040b442038406096a5fcc6310c6a2fe23a2cf2b0e893d06046840e9e6311c448d4f2b81fa03e43b74f1d8632015a5f6cbed17013c362f181088acf18442b34f058bc6022c12f4b5b96b6182a5b2cb651125040615d8100948329040b54e5785ce395a77ac4931bb13bae0688f7281db03b408a4edf88e2120a76dcd43199e16046ae4ed981f2067c1038b8a9ad703746b54d75883a0dda1eec4cf07b935ae26781309acb124c6044cdb9aea336c2bf8d6a986335946184ed58116178c1304ed38bc2117a763cec719513b2631e86549d8f16046594c458a9a3c22617c49318891e566b28c2e86cf06d41b3404980921e52754c63705d23b52751c3611fc52a9e2e28aa70b8a194431285729d3f156c0e985709d23223c7d048239046140c40d4e8b8c02181c6904dcb80da3e0226ac4d51b962382742c97f15bd39be7378b6d01822d8a737c0b901763422729cb7102b2321a712d063003238924bfc5b512fd324e64985231b41389610480b1070138860b1808106112d661d58e34847b08f45ac4e1f86820eac7294e1d872240526c0cd811b160e346ce4e0787de00c41c6833b02fa3e441ac4d6fa08a0442215c42b06f501ee20d83eb08a63b2403d44a38e6a128a68ac48f091a34526b2cd6f092612346b24d6f9ace123c6b74d85891e37625f9cc2317e6303a610c48b183d2d2632d863708f22d225f9c60518552d2623b80288bdf35743028d0a813b2fdc5f98c211692309c2f7816f0139108620e8421083636126fcc6031a111a9e01e820084db039c35342278a92062429f4043808608020e6c1cd04da089a5f8cbf102de05dc5fa4bf19dbe2fc26fbc0fd058537b621d83de9bb32b8451b8a0c933f01bc7a042e5831a0b9480f496992d20d544cf4dd3814202bc2354dcb8a06235a6b1cd63191614741954305860a01626b1c51f06552e6e4ba8b9a976f043c3f74bb59ac6326c6694b9b80122e6c5da8bb30c0a2eda6dacb9b0011367e6cf86031a3125e64bc83069b1f0c1c6954c8d854e3422616c48b091a30b263bc6290c661652606c08b0bc63f2a5fdc43b1d212fe64f7859c970b0b7420b4b4f9c6237e25a2c5c10dc12d066568d0b0426333a59fc5570ddd2cf62088df692230bf4786476d922203f43ba427381f209cc3b64b3b9f321d5407e877e96732ce4638860319192ce6303860118ed))))) (q (q (q (ReplayFast.packedGroup 6 0x27747a389a508d2113c2b0413b8e36279c7a1813b0c6a05844ee89e30796224a09dc1610e36226c49585cd0e7a0bac1768b5f045a04ec4e9858d134a0f3426c867f13c516362f188cd010e21da26cc71b113624ac5af89d305da04a40b0873d079a13644f184f9037236dc72f41618e36226c495898302c202bc09b900313ba374c22885f90ac3226c495871b026e0bbc108900313ba0bb431a8b2519d635b41638c3f0326297c6d184fd13a505864f381610b9a278c2c6856093c71c6c44d892b13ba39644e98b5f027e18d484f4561913624ac32e85cd0cfe13d459389e30832158473041618e36226c49585cd0e7a0f2c5b289e713a60f344d285dd02c2154c4ee471b85e61c6a449c89b1256173439e889313a640e44d288cd0bb912ce0cf84b291370bf438dcb250ced173644d901d11f116364f381b90cfe13d404590ab13c616345938fbb0b9a1c6c4fd50ab8a9e2c6447c500396d606e427a892702c93a166b09003185538e606a8e392056119a616c63b0aea198431b4bb39ce216dc59d4795985a1e5243dc8d303da21ea14dc5cf1d09087e2708d1a83d31a6c2128069016e28d451281a703d2087c14d82449733128424d87768a53067c294485397662e62145c853051542a6267850ea14f13440bd509581e611042a25035952626927e3cfc7109923d60fe8a87112f23d477c889691eb07c447a50278cba39fc02c80a5019e38f44f74fa7832a2aba79dc63d206939de115822d1fca058443b4e39837213d433d83a3159e03542198e771e7631c408d813f0192059a536c63d212912ce2598a6c8703155c2df863d205238e4058828907023e9a7bac2991ee93b960f88ee49ffb0a7c7fe4f7583da2592621c48b0926310a431c29f0532218a6cdc0cb141d34760fc81f70051338e671848d18093456028806908463a3a65dc5b5028122d665d816a907b20f445a81ed10c532ee0b380e31b4931c633e8334905f20bc7ba819f12b131be33382a71d9a3d5c12f4c6d8b7e3dba618c06b00e2104a4b9c08112e530660f68ea6982b0d5c2da8e609827084c5098d04982319fc31d8d9a88531acc36e84930852409c77b4133822e046400b813296a72d4c68e475b85320a7c3ad4b539a2a30642458c12968f2d4c6098c15168e3c4c6084321864232ea5a9c12116a530b66168c3096a731c45a98c6d1e2631ba3c9c7930f75217e14f885ea14b017402d80a31d593ca60588f289f43213c1c38f491f413b2e02e82dd019637aa0e1c1c3015a3b2a851cdd11e7a09624b6c01712d9414613e82ea9b773df4828805c984b01740678c249b37177c6dd4b93870e0e140528b928a6319a429881690306366a3f5c44d0fd542863038d56a13f13c43434f899f121daa84eccc90852334284dcbc3177a0e345df50998bda25d284ac5bf0ca5322e4f58e4296732ce46458c950c0a31d2849c499095a128a848c5c50ca542362f08f9ca117104401481f914b942262f0855b03ee15d2843c65b09de3c32842c84f1b2a0e141a384e4838b116c2ef8361140e0712841c5510bb142062d5907d8bda125283bc4fd0a4923ee47d8e350add41d627c836309a925de27b85df12ed141627b8504a0e725242094fc781fa1f9a7cac1f103de20fa360ce610d82175a7c9c4ff1fae293c33c484983e221225d9c0091b6a090c5d94f8783de07c43ab4e878cce0cda585c9fd081d105630d8b0b082925a674388f08ac315841ab89689d5317ac14e4df3819e105a348c691081d35a661b829c94fb022c27b8a9b14fa059a043c4f7010e3e1a66cc13b05e1117622e8e2a94ff3f1c1844407880e102438d88a694fb038c2374a759f7e11bc7e54a45819e38aa505c6231f250e860138f9485c324b41d082e093e335a42c08cd8909713fc6f9481586ae121a3ffc5a510951bfe02a8e951efa00f400c812b0076198c01f8a0b0e7e197411b8a7514fa196c00d86611f960f8c53f89f107da1bfc5228157102a08843ff4b9b820a2e6a740ce811d513dd61888f7484e705441394d6389f2358a3b6c1510ed941be0b580e312c10f6e14c824a82732f6c27a83db027141965238f5aa057028c81549a39346145a815d02b0669418e2e78adea0c30b541984bf9814a2a945fc505f8c0a343a03dc0bb00f5367e6cf85488ae315d41df8570a0bb18ec2b8862b0ce1251e4a3800c874b17041d2505b86ca0d744e850559efa0982829c5c10aa941460668260a09b19fc7a5504789da139a822c9eb09c61772821cf7d05ba103a7f3c06f00d6027c0548fe69afb35f473450419efa018412e4e17807e379c70b503b8f960f343db4925853e40ea48cc9250936246281fc5ab13b940ee14c8868a02b11cc23888189fa3127476f4d7d8df235f402a45838aa217a42c14c0d89ee3032240c5b30901023600c808c9f930d4c3d8479da02a1e725cccdb517313af62648fd092070be44814139827202ca70ec2eb061a0636175818d05e1082e058820a9b0317ac3ec4d7d88c2152247ec2fd05f223f26bdc0b11f91335e2be857b19ad35e632d8ebc9693006c013807116920f8247fc2fd05f223fa6bbcd791aee40ec6bf83931af535e66c08e1d1afa0e546bc503b87320e3c6c44fcd9f9a096a6d6c35306aa26823d0cdad0f413f6e2768fda9f8b14642a04f4b8cb63d2a3cccf750f311a1e34384e6989b) (q (ReplayFast.packedGroup 6 0x56400341038006028c04f823b048608fc64b8cc103ae012c825823081bb000c31986290c6a028c547823b047e3a0466040678836332a003c46f174d000e0678ccd000633240668cc30c0a181c66a806719a5000e0618b5d00c6032c63280cd1986000c667810b019e333405a8103198e001c1f383eb19960d0c760821f099e31440aa816f050a04c406b80dd1bf63002142c41d00a2148c3618011144a1b1c14a81aa800f033c666841d019631940618b5d0006333c08585050142243437a86f31d121b9c34b8ef1174e0a140038377091e1c64600428581862d740658c651de22e9c05a80a100f20ec40a88155099e05260a48c508207032c63280c316ba033c66680b507de00c448686f50de63a2434b8c3908fe01e46008ba702a2378a001c10b050a33240618b5d0fca331c0678ccd07de000a070c03b0205000e0658c65019e333420e8505016a02844db83cf0a36133c22986f31cda1b9c34b83b116663bc40018ccb174e138423780e118a22fc409843b1816a02847788079166615aa142c6c10216033c6668a91151e02941e983b10b16213a085c28502150f4e3038cd2850b33440678ccd0a421732085ccd1021633240618b5d0b9a018c02880cf199a107c28280b5014a0a1428886f108a60f9c1f583ef0b0e332a142c53d019e333420f8505019a330c1348265198a33042c286f50de63a243738697050a332c19f83eb183a28c41e9849318a2133c60082e70fc10a160678ccd016a028c3848a55192e0754529828504760b9c355807c8e130f9c1f787088b0b14140678ccd016a029454784530c0e0f9c1f58cd30b0a332a384ccc7068637b22fccded19a9161673e8ded189e16145a44587a07a331a085ccd10bf2042c66585870d811aae0aa8c508217033c666841f02161bcc37386970d561b060668cc28d57033c666826904ca331466080c316ba1aac70f8cc68d573c843fe84cf09a2054472b8c50821714140678ccd016a114c1f583e916ba331c0638cc304d6042a2fcc5f90d0f030c5ae4587819e3334302860719aa161c66945f9819e3334668841f0a0a02d4052806302663004026817f0d9a1aac37886bf08a60f9c1f783eb198e332c6e784cf0a1212342eec859199d17360658c648b1b2a84628410b8c0e33540858cd28a0b033c66680a50716141466783990726331c7628cc88adb0134600456b974e11bc6654505819e333405285050ada334c1cd856a8adb14141c5800b0a7b14f466a456b90b2331a2b0c159123e2bea29ec0cf199a03343028cc28a0b0e2c0678ccd19920e3455d8cc689b3033c66680a507ce0fac81e8cca88df05440aa8c5101c63bf2234cc5108af2a8460044059d3e36ca1f2ca1f143a19c2196c54f0d810c3631d8504861319f42e2870884bb193c6894239a11210442e2905883ff16542cc843f1e45073e31e84ca836f18f4328413d8bc23da2083c82f0f31039e17b8a84812b18ac57e85e1012a15bc1b08e7f00b2405c05181cf04b9025633185e1012a041c2b6825301cd041e317862b0c4618b42f08c2d06c23faa04ac62b15fa034c2f0810704be025450984d2820f3df42b686630bc2039e2ea841681a718ec04580e701a62a6c7a380e3020e1df46e18fbb12ee25840ff80ad015e27bc11c8c8a820f034c54d8f4701c6041c7618f04820f041c32f80d315363d1c071806d011618ec09e8d1d06be2c8c2028e8305d23ec4555413d81a62a6c7a380e300da039c76a81b71fca2964377835f005208b409e41b79daa09e40698f47020e197c073863b027e4114847410781a62a6c7a380e300da18940838ed514ba284c377413d9d9a0c22083c10701a62a6c7a380e300da022c68e835f1646101409e8fb1061104f60698a9b1e8e038c0368d1d1eba191c0458b23020e039c09b8e770d01041e3128afd0c52034c54d8f4701c601b4073808b1e0a390c0fb8d1d1d9a21dc59189eb20a20c22069c08b09ee178431d80d3027a009c012801b164621dc29e865d020d04f6069808b0bc218ec09e84570a7a2c5c44f413d811617846ed80d309ee30c409e8439016206c40738f29061a33b209ec1b70362178431d8a391af214dc1b18d1d1fbd034e0738e9d01a613dc045863b027a1a0446e8dc31f763a647f28025020f041c520413d81ce3a74069846f1eba04f2069c5dd01a611a209ec4f70ad60cb40738e9d027a0f92237c0e70b8a3eac7e18eea865b039c68e8eea827b039c74e822506c5039e04584f70ac2136419681f903ee15b42028edd085e11bc0da81af15d602cc721822b027a05a40738025020d039e27b808b0ac20cb40fc81f709b215b42028edd085e11bc0d78aeb1c8606d4059822b027a05a40dc8029181a039c343413d94fe2c8c09e446f865a2a6c50c8f46865b13dc0458ed5065a2a6c7a380e3011613dc2f08a7d14ea422409f908c865b178431d832d0c5a188c315862f025607fc616802308de05a226cc561011613dc2f084111eba422c26c8017158215dc82e89d1064e29f22b0c071013e02ac5ed846889b33d74845872b1536038c7a344698bba10141b0846a82c308b402b413b82c204ec17c896282c32a144f3413b91f204ec809883682771c6c2e6813b05422dac4ee889b125608ac72189a505de04fc4e9903913cd04ee38d889b125617342fa813b014202bc09b81af2006) (ReplayFast.packedGroup 6 0x10041d58a7282ab00145ae8039199e000c5d3800102aa07a4047415582ba33446678cc9091642740018ba702aa314406d800516ba00440a8847f198e10041458ccd04ea14743cf817b077e133c6698bfb200a165c3df415d80062e9c667800516ba07a469c81d682ab333c0028b5d02aa334421c84e11d2e040e0818cc682ab0a54666800516ba333c1e580110a3a0a44142815d18ca05d40aa80bf03521b1c0818cc7080209d417483de850b00145ae8ccf00060a145d34291800a2d746678003174e0544142ca2f03d31004076415580062e9c1a180ec800b00146328003174e056402f80e9850a333a002c005068a371c0028155198e10dc6678003174e333402f83ef02a2055c62880e9180207a47028cd083d302ec20f848d03d100160028ccf00062e9c1c582911992333c0018ba70022333402f815102ae31440748c0106822ac4668851d06710d060018ba70022146c19c8cd109c23d840128df48673123c06c841d02fe10a46b786fb0b5a1302074c18316de37bc6f480e91ea229aa174c6dd199610dc21d8cc919aa122c2f6842a80f3036c2c6405f85d200048248ccd00be0ba41a1807907ce00fc1b583bf19a618042fc4079999a332420e82e90672333c02f82750176000c5d3802d000201e434c869f1d121adc229890d0a3a126c6328cd106f622f43cf83bf19a6181c802827f198509d61c982751991017e19c82e900020d041c5805e86830ba40018ba7005a33346678ccb07d602ec03c869f0d6e106c0008453093636448248cc886731f94174cccd198e0ba41c6834085d3333466387fd0d321ac40088003174e00b417480ff06720d061188cc886731ff434c86db1d121a541f7806300a20cec0be83590d0607ae0f58a8885d3000c5d380d901b611a216dc3f705b107a60318003174e004400080d902fe2aa447382630d6a372c34b8ef118c9004e0b88003174e03640268159016e00b4034801100022bec2b086b51ce61ae428d86970d5e1b2c77880ff07ce0fb4663803f07720dac436833919a207a400942d9885e00041e18466852b000c5d38ccf052311fc663828b868600fc1dc8ef2850b000c0778ba6817b02f47bb423f8926115a118c0012092075c00083b300b9087e73f8b5c83af331c0d5cccf0207000c081415580024122033c3e70802019c229400f82e22b34247800f0d8d05261d5880e828f38c466341119c623332085c4a512d1003e36e86b306ee003c0884031881e0f445034011806233345008010820711fc5d340118022319408186f9174d040e667803102033334077ce3101db11fc66340c59efa2a840b440319efa00c203ec60119a900c60188cc70002111a018c001212e2d7403e8015002e00f401d8c97174e03146698563000a3c5c0188cc901cb0ecc070c47f199d00c61f78031002231941b9833b1c0e0d6480286d715861b746688ae109263bb460040c5800201741e383b5199e3c4c664401180020044600811d1cf62e9a03ec00100a90046550800100062e9c0918011199d00be00080119d6e1f946638c51174e054c6fd8cd1000a0e2c1e183b3199a427405f852101ba001e7be8b5c800b000402e40039cf60006343800519a2032c63280cf199a148420f8505016a018c00884530de61bc437b86970d52000c6448079000200bc2888c9700c2330c148807c8007001c5d380cb18ca000c050815102aa0522008c0cf199a0fbc26c8cc6800f033c666800519a2032c6328521083e141405a802d02b2037466384d9135201e2001c4cf000e0044628800316ba05542e640038006133c0088c51000e05440628c6502a62e9c07282da80231a1c001800702a203bc0508147019631940ac8ba700760402003c5cd01862d740678ccd000a334420f80030a0a02d42908175002233143448c0101ba331c07085090e021afc73986cf15f606a45d38121000e333a070c00519a20294249848d0bba332206ec3ef13521ff2008c00519a219cc5528cd4800b03740658c650006030c5ae800502aa05646288ba701de0382002c005198e033c66680c316ba037400180cb18ca087c3fe8695002203b434482e5079e30046b58c5081db033c66680c316ba001466387fd0d361aa40668cc301ba000c0658c65043e18cc31480b501422a3c5488cc5065e0c4c40381a701da043c60040dd800a331c00180cb18ca087c28280cf199a02d40a880dd18a203340618cc316ba3d6c01883ef0ffa38ac34d86a90c0a33541458cc5065e0c4c134872f035624bc2cd8523083a333c1d98cc881bb05440028cc70006032c632821f0c6618a40678ccd016a02845478a91019a030c6618b5d00620fbc3fe80dd0d361aa43028cd505163314189826903561124076856d0dd5001e1de8e68800b00143f28cce800b030c5ae80cd1986000c0658c65043e14140678ccd016a0284291810302a205540038c511996037480f841b00f60b641748001000a257466041038216030c5ae80030196319410f80cf199a1cb436786b70206075c1a083431992332c1f5890c8207033c666810b01963194001821f0e5a1b2434b852301862d740668cc3016a27b403c810307d60d0c665421f82e605c466286891801075e0618b5d000618a431a809f151e2a44017802d192e2e9c0728af08217032c63280030c6618a40508a8f152204840768c00800f))) (q (q (ReplayFast.packedGroup 6 0x3bdc4a08f8f19a23144662806d121e00be5238e2e802730040028ccb002633340178cc707da2d740018ba7001e319401c8df101c100be600811100270f9c0018ba701b200146658cc9067e01440078c6500d2004400083eb07d22d746638045151a2bb44dc815118a205dc00980c11986168c1278255199e330464b848f1bfa072c394401382ee000c5d380d91992003c63280051996004c35a8e731cda3454098826309a233440c48a430882335413582711986093c660401382ee000c5d38cc9001e319400888e7091e168c667400f801e004c03e400f80062e9c0078cc9005e0394663402f801e0eac664400f8716004c02f8b5d001e333429080bf02ea0014665801100020cfc0178cc7077a333c2458d750dc63a2435486f500ce1cb2017c00519960cfc0078013199a148405f842507d2114c37a802f1d1235d2009c0e90786004a031c40b0e1629ea009c01100062e9c0028ccb001e05d47188cc70026146c01a8b5d1e4e03a201ac3ed1201004e0748013000a332c0018ba7001e10940ba80690002118c23583e70862332402880631dc21a5c7788f2716b9004e0078001002600d40178731199100be0078003091608fc249802f199d00d61d783c31992122c66740139c62331c0018ba700260f0c0704013802630040018ba700f2004c6008035198617fc64b8099012e38c4663800f02ea00146658003174e00440008065198209bc13881cb198a3354321853b16621aa4036806b0a362d2c0d440658026300401a8cc304c638c466380051996000c5d3806f00ca335413b8cc503223cfc664847f199e3c9c5ae8f1107da334c7788a37127901960028ccb001e10940018ba701e62cc40c5851b18a2054c8534035800209a4132826b198a330466a806f0a75004e0028ccb1c62331c007801316ba39fc0018ba701b20014665842500220e2c1d781551991003e6688035000a332c00784231992106c0808ccc801f00d4668800f011a0194666408d828e036c66a8035199e003c1c5838f073a33240058cd2801f00d46678003174e03bc0018ba719a2036c66a8001011a331407f80ed017a09bc4cf818f18a2054c0c98c01006a333c0088ccd0a4611fc0078cc702923322076c035199e33440018ba700a233240a480ec8203333c0018ba717c203b207fc035199e000c5d380bf020102f666880db19aa11040468cc502e600d46678005199601a40018ba70022000477086cd0d2e1b1c07f8b5d00d600e405e815318a2063c059827f19860c4c0d6852300b233341dc80ec817b05cc0028ccb00d21b3436380110e4a02f4396851b1986333459883b9020503fe0b98003174e00440ac805f146a02f40d3823b19860c4415240db81b6331c07f8b5d1c62017a07fc0db198e00d46688001151e2a4407f838b00ca33342198707081204d207fc0db198e02346628277006a333c6688001151e2a440a48cc900a203fc66684330e0e10241dc81358e1614cc23240ff82e6001466580690022000405f85231e9e1c9435b806782a2019c51d40db806a06aa046c003174e00d466780ed1c6200d46678003174e03b4666800119a2017c5ae806b121e33543008cd3077e01f2032cccf07160e641c98cc7101e332201accd1006a019403ec05f043d019666880350002093202fc003174e056402f4063816e087a01ac3bd078608c41e38cc7199a3324669803518a2063c58e80010c0e1804661813519a900d658e80051996333405f8003174e00d419f842300a201a400080db02a6017c5ae86070c02018c6618cd5192e09fc4878c59198a1b5c0bc86831982071c127823280c7000430386011986335413f8eba800f2cb4287400580c62d740038c6500062e9c0ac805f14020012031c06319921a4c0024063800e319403183fd199a0f9c0018ba700fa331c00881d718a2019406d816f02a603fc0f4815d02f601c4000826301660654662826f04d2330c127808d046507a6001800703ae018c201816481ff0e3420e833b00a202fc01a86cd1d1e1c1435686d71d1203fc1ac81eb02f9075e0bd815d031e138428c415d80c60ff4666807d198e0e3420e800718ca02fc1f38003174e0044668815d02ea14840d4845302a61bd46288e89047e2b820bdc06307fa333403e8cc7071a10740038c65017e0f9c0018ba7002210e41eb8cd102ba05d429081a908a605440a986f118a210a47d68c0080c7001c632801100c6333405f81d7087205ea0ebc1d7000e00140018a2f03d214ac0b284e10a2507a651781d7000e000c3f1816509e20f820ebc00718ca018c66680bf002205ee66881750a4205740d48151145d0576002817b0d8e0574008807d198e1b2c7448cd1000e3194002800315c208fc214802f805e30020aec07d198e0e2c1c6861b1991018e16c8004800f001c0028003174e018c62881570173280402f406380c601f4663800500062e9c0088a29180203641408cd102fe0574376826303ae332484e8ef709261aec55486e50172242466183911e22334a0ebc3ad000905760028a2918020a046688003174e036403e8cc7002233340ae817b8d2633220aec38d083a055677b84930d761b94484407d800a000c5d3807d16ba055402f81590b4631920aac2db000901f60aa800514ee0eec1db8ccd19a610ec03e4155880240f2002c00516ba00e40aa81ab198e) (ReplayFast.packedGroup 6 0x8541098c74859b317462d821718c10a961aa8cf4852b3e6c2b4428d894e14920afc66f02bd0a162f589da84e738f402a417f8c7a21e20a9c78502a605fc27f8a9d0f1d054e145827310861e340a985c50529054e1458273051a210c3c684c3040e19ec14286390ca2188c0aa901d0e721d643c585e11cd610447698105041a054c5d8428d851609cc421878d051a0a563c5854d16320552146c28b098619ec2e282cf1bb909ce145867b0c720a3414a82a50bbe35e4137874104e63f443c242a58f1e09bc1428e630f150a5614a874102aa1e1c3c7826f050a09cc23985eb1ea618241cc8a62852b0a343c7826f050a398c3c580d30eb20a462f58494851b09bc3c182850f1e17ac2268608850b05543c7878508e2167c145828502fe19ec14683511c1e1264328863d05210a363c7878508e20a2c146826f10860a463c685511e110a363c285b50f160a2c2d4873b0f1a408c3c14285850a1e3a145cc350f210a162f58e5d0f090a0627985e3031109c604c8dde84df1e9c13782710eb909be140826f027a256c3d2428182aa3fec0db427583e20552138d01d02a909be61a87a884d70bf433b417b8b8a05ec4c842698c4a3a8a116c61f045905f633d817c81e3270c0784265957e1012131cf33214509564ff904283cb0ae40f2424f8aae31b2126c65d021108fe01d8d7c84730efc7f542318b5624a2116c62d1fc107962ae81e4843f16fc2aa41eba02240cc02e40998b7e0e047ae80991c65075e4e1904e838f07b416141b7918604bc3d141ab85f225620cbc29d032e30d447841978356071c47585e1036e19f40eb819703d618f4773804b011a19420f5c8ed032e071c47581ab03ae08e446781b70cfa391c10385ab041a0f344708fbb02aa041448b8bb083af065c0d581c711d6178420881d71dce23b410685e9040e16ac0f441d78356071c4758411036e0d8446085bd03ae23b410685e9040e07a62fa8cf683af19f431e87e50ca104f62df813c832f071c47585bf032d071e2db88f10b6a193446788d7036e06ac84388e102aa2e6423e41b7835a22ca0d5cc3511e23aa40d688b30cfa06dc31e81c70b3e194424c815511ae11c433b891b05fa06ac3f941cb8c7a16fc75a8572838f3aa424a8844836f23b44ad829c835b3aa477141ab810205fa0d4c35d1c05069e725860907d215920cbc95b11d906560fa8ea683173d7484541899cfe017455d8df282ff05fc452418783e20a7c10d417f922a3d143c4417d8cfa240a06ec395171d02ee05d80dc82ef1d0c3f441758f9a1ef442587b082ab05d40aa87790b6e1dfc0bb88430ef605e62f687fe82eb1dbc0aa817e82df0a7c805415582de055425a81790efd05560aa81870b8a05d40bb415582ee061c0be81550eae05e4421907d0ef505e60be817882ab18ec0c3867d0bc23d2c3ba847302aa1dc42938dc10539061e61a877e82df06240c3816f02f305e40aa87710ede11344794189830e05bc2e281771086130c3bd85ed1b52081c6918cee830f05bc0bec5bd0ede16ac0bb88430ef505be3bf85bb0c821dfa0aac16f0efe127c0aa864082df05dc0be876f02de05fe3bc8971090105be0bb817d0ede25c4279877302de1dec2f6837502fe062484281870c9e17d46c641898ee617cc3ba41878ede1dcc842877b06ea17b42fa8d4882ff1dcc0be876f02de1dec1ba85a90bda177c47d85f51b2505f64218b290ff21dea0bdc72b084d05e60b7877a82ef1dcc0b9877682eb0b3c368416f8ede1dcc0b7873b0ee105ce7548e5c82df16fc7ae85df0702377a0aec5bf036d05562dc85a70b621dbc3bd8faf0ef1054e27a84ed09e603f43a387490e96054c27a84c30e761d120a9c4f50cf6194431e85030293426433a414789221a3419a41358fea3d1440e41318e8a25d41ba8f82825b40ec3ec41118ab215d2081c9cd195d0406181833481ff40145da40659f0e0192078c11b05d502261308c77011208b401440ef8bd60cb2076c471090d03160a580c481d300fc6ff40c996763ed2031c1670082032403140e5832a2b52070c4e301e1036e31d8720818308ac18082ee817f081c00040bd89e63eda05cc97d1b7502662f0804b9dce377c0cb804b1e05025e773808d874e065a03ec1871ed901e62a885f1006501a65508e29059a139a033c3a91c69017e0f78840806f017c2db803680cb1d940f68778806f01942e7838b0b8e15e443181fd054e0efc1e283b505a2327c6818d091a0a00dc703817d06762d8c36f868f10ad01964318065054e0b4468740658b76017e153892503fa225c1688c9e808b2bdc6b44035986a2492019c2210bb100be3338a271d0d004e6b18c930655004621f84350791003e5f78d991892360c6d58c9516e636a408f817f0a3e00d2002c95b12a5000e051827f1f510006118800f18ca1244664800f18ca000460080030926123c6688ccf051a05447be80b916b9000e664800519960cfc2118c01002601141be80030af217d2001ccc9000a332c19f84231802004c022837d00061ad437383d50be23352001c005199633246008013008a30741c5833f0846000c5d380d900a201a400880011dee25047c78cd118a233140968c97006600bc1ea86e90d16072c5238cc0805f0004036890f000a00ba022c003174e03640028ccb067e108c00880010dbe1b8c37386b907aa)) (q (ReplayFast.packedGroup 6 0x31407d81de85d303ec03241df83fa077c5d18ba116ea13ec2468ba5087a0b341a38345000d0b3621e88550b861b62139c10503e713dc0f5c1051efa1be445a41df83da24b441d414785d2319a08bc67d061a0c241be40f7837e083a06ad01d0e7d014e07b8ffb01ee035433e863d0ca216fc02981470f7903de029810501ee035433e863d0ca2170c3cf85bf11b225c41aa8abb17a503de029836b0fdd03560ef811701aa079c544895b13790356029810506ba014c0f58f7d06f6045c1d6813301aa0c7c07b81f30fde232c46c82070b4a03e43f7800900ea21041318bb113fe0f141da83d283e70d740298f7d06f6045c09983ad01aa0c7c07b8739028f373440e40f7903e236c4c589bb01ee07c40048b75173e01d4163888304c62e5a06ac053022e0eb409980d5103e236c4dd80f703e207ca06ac37b022e0354465892311b103560298f7d022e0eb409980d501ee1ce440e40d583e60354131820717162ebc0908b76822f07ac33e85c50ca2189408b8f6f04e6046478d814684e707ac08b8aa706ca379c0f5867d0b8a194431281170bea3dbc1398053154e0d9408280551c62028c066820f059a347c091812103e60f5410c8b78822f014c0f581050b8a0dec0f383ef1132045c139872b07ce1fbc42083db11950f9e1f3881f13160f6c44143e787ce40743ef43e781ee0f9a139c27302a90fbe39581eb0cfa17143288053020a0ee62f0862502664104030806f066a2cf45238a9e86f707ac33e837b04d31714134865086f70dec0fe85e3007a3d94820437b9efa014c1ae837b07ee04141fe832907720fbc4dd89751b6a3b921fec053020a0dec1fb80d50266014c1f787bf12ea07ca1fbc8db10823ce446c437b86ba07ac7be837b00a6178c1d682610652249c4c883f7025e236c76c819687ef1fbc49b881c8773220c1dc8840875b05543df87390f790cb60aa81f10f61013e0278ea0846b0b6c10981f397122e8c0908b7483d707ac0aa8dc903d6014c7c141eb8f3e077c0f58207157601745c981330d7a028c065820f19be048c08f8bf483d7077c3cf8abb00ba39a435e80a3041e081c5d68baf07322ea20efc05311b61efc6e6881e81cb3c6c080406383722642029c0530cfa018c072817f11b50396031805301ca167c2e285c303d626ea072c0e500a619f432886230c7a1efc0ef89bb0b6a07ae0f88c371381077e7698fbb136a07cc4d640e580a619f407286510c7a407444140e580c6014c2cf85c50b8626ec44189811381018e03184f712dd017e06a805f11b103560f8832c80c719f41be81df09ea06e456783a31b3e3edc06a806308ce31c405180e483bf05e41d6835d0cfa18e46bc8e7f03d639a402d831f0a5e005c710417992de19bc05c40538af2014c3cf8179046a077c2e442358cfa18e432886231b8608d423184f503722f6c6cf8e38846b2aec5c98d7683bf05e402985e1017105e6029867d03be189c328817909ea3b2a0bcc1df0c5a19f402985790c4e19442e4830d0f3e05e41398463203a21fc3f58207097608d20efc05306ba05e413983f70f3e16bc2bc8639040e12dc07d837d17d22ebc32481de87ef014c734423599ce23bc0f5405382f208d402985c507dd014e7be8179046a19f4328862500a606d439584470ae60fbe84083b98e722202139d01d0ec1014e11a80531cf6249c0678c710746020471e40538cfa1944312823502f22a041dc80cd00a631c40408272877304cc38784470ae60ee407d83e78b560f565f48b8102422e5211ac57906ba19f431c8f7d02660f5432886231b860f9c54083eb07de0ca406680611d4a05ac0b1844700aa143c0af801b189a00442d585ed001d0046008823487df15e47be826318e21cac2fa85ab0bda33dc65f82131a490fae18f831d02d6058c5238a9487cf04cc2bc8f7d04c6054473d86f9124e029405a80cf1d360e8c4db8fbf1b4a0e2406b8ce50b562ce468f85ed0e4e31221f0c26120ca09621eac5791efa098c11d867d0b8a0f141da88f707aa39ec493903305e63c521eac17907461ce44ff8f7d040e0f4c07d87b10f9a113c66e847f19cd0f4e5d68009175637645d443d19efa1c3c13043b98f7a019454443b184c200f4551437799e23484109872b197905e60bc867d0ca218a410385790b5617b478a82f305fa228c17582ed16be084409b8cf71e6a2b3c26a8cf282f315e40bc81dd8422077447782eb18f63c520bcc2070af20ddc2e2817911b10dde0aa867d0b921e7c1be830d119611341bb83ad8cde25ba1bece95204d0dde22f84b708c6339a1aec35d06ed0dee106820f003236c2105c385070e009c105437786f60ddc6e4437b9d92236c33e8ec90caa189c1bb837b02aa0414087849709422df427c84ff0a062a840cb904711c90dee1bb84ad1516065a1bbc37706f60df425683ab82e6065a1bec35d1d9225d21bdc37706ba19f4764863912ea12b41bd88dd01f61f3c45b878c86f70d747648975095a0ddc07d87cf1f9e126c27f8d5115ca35621bbcec906ba236c07d87be868323bc1a0436b81f205521aecec90cfa0d661038f1500020bcc1a0cf3d06610cfe843850e8673043c5be432d83da2202195c29f0f2d0c4e43984a10ebd0ba60cc8baf023a302455089f485b72d1c6398c17023a2ee216cc7d516a21d3a166c2cd05b2318c10c8c6885b3) (ReplayFast.packedGroup 6 0x28c06589b71d36083c00987cf040e17b467b4117888e045a10dc1bf03e6014c099800f0cfa086c11b823f1b3a30f4246848f1b42362409a89b71fe108fe71880cf022d08de2d5901b0f9d08ce2d585b50fa9086e007801100a6406c0ef41bf83e605540298133001e004416e81bf0b8a077c105849b1876361c249852484173f3c39c844f0f6107ce00780111576016c4be86bd1e1e13ec1378019041a337c3ce86bd202232e41098d1883bf065c23881df13ae26643e780fb1029077e39c8f450f9906fe1da8f0e831f11d4622418989fe208a0a4c32117fe124c65b4135859a200a078c4f512dd02f61b4810504de02f424e8bd306aa3f2205ecf8d1ce101ce7a288c4801f003c35e800f0cfa3094433805d09da0f3c2a0406992ea081c0878c09180a300c5a18f13180d018e0828062801f19f405e866f01e20f4c02981331efa13d408284ed1086004400784f90a5a0f3c22380550036215468d8fd30306167c1d8828f0436041424b8155065a07c4738897a801f19f405e866f01e20f4c029835d02663df427a810509da210c00783b505ba1504194826106f6018c0348134801f19f405e866f01e20f4c02981331efa13d408284ed1086004403980ad014206cc107844700aa150400d83af145629840a4806302d239c44ba90990b4a003a0b4cbed042a2ebc2458ce2826b05540f885030f8d01ce33e80bd0cde03c41e9805302663df427a810510860044039845908c214e41d78055002e3d440318fdf026a0192084c11b05d901ce05e866f01e2014c1ae81331efa13d408284ed108600442a0831f065206ec6f38261088e24c400c8017003631341c4902f1ea202c459a8233021205a44298985023e01ca0b4c1050e7e25ec18983388213054c7fa8b9b0ecd03c605e84ed0e561c3c05080a508c23f1205ec169021219f405e854309f215242308d9f00a6082c42180111efa08fc387805505ba2a0400c8015002e194410686290306018c078813504ea0b6209ac189026a07c414e8c150fd903c62308e51031e396c078418989422bca0c1c26900c505a633e80bd0a92118470b81178e1e2a9a084c67d017a0ebc2a440bd8cfa02f470b872b154d02f602988430cfa082c08b810902d202f40aa81bb03721cac0c189310a6a018c0f88e710faa16ac5f641838cfa385c7be815500a6082c421801105ba29ac03181f1065a39c4526897a822f0424421867d022d05a633e823e817b19f442180bd0212045e166838908b229aa084c01b1bcd031610780b118ad02f67be884306ba02f4131867d03720ca4029820b0e56018c2fa810f018a25d484c8207181503165bc821316ed02f60dc867d00a6082c421806983fa00c4031cba112ea2a24738403180d2128419c401180a619f40088155006213cc6128b2909f2125a018c2731efa014c0318e29002205540cb84a70cfa02f40a780310142063c02a805d15e600640bf820d1c5a1fda018c063017a143c4fe89b70a2e13bc2238439006102f67be806309ee05a40b581830fc6032c2238b0a80d31cfc0f78e7080c702f4277805300d2196c0088155032e129c03180c5020a042414e85df06721cfc4e48e70818b0d747be80bd09de014c0088155032e129c031867d0c72237408b896f053a07cc0fe817f1e0e0ca46f385f5003208dc10689851cca0dda05ec053002205540cb84a7017a13dc062810f09aa310205ec10500a600440aa8197094e04cc05e84d502db2f9c620811d191d02f6029835d02aa065c2538329037e1cac6f384d51d5a0c82031c16d017a0d7417484f7020a014c008815500c6065c25390870bc619f47be80b904aa05fc13083291ec6426426a867482db018c19f40bd80c6421c008844500a605540cb84d50519018e84385e30cfa13cc0b681890179004633e801109e6018c843816d1e1a062632882dd06ba19f45358549044e146418f84390019018e33e8053002213cc10581df0312018c1dc88431652264422d84f9037609a41ea8d9510aa006c1ad8f4087ab04141a38ba087731af41dc437b820a2dfc1bd8b528773004433e84f310ce1522134c49700c9018e00884f300c625ba0c4c01102f713cc0bd85df0311082e2488e290a85077e0fe817b12f9004633e80110416077c13481fc83bf19f410583d50022077c02983b914dd0f562ef83d38b8a29c2105c01103be09cc029867d09f625f480883d307aa2e8c4ba874506ea081c65b820b19310f560f6873f1772084c7b88bae87a705741d683b98bee01944e3888e875b2e8c651837b85321cfa008c2730bc60ba412a8010829305245bf42558cfa3df4395897d00c20ec42e283b90ca1004617490870bc6077c139805306ba19f47be81330172097c1308dd1065203342238aa7002209541da85c306f639c41d68c4512e90dee029850f06f62dfc0f88b8284ab111c328863d04aa0fe47c842558a1e04cc7be840f03b6095424289b3068e0f5212acce512ea2dfa008c44304aa194431e8010875b11d43b6901486f7014c5d28ba3094212121a3cffb1ce10ba684385e30cfa3c3450580950ca20ba42f18f7d04722e12174c3a11efa27fc7e541df84e60d7433e863909ee237408b81df1536421c045832914823cdc76a41df822e13dc02980c50c7219f446e827303be0ba41a38ea702a50d1e08b867d00a609cc27b863911ba)))) (q (q (q (ReplayFast.packedGroup 6 0x13e389804e83031c4c216417f8e2606020bcc7131df503b622780ec82db0a1c13d832e82d3178404a894682cb35ec351414986aa2ab20a3c5c506c23f8c3128656826b07b41ed412da022097468b40d99ff6273a05dc9af156a090464f40b5868a0d342ce40519e1e01740658c87019a343c0678d55016a39fc5b88d4700a2107402d897d1cd22aec0158cb1178e34f472a8fe90486394c13780bb0526066a03ec04d00fa3a2c0308dc50cfe000426484a31f2e3af2043c0530d4d01f67be804d01b20a8c03e844700aa006400d803b010e19bc2f1816b186a2cec0648bc7173a2ef40968a9903e23f644d083ed1781021e7be80d90546015401d807d009a097c0438a01028e052409a8c870246356a0a4cbc7173a08546e88000828f013409c40879efa0364151805500760064223807d009a04b40438139986a022a096cbc7173a2ef40048bc31dd208542b185790002381c5df85910c022f22043cf7d01b20a8c02a844700fa04b40268139010e2eca09cc04d186a04e46588e5511a607c44d04139809a04d607d8a98825b3df4808897d01b33a1c130407d854601842238eb8809b19f47098e150c4a013403e83371e7a0a8c000813300c201547b7803b042a08cc62f8bfd023a2e7203ecf7d009a385433e80cb030a0d04395805d0da201f41918001042a1c5203ec0cb00aa1cac19883d104b201f43378a471d2501de03b90a11a2101de3008df8809b1c4c00780770b4634f4065867d030a30a40268e1504760d0439586f91efa0174500800119622f1c5638b71076635540e480d91a8e283419d8f1e80ef19f40c28c2904760c4419b8c87054605c47be805516e200ac01d8bc7023a01da095cd5f0afe3512080c0ad060604dc080816502ce324456e82ee822f17ac41c408b9b02022c3e98e5d0f8503b6753860904321832045c08b0eaa404c0aa408b8116045c3cd867f09ea06e4076812b1f760ffc3b581550fb2078c094813f05c6054a095c0ed01161edc09587d902aa04b409a8e470276414c59f826f0ed60d4c226829903da32845028cb4826b1f2c045812d022e1e6c3db87d9026a2c3427c8fbc826b0d4418d826e81db1f5c04587b706ae04d407a80ed0f8504d63ec87d70a9e04d40a981550f8611c430b4135822e1e6c27a81b902ca04a404587b70fb23afc83887ca811704ac08b879b02aa0524045876b026a1f5c02b8146826b045c3cd812b029206e433f863b061a177c6bc862b0f9615d41a88407026a3bfa045c1b909e619fc76a85e31b7a022c55e8a9b05423bd409c8a74829313cc09581170f3619fc0aa8b3b02d20a2c32e8c110fae05b418c8105029105b60b4828b0cba045c3cd8c1102aa1d547c48df682d32cec4968154829307c45044147832a054a09ac499074504ae52d8154822f2c043ec410d848e41fc2ed407591a61fec03a884c81e703ec0cb40bd88963f6423b90468173131c007407b943628443028a2080d33714000406383b2096a029ceef04c1010e014904b1ef100c615f82b5058607b442d4013942a285c338400f8cfa004c0bf90a5001d00460e98042801f004c33e817f12fa018c007867d002605fc7be805b00ba219c00b80a100223a940bc8e20802319f4009817f2022014c0998063001e13ec0ae8011017a01a401883ac80d3014c008867d002605fc31e815d017a017402d80170032219c80881331efa018c00784fb0c7204ac05c8259066a19bc1858af3136e2fe40b684e70311018e33e801302fe39a2009c35d00a6003c00984a102663df40a483291cea249c0318ea5028e143c0b682070961018e1ae8149019a015400d8053001e004c25081bf022e111c18e8b1d124e39d4030832902663df4008867d00d205b403d83af05ba280c0798063026a05a203dc67d06ba014c008800f1efa04cc00984a102920c740308e75124e033422381bf022e015400d806900560ca41c5810d076a36541c4902f095e074411d807b026b39c44ba85a110f901ee0048be31ec601ea086c67d06ba014c008800f1efa04cc00984a102920c740308e75124e033422381bf022e015400d8069065208da034c4f9026a2b9454b818300d22fac11d800916fa2f8c5e98bd9179609dc086414980a6003c00984a102663df4008867d029239ec02a84470e1e006400d820d03e604d457281df029e01a411a8bae83bf014c008800f002612840df8149022e07cc0ef850f09f239ec7be89671d4907ce0298011001e004c25081bf0292015400c820d0e1e0c8408b84ff03bd05261ae8053001e004c25081bf1efa19f405180a5019e032c4db8e9b041e0524105821b03e6014c0078013094204cc7be801107420dbc1c4823780d23d8c0ef421b8142028c81983eb01020c3a105cda51e6e07ce2e28d1e8293028c107800f00a626dc0528013094206fc099867d064207cc7df81051b4a0e240f5836320ea052433781f107a62e0a0f9c0530026128474d80cf03e627fc68f41f38146083c029800f002612844db8e9b0196033c0df81f3076a347a0f9caa700a6003c00984a1064204cc7be801102920b6c10981df18ce148467341bf82663df455d805b1cd201744be90110d7a219c7878019136e0b6c0b6820d0292084c6b28ce28027003c008821b002616ac7e74013837e0044007821b088a07cc0aa80530026045c10581de8027) (ReplayFast.packedGroup 6 0x222c40440b991162392046c82b1b9a23a203dc07b00d20234458819d1c6d02366e6807b80f620ac25f864480f702e403d882700d22024046838b00de20642558fa106ea350c2d4829f025901ee03480b91012023403d806f0cf6057441285b3030d02e6082808d00de19ec1c584b71cfe016c02e8867184a2bcc00b80a11ea1023603d80690932023405c819d05563fe205cc49900f640541528825017241ec40940b982f601ba046c069020a01ec07d808d0c9e0e2c43386bd1e1e2e5406e8b90811b0e2c5c681bd05be168c6ff8f0b213501ee03488b10fe206743b684b7024d01be037806900f62d5c7fd901d129e21840468005800a2542046ca5b049d01ee03488b109aa3b3a037c06900de30d44aa8fff139501be0348809160220a2034c069186a23a441580fd00d230d46e488e880d301bc034812f0f7101be238800f093201a47a28f530e9501a63f881551c16235200ac01b1c11004e2f0800f1dce023409e40038cd619b40f580690026000c33280150c7618e47dc84a3019601ec1e88037186a06e459d4069826601a400a80130cda18ec33286390cd60f141d78fed1dd22bfc51e903107c901a60378e310c7618e47c2897f00de2ba403980150cda18ec33286390cd62bd41f2838f00d22bfc6d68e7f082901be03980150c7618e403780b91f0a25fc57a8399161d01be0098073002a18ec31c8f851fda106457f8393161d005631d8639002a173c00a8639078e0b5456d40158026000c0d3801501a22c5200ac3c3002601bc00983b30029069e31c84cb0c7618e44bf8b1281a32b143018b1280df000c58d8acb0c0a2c3a009c1b7002501a62548a6480b31d340cb401380062ae402c80d1034e2b7c00983c300dd004e0d38adf00062ae456d8013042e01a453c41a78c720f1c2518ada81a301640688adf1642069c0058ad2834f2b5c03981a7071a2b420d3c66d0c7619ac01f836906da0d0c73f841281a3016431c8073034e2b4c1cb80d0834f016431c807301722b441ce80d1898a2b6a05cc63b0e05016631d805915ae02e403980d107360e54568870315a5034605c863b0c72418a05cc0590bce19b433280b915be0f1c534853e8173000c55c805900df181c56b40598c76187430c863900b20f141d78adf047a01641e28adf00062ae46e2821914f1016631d86390535007e1cc8072802b18ec30e86190c72164c7744003803e000c59780030c3a186400a806f2052006c6eb401580b2000c31d86391592172c57f8e7f0bfe28b400a4059800601cc31d86390172172c20c80cd202e39fc2ff805915ea006c1c28aff002a0e3c5008b12817301bc001861d0c3216547f680cd00b2006c712406f80063e1200fc0030c7618e44bf401580e619b431d866b161e0e3457a836912da2acc01f90728007000c00a806f003e01ac5198af880fb30d43e040138c7618e4085902d03e23d7c4df40038026000c03e8329017101f606889f28007004c001863914263c441da83c51efa01f40d3832921262b6a0d3c63905ae0b4c4fc8f8b15b501f631c8138802719b40098f7d1169004e082866d0cca18e4335807d05aa004a03ec63b0c722eca001c003036e08da001c0031d9a01f419481af017101f60018ecd019a069c03e81b78c720b52001c639019a18ec0db8897000602cc156821b05aa01f210dc639011619b431d861d0c321994335832915be3ba454c837f01f6166400982c5013506de31c808b019a19b431d86650cd6090400182ad036e0ca456f8a7915323cdc10d41b7819a090400180b30c72022c3368665048612646cf87348007187430c80b10542000c0db4243819a02cc387866d0c76199431c8a8715063ba4264837f212a3fb2120c0cd034d08f62cc8ee8846f16ec56f41a78c76187430c86391e36074415481a700063ba205cc66d0c76199431c866b020a02e210dcec301f6004a0dbc6210c7209f413c827f05d61f045928aee834f18ec31c88f4830717ac4f040b99766004a04cc0f9151501ce11b80730132086c13881b71ff61e7c05c818309da22fc281849704dd060e0c180b90132086c45581a711420bd4137418384360264126818311420adc13740b9843602e47fe89330f3e13fc33a85eb126908de11e8241046e08f64ad8f1505f224d211bc099046e086c31c867d1af208f414e88bf06fa370c7ac88ba847f15e41ac4237847a420441f41cb840e02fc3278bb0834f19747db4099834e0a740d380991f3e2a120d3c09916ae3fec0db86670cc219bc593901d10b9044e2a781a6813302642f081cb036d026604c8113203a21c20e5cffb02270a7404cc5eb04d608dc04c85ab00e71e7c039826e813308dc2cf821b0cde199c33085b5036e2c9c2ef8557048208fc0dc80990396044c82c8554847f020411f42418436003c24c879f0e8a3b7a11fc8a1203a214211bc237036e199c330866f164e17ac11e8495107d08f6097826e846f08dc2f18f95186d08de7fd81491cc1040e0818cb2846b41a40cb421b986a23243cf8f450115082e27a8de0817726bc05d823d16c507d6837816683e7122c61741df8f2a078c0ef8cda83db171464e41e383c6236c58887be83c70acc46d41df99ae27c20ecc1f515ed072631a886e837f0bcc170419b857e18542414195840e236a0c4c4f3012a036a0c2c97d157615d20c1c2fd1141)) (q (ReplayFast.packedGroup 6 0x6e409f802f02cd024e33f81b301c901d60a881af018e01d460882d503fa0c2c0828b9c80eb054405e8075017a0544063867f0192024c094815a819313e409c8497059102f60638dc881270a4c19880c9017a024c2a240c7818e052410d82dc83d33fec045414990ce031c3a980c702921cfc12082908293031c16e8241001e19fc0a489752132081c78a82f3066a0ccc79e864f03d1052611181e1018e0b7409e8e710ea6153c1208b1902921592111c67f0cba088c12bc867202240ac02e42238436031c16e402f837213d433f82d50e1a088c01740c781ea3e92017c33701ba031c12b802e823b308c08e8c8086c3354c2688c54839f132c0e78652821b3aa4086435f822622b4138435d8716114a039c38d00e50d6e1ca807286b30e4c0394355873e01ca1a9c39700e50d361cd8072868b0e44039434388a201ca1a0c38f00e50cfe1ba80728677133c23d4339899e0f8a002c4e700090cc62748004865f13ac002432d87ae00120a1c14300090ca6271800486471374002432187b2001218ec50b00090c6e28680048633137c0024145828a001209fc13f00090bde23b800485d311e400242cd89e20012149c4ed000906be32d8004820306bc08041ad8b6a159a0cec62f0339062e1a88efe82273aa40c5808b04d206b415f8a99022506b6754818b011609a454c85e316b5062e0c58ea904d20afc2f082c9052606b425e8004835b09a40d68b01052d0a4e1648e5d032d062e754824503160014114d0250591062e0c48297059a19dc33a82f709f20a4c7ed818b0b3e08a43054245832e09a481b82c8821b0ba413482991392043404582bf0bbe091424a908303ce167c370813a862f16cc03941f383e60c6418b8ab6863315ec62141f383e62adc2468d8c862f338c246857d1b150c561e48d7700e50c4e15d8cd8811730d40454075986a01d208bcc35022d00c661a8030819330d4064430f986a3f1a09dcc3502750c2e61a889685fb30d481a42f5986a21ea174cc3511090b8e61a903e85c330d448c42df986a1e8216ecc3516750b6e61a8b2485b330d43ed42d7986a3be2114cc3504510b4e61a9008859b30d439142c9986a237a162cc3512150afe61a88d2856f30d44c742b5986a250a155cc3513390aa661a8732854b30d440b42a3986a20c214dcc350fcd0a5e61a88b8852730d4454428d986a2252145cc3510d109fe61a871c84f730d442d4279986a204213acc35100909ce61a888684e330d4426426f986a1fea135cc351041015e61a80571c92022a134cc35127e0a7212fcc350bd6227212ecf01212a17ea088c5df06be044212ac3630009060e2f68182810f39fc2ff8086849f03f440e424d85320a7c4324047808e1c5a123cb031fcd06de0db80048487139400242418b7a01ca11ec35300e507d633081f5157a19747be8e451f3907d603086630cb6197c32e872b066a3df40fa42379efa3bd46d28a808437130c00741ed893a01ca045c08b03da20cc70589be83db07b47fe895e83db086c0f689d8843727947a182f3150907b64f29037137d07862f184f3024d076669d8d3509a2314a0ebc66f04c106fe457896b1b91018e61a894a8007000c03141b7800635e20d6c0032099069e0018bde833b000c62541878006229a0bcc00311b905a60018dc282bb000c578412d8006264a093c0031cd503be0018e8c81bf000c0f040dd800619c205cc0030c6d01a627780048067262c08787b2800b037c05c800501ba00cc077806902ba199c138406981ba01a426340ef81be02e44a780dd00e60d5405c80df01ba01cc2d98e6112a5037e06f806980d2037407840df8066003c26380dd8066037400784c301be03bc09788d481df037c0778e5d01be04bc0cb40ef9eaa13fc71140df8f8a1ee481b87c881bb02e44a280df017200cc06e806903da188c76988610172407445840dd806603bc261800f017222c442189510e720372077c03301de003c24c812711aa135443a8154824f03bc06e82b3024e21ac3dc4127824e3d143e241278066003c24c867d1d62049c45b8152824f000c758847100d23c747fb87ac81df02e44a280df929a13fc05c899a81bb02e4019894f1356003c26187c7138a3ac447140b9817206b206cc5a900e502e605c80d900660c4426182cf0da20f14019867b00d213d46f2853e81b303c403440b985660be44ef80b914ce0b2418a83171d9e403c13385010a3e037c0bc40b985f2069418b4033986a23a406c8003017201a401989d50bd6178432e80dd114e272c72e89b081bb255458089d48067000c49089d511d202e42f080690066265c75381e702de25542f580ed139613d473581b9037e05a205cc88d203a23a2019c0b9139e00cc1b080730b7a000c03480b9139e034c2ef80dd0cba0204453895513aa17ac14b888c81bb22344ea80dd124100ce4ea85eb00d202e44e78fe501a62234077854b0c6615642ad81d700662482077c0030172273c2ef856f0b3e27542f5806901a62234077865d0102229c14b895481df248403480b9139e034c44689d501bb3dd447440b98b6a01a405c888d03b223a2068c1af1f6502e607789d4811b1134039406980d21d2c3b6807b9b920552037c35500e501a661a806901a201bc80988b080df034403d807300de02344218dcd01710346046807b00e601bc421882700d2) (ReplayFast.packedGroup 6 0xc601a803101a2010406381c6806300c401a80c7006e407413d403798320a3445b8272806b00d403e8279052e0b640e38ae705160304162403580fa00d41af901304d2039c13a403584d217ac060803500fa02443058241006e015c13582a51cba3ebc0e282e280af030401b80350c1a182c120859f0122029c15482b71cba3acc71b82fb0342015a01bc0c1006d029e060807d038a109c0f38df7014d0326705813881230244064807d058a09e4060828b026a0a5a064c07d02de09e4573829680af19d4283817f0de20d72010c057004101f603e8269160209a42f5802100ae0ad40df84bd0cee04fc800815080fb01f433b85eb04d1029e0cb826f0346029a05ac271049609ba059c2e10335027e25c81d318ed023e28181e28117012408b80e481130304045830302860bbc0448251014202bc08481130c6607a47b782390ddd022604580c106064184060808b028602840578109057202b410483030c6618a431a801d0cce19a4130832f06f21bbc08083210111022e060808b05420c04115810b04b5022e04f80b501b20a4c060867f024e042c047808b065e090c173831d04b2290c077408b818219740f080490796022c51782588117030432e829301b609a4045821d1495023e04f80b50182197414980db0192078402486270c62023c79280e11faa3dfc178408f8182027c09380b501b2042c149808f154a243c19882e71efa0962047c1270216197414980db019219fc0f0808f016606ec077c2d5066d023e318862705260124052831d06620b9c12c808f003208242ce859506fe173a06cc0c10cba0a4c06d80c90cfe049c5758251063a0bac48e854504ba1164218842f0b9e2b8c12140b58182197414980db0192078431a86290c6602d457581a7063a090c7928fd50b3902d631486350182197414980db0192049c0f0804901de042c17280d9065e3c9405a410b85aa1e02080c08b04d20f2c7928fd50b3a0b6c72540d9865e2934002408380d209840448083028a0ba4059832d065d027e0898269009217ac04f81e90bc21b845a2859f01b21822072c2a31cba09aa06cc34301a7404c151409f84d2012409d80d30116027c2f0859f01b2109c75c83651f9a0874833409f8bc209a42f5860b051e096c10e809e81a704ec2a88b1881830124089901316ae09e2055c343032d02a65b68c5502ae2f0a011c023057238340ea818d1d55027e09d80a904d102465808268808f03f413a402f804209a402b8041005e04a409f9071015500be010866f0092011c0178091054e00d4040820b00ae027c13482d110de327c31982bb05720bd4720857320a6340c2cf8cfb027500be02480210102015c04f81b9018200bc7ad40c1809202040638041027e071c75482288157407415f4063848202343074021804209a432e80490102061c58084db00c502a616d9082814f065c164810b1fad024604880d0813f02840d881371c9d0246048805700921792048c65d030e030203ac2c308fe0a5202bc6670092015a038ce3302210106024804105162d5c1384041808203441d18499009204e403a847d04e50106134804904fe034427a867f0202111402083011b6e09048364041888a0124068867f03720cd4147825f0c19008609f865d059a0104038809f014e02a405580210292061c28a40418092010431886330c4a04b2020c0d101a6197416680dd0082052419785370c6a059c17682f101863e9a020c0d101a619740c382cd01ba012407280050e6e14dc0b3804102360bc403f904b01460c84048411b9e9a386c1908aaf20ad039606880d3059a012431a82f705e21b5480383df045e058470d8a570116059c1a4857481a719740c382cd015e0c740e4800481a3012404040c1806e012608981e90092030413480d30bd6044c2f080e5079a175c6df86110c2608746dc82bd0252079c1778ed7040501fe12482ee8093030401082690cba04fc1668049164e1a0418d831d0a6e01040b3807f016608ac18982f105de010c31a862913d20a1c19783cb016a391c09d40c18cba08dc0d4813f059a01245938fef018210e4197863505ee0ba41768d1d00860c9c192808507c103060248237059a04fc06083671fde02cc084811b044a034431a863305760ae4177804104a60cbc4a486ee835308dc854823701a606a431489c3036607dc11181e520b60bcc1698678844709a409d8f59055613f417e41f781a608dc0d985e11c0618fa0d9c26905be0a4411e8222835306a411b826901a63d6415584fd1fe506a611b826901a6178409d822d03ee07e40d982df0352170419c8283079a0a6c1698d96853717047018557163a3e0482d83131c7607fa0d9c23701a609a42f081b31c060d44148c3f105070aac81b82b6836708dc0698463036508b609d823701a617845a2846305be06ca111c553055506ce16a8f6b099a35420adc3611a950126166813f0292095400280710c620d2c0244151932a022c2ec85510276176c1e5854b027e0b340a8832f0c6a0bdc17489c302b601262f080431a3a01242ba415b827e18d417882ed0506270c31380810daa11b418e8a570bf60e94116415182920f2c2ed4149827e0b341984127835e0a4c09340e5a04a0ada064c08b019204ec39c81128193022c09d830b1511024e0f68ede80eb024c03a80c90536407413740c98526))) (q (q (ReplayFast.packedGroup 6 0x15647538153138629644e8831f0d8900be0178021001a002404c80fb018e03f40078499062201643a387111ce216d40c0402f80420034004809901f6031c007849902ea0034004809901f6031c2da802f0f5e19343e8402f8042002404c80fb03e23a9c0a9800d01ea003c24c802f0f5613fc54e87b4805f0d5c37e844f027e0b3481083f480270034004809901f6031c03280090026306401740138ec61d7c009802f8102054a009c00901da17ac3b4400d80420134004809901f6003c327800d0cfa004c017830d00cb0354004402f8042031c004867d00ca3a9c0a98179068d004e04c800901f603f40178347004200bc0098753179e1d442d58582809700840258021012e003a026c089009a01cc4ba80c7017e022402680f700f101ce010809508e2003c24c848280372aec500805d00b62ef45e180a5003601cc1c18bbe812b0084044867d047e078a044c0211f820134004800f093219f404481f10132031c04a80fd1f2620b204ccdc900110226010808911a20134082897d173902260108fc111a20134004800f0932031c04480fd105a206c0378e0e811300847e0804d001202247fd8095849e0022044c02111a20d0c0078499203101e60b6820e809b008404481b9001e131c04481b9001201e404e8021011206e402688d100f2025404c84f9001219f405685030f9e0b3409f8923000a1f343139090813301e404481b90012026404ec12f0f75026601080890372234400480ad15261f3a04ac021011206e433e817900121ebc056898680f30084468804d0cfa02240dc81790332003c24c896709f213fc27e81e302920f2c7238b8713190136010804d0112003c0da8eae809b008470a8009009a078c0978ff502a50136010804d011206e4004809501323d1445b876300f21f4204cc099001102560108e15011206e40048095013302b40a9409580123d1445b87ce811f03fc04740338bfa0f7407f8b6900660272044c021012a2c2433e8333066e09f478d8088812b008405a804c8113074483c4071804219f40db400980420a740048071043640dc0cb40098042002446580710436065c14e808903c6024e2f4823081130084044835100e20024465835711b20a7410d8e03043e17840f3884105320f6c3f7808112ca228a044c02100e2003c1e18021001e01c41de8021001e01c40aa821b032e0024465844f0126022424c85290fde35fc2da88d91c06087c2f08973053a02044208cff0442228a049c02109320eec1e083fa811300840f185ab00e2086c0cb80091196113c007819503ba33a41db8ce080e32aec010800f0112193c0388105098e031c0498bd51e1e28045e6835b17a1024e010800f011201c408284c7018e00843278f0f1402024c5ee834d17ad024e1a2807317c902260108071020a003c26380c715762ef47878a01177e01cc5e140718042003c07884c68013002427b896f0042086c0cb817300420024184802f053a23644e48840805f008433e81f502d10026010800f001200bc0aa8105011201c42e284271e660a7404987ef03c603e42d581ca8127008410d819701261fdc2f48e5c812700840aa800f09323cc2038c02102aa086c03881968113008401781550436065c0048faf00e3236404c87f4805f00840448009012a00bc2ef8ddf00e20e02017c8d9108e090414c8093005e183a04ac0890012025446c82810755025609e8020811300840078499018202cc04a81891e1a065c0448068816700840608009001e126446c80b30502065a059c4ff016503060608021001e131c0aa80091c1605ec3fa40c183c642044204009804203040aa81050436065c00784990012032407c8a17035a3cc44208f0d096601a2064c02111a2086c0cb87ef11221fda004c0210436065c0aa85b500121fbc23880c909f23862064c133004205543f7810f001e193c10d819709fe311a004c0210b6a003c3278105043612640cf80f9172a3df409983b30786053c0d6848900122f745f28bed1bb1030618b806f1cc20a7205ec3dd02b502d6010800f0cfa3c4419b40b38686149200ac50309fa206a006c021016a05343118e130cc61984082800f0166130c31583c3077a3df42b78417017a1a140068a231c7e399c2fb86fe801b00840d7867d001a0cd400a8338817b1a9470089ee816b198c7be8e951bce22d2059c65d004219f412b40ad8042043c159800f093219f407d8125149e0b2a055c0210c7a194c33386a10aae3b9c1d3859904ca3e8a053cc2b1ac212346ae409180023b6c768848d184101f6281807c8117123c0f14089868641da03ec4fd0f75018e2d2890480af023c7674049837e255c0c78958808f008400781c116aa041c38f88891e2a2a4c28e89028083065c7fd882c806f00c445e4035a152354a018c0ad1c4d0086018803700420434138402f818e02aa010c031006e09c414c8021057e00d40178062806b00c401082bf006e0b242388271053200d405a80412102079c16b80c70276121c031835120a5008601882c90042032413740418062091201bc113006300c402480570082011c01b404180ae00c406982690082015c04582b3163a17ac33a80fd09fa0b040f380888083407402b80410519015e05e8034809300c416e892c808300c41878a8b04e500c601880fb027100c601a8031046e012401bc92d0165) (ReplayFast.packedGroup 6 0x4bc09d8013029a053c000826702a226dc09c8d4f006e10e40a28517040a064c61541518bea35820a7c14f00620a246b0414f811a083a0a6c013006a002c046804d025e181409d414980620a1c6974145990a31fc01884390d46145c63c819317ee083c16380008277341c6868439136e2b9401b81390d46145c0098c6b1a2234040c98277040a303a097c04d0016023401a80d98916078c445802e80a3013401a848b01b101360058d05009a01440094095819e39e2028c051011b021405a40519f3228ac6a483c50c06351a026cd050016181c3028d471a9202142fa400b806a0514231801306aa0d64028800b1b3601340978d050a46023414f8094801700d40a2846300260d540288359003e34cc681800b0c0a04ea0a2ce7f006a2aec0a6814506b205244638012829b186c34841499cfe0d641a08353002634f469d8d03019e1754245846b024210bc0eb8546828b00d468281ed01b30a7c01740898916048201ac089013202d403886670cd200d406c85ef169e004a06cc089016a021404c807101ab043406685ff1cfe045a01ac035019a035201ac089016a1624000809900e2199c04281091a1600d41098cac811303646ac89b7006204e4044814509ad051e03e8182828b26dc0188fef13fa30cc0c9820f20d503660a285f509f2036413e8888828b05142fa81490422342c0928dc504b231dc01c81470159052668580011682085c01e8d5b028f1f7426b41458bea202a07ecc27190a351424780fc828313e428182930152150a09ec33f1a8504ee6ae801f1a7d04762918c8482370bcc08e811b05d6084407f41398062294209bcd490ce634a2053cd31014e03c209ac0ad023a03c406d849b1aba350c2bd8d5a825b024c096413190ce1502097cc8306b231f2096c1df01b603c40f98ce480c719a40f540098012018a024c009009104a6004817680ff002403f41278012091a092c0090499048e00488fc820f00240834021828e0082090c00910bd047e0048b04823b05f4010411b801206aa08cc00913ed045e0048c6e8227002443141118012070a086c0091e51042e0048ecc82133cec0104101801214c207ec0090f2503e6765802081ef29b401040f580123f9a079c0091af503c600488fe81df00243a140ed80120502074c5d10041039e004891081cb00244bc40e18012241206dc009120d03660048f2e81ab00247bd40d3801220f2068c0091ae103260048d72818f002470840c180120fca05ec659004102d635080208167130c01040ad9bba0082054c67b004102763238020813318f401040978012203204ac0091275024e004830681130024156408780120702042c5c30041020600482a680fb171401040798ca60082039c657004101c632a802080db192c0104065801232ea02ec16902d6037404282ae807f008450780a3007e0c1410785bf2019013650780a51d89012e00482ce808b00240b2402f801206fa015c00905f20ac2013c15501f22eda00bc2930a7d004e01080270026005c655802b0b8617140aa81f1005d00ae6aa8009002e32ac10c82151a12369c00040178042004c01585c30d420ecc6e280210026170c05583a11e6e18f400b806d15b21664318815c805700ac0f38021002635542e28045005d00ae004801715423ccc00082171a123b3402540178042004c0138155009a00ac00b85c5005e07c46558e0d0d4d00be004802706561f5468485ed1ae2355a00bc017005600bc6aa804d05e208440008217042a34247968caa805f355458e8027002618cc0178b3d046500ae01080130c7a210c2e18653005619a402e8635000a00c4726819c80bb008431e80130b86194c33488430056013417682f100ba18c46e881fe80bb001419784390d45005e004804d0576005c17683f300a9013600480270b1e363a01ac08703f9004e0098d51006a01746a040359726008401a80130c7a1954334896e806b00840048013004e055401a8c81009a18f479d86550cf605040f8897d195501360098d51004e0554026810517863d9c3a6405d86822aec69b404d8012004c0138fa11a8204140988bc2806b002401080131aa207040de867b0caa18f41c38d41068203a469b4013898e009c009402b804e01f401a4027805632040138d510242048c611814b1785009e02680271efa00ac3f2805d023a2f0c01d8da51f7e041402a80e31eb6029422e89b7017a095202ec009004e3df40158c8102962a845e18163015203cc0d28176809b00ac0264027804200ac01384c3009b39a402d805d1786005c0508115023900ae010800901961be424888670e5601545e18c231956006408f8d5109860f1c5248d550412085400040279aa2009c5e1814b1846048437c8c80804f048c08f8c810922308a009c009004219ec0aa802b1786009c32a86590c7a013468480130b8a0cac0f88cab1efa1cac01e8aa31bd501360048ecd1e7a0464025c9f71a5500be004875b191900ae08284f503d5009e01084c30026404468440138a360a6473f886700b601745b68c81002e00ac050815913da04540b88c22801f009c7ee400d8012412c70e40098012026406380fd01f60034009802f0bc2012c00780590e8e1d440498752801f0084009802f0bc201c4004809901f603d40078499031600842f0800f009a193c20880090aee15bc0f381f90c66)) (q (ReplayFast.packedGroup 6 0x22001c011000e111400185ed024a183a004c0350022001c0398629001600241b9848b001e00040068433008a27f409c89a303260052006c00d0022000c09581251a19003e00580350012122c2478011041e36bc0188c26801301cc31480ad0cce0044001800f024a005c107820d11de03146918b1f00623a7c09b8d670012351a00bc00f0002005c10b8d46802f00440ed8006801f0034008800f000d002e0068011000e000c0f181211a1e002c007c1db1a09002e00680110afe15ec0008d231a2100160068005001500360018080800b001c05e80050a5a03e2002c00301020044002800d001e0cfc092400f80060482006c13b1a1500160018007010200447a4800502423412002c00700223d246a28d43015201c4313848d0282140c60f853915420012003c003000e026405a808500e202040a24007800e000c0068081001500360038003001a2c1c7198899007a3cac014400d800e000c040800d1a162d040908125018a04f2006c013000e00341ac801f001e34cc4278130801f02f40038067182600fc000400d995a0d6400f8ca91c6a329a003c007017a01f400b800d001d005e00181fd0102017c0908c9e801b02a427c8503002d001e009800d0006020401a800700fa00840568073006e013433386250ae20f2c06c8dc5000217d407f81251a1a02346884007801a001c007c00303fa02040078113193e3b3c069400f800602045498125193e07bc424400d80060204062800d071238cc1da8f16801b10fc21e80f3001a01f405680730cce18945ac856e801b00d400181fd0206034c74882f90a3a34ba003c00303fa00d4040851d1d2232a40448c9e800701ac008800f0006042c08680d1019a04647ab8f7d000e003400a82eb0c520ae40388073022e01f4353400d9efa000c066806b021a047c0088835076a076c056800d022d0056000801501e2036c3fc8090802b306c5b08d29011634b2003cf7d00060334086810b1eae046400880d1001e000411d814b1542124408a8163169a009400e80e7071233f463c8b6117762d9c04b80b7005a2c0434e4003802a02a428d806b000e0f1400983bf076a01f4001823b1efa39bc0eb82590a92089c29f80cb133e00e4011849101a9008e009806b001e000401588bd08422da41ae80230de100ae0078001002208ac06d802b01c207c4763403981e63e9a011c2ff009d00567be806b000e01f401c83b5006e0f2c0118035078a004c1df800303ae010c0a58aa1018e058c1978b4d2152010400a811c808700dc1e58b69009a00442fa803517e6123c4c48ffb119500e60358007077e0f14001803903ae026a01cc06b000e178c0118035078a004c1df83b500fa000c07a800f0002004401c804309a60144023822b00a601a403a81970092222c02b40758a3a126c76881e280d319742f18069000a103406e81430642020a029d0a9008a01a420687e30642415a023c0350126011a028c0110be9011e097814e808700e4011806b000e0f141df83b500fa000c0a58043013a18943118aa10bc603d400880dd080601a41a790a903b217d48548aa1006a011c0c880c2808f42a401a80e50185010e2f1801100e2197c3348c77081a037c22180430abe02e2021c03501d61a2408a819300fd008e001862700e2199c82a40078006003c78b400380d600440078003015a01cc05e86670cd2189c3148625008e076c71880cf03f6075402980431c860dc422a8023000e17d404981350486023c697402383aa0bac01180450485011e0088003015a37540068b59017a00d403986290cce00f4035800f126204cc7be872b1d3603044db81df00a603fc096811b122608040f1905b094e03f2021c0bd009a00d40398629015a199c008800f1ee617d407f81e30916010c17882eb127204fa021c1350cf1003605e803500e618940568667007a079c00883150ade07ec2fa83a11e6e075442a8389016202bc079800d022a029c0c180751d51000e01e806b002201f41da83c5077e049c1d08f370402075402386670cbe19a4054809d000600d4028840d11ee09b419d83290646010c2fa809300ff030c4d340518026003c008823b006e0cec2fa80951a2234fc02883e91ac2027c018831900fd011e01e804700a903566968d2916ce349c6c28c1a818711fc5e2409f8126048c59b409b8bc6105a023c06b077e00f403e820103aa3cdc1d08127078a0ed4008823b0146028405280c301963a6c060800d022a2a8c51f85490a2e011a035c01100d6002c05480bd00e2172431285e1030901ae06a85ff202e01c405686250dde1722008c099016a021403880d50299003e04d8dd1013e003c04c810900e2004463b400f8136027c6e8806b041a23bc79980c51a4636bc00c8c77001e02b40a7812f1aba32b40a38d2c829f35246548d29028f3aa40f880e100fa39fa097c12f1d52053c65281f1028e39fa0a7c5ed01b504be698812f1855027e085810d1655026e6e882630132042403886670136027a0a6c099016a021403881458152002a09dc3590682004c7188d02825f123c078408d811a00d405680730cd2189c003843d193604ba04ac0010016023401a8095075201342c0812f83c6126c1424095812a181467c8d030ba60734369833c812b0fa43028d02806f04bc01b8ae51f32280c04a8d4c806f00d4005808d009a) (ReplayFast.packedGroup 4 0x2581330006001426380050002001c04c808500f23df40318100800f00040028f7d000e040400480611c120444066810d0216020474a81631eae057c02e4009800e000c50080131efa00040028009078e3c6400d8f07046a03ec3ce400980120064106803d1e2d00260018a010026001402d8055078e0ecc05180a1014a083c28b85fd01fe078c742807720bd001e0018a0100263df43f28001000a39a401d86f9078e0ecc02a8da510023efc05180a5136e035c0718255041a3d6c522803280030014003800900fa021c08280ab00022f1c5c685ab020d001e005800d000a000c043810500022e3408380ed0b4a0f1c5e34001810e25d402c8207000223bc107800718f203240a4400d800a000c006806d020a003c73885b51ff6009c614400f810e2f1c0328b8c801b026403c808500170014004c4c700050016005807b000a04140058b7b0012043c17c802e8013002c0018009016602a40e78005020a2eec0608eae8017000c00480b30152073c2cf80f7000a39c47fd802700de1f940744009800600140048975016602fc73f82111b8a2cbc05d82590e7d00260018005020a02cc00d400785f203bc1b58128800b13d400180b312dd000e00280bd000e167c22280030c1100160028007078a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28537 : (runProg 6 (evenMask 217) (s28537,get4 s28537 0) p28537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h42 h46 h54 h56 h63 h64 h68 h76 h84 h90 h91 h94 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s28537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4971,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z6100,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,(R Z7217 u28 28),Z1957,Z1957⟩,(R u56 Z2884 56)⟩,⟨⟨Z288,(R Z5279 u107 107),Z288,Z288⟩,⟨(R u71 Z1167 71),Z6384,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R u42 Z2157 42) u46 46) u58 58) u170 170),(R Z7448 u28 28),(R (R (R (R u42 Z2157 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2157 42) u46 46) u58 58) u170 170)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5513,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1581,Z6648,Z1581,Z1581⟩,⟨(R u63 Z2409 63),(R Z7688 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3753⟩,⟨⟨(R u7 Z725 7),(R Z5698 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7051,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2632,Z7813,Z2632,Z2632⟩,(R Z4813 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5027 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z6166,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z7251 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z320 71),(R Z5328 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,Z6444,Z1210,Z1210⟩,⟨(R u42 Z2246 42),Z7514,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3382⟩,⟨⟨Z553,Z5564,Z553,Z553⟩,⟨Z1639,Z6885,Z1639,Z1639⟩,⟨Z2463,Z7729,Z2463,Z2463⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z772,Z5741,Z772,Z772⟩,⟨(R (R Z1843 u4 4) u164 164),Z7088,(R (R Z1843 u4 4) u164 164),(R (R Z1843 u4 4) u164 164)⟩,⟨(R u56 Z2667 56),Z7846,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5199 u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z6232,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z7287,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u7 Z344 7),(R Z5356 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6512,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2267,(R Z7568 u28 28),Z2267,Z2267⟩,Z3445⟩,⟨⟨Z637,(R Z5604 u117 117),Z637,Z637⟩,⟨(R u65 Z1689 65),Z6903,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2502,(R Z7749 u28 28),Z2502,Z2502⟩,(R Z4737 u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z5807 u107 107) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1861,(R Z7131 u28 28),Z1861,Z1861⟩,Z2695,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨Z194,Z5239,Z194,Z194⟩,⟨(R Z1128 u94 94),Z6304,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2074,Z7409,Z2074,Z2074⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z415 65),(R Z5390 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6568 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2336,Z7610,Z2336,Z2336⟩,Z3645⟩,⟨⟨Z689,(R Z5643 u117 117),Z689,Z689⟩,⟨Z1750,Z6978,Z1750,Z1750⟩,⟨Z2560,(R Z7767 u28 28),Z2560,Z2560⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z5853 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u117 117),Z7159,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z2816 126),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4983,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6114,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1963,Z7223,Z1963,Z1963⟩,(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z292,Z5285,Z292,Z292⟩,⟨(R u71 Z1174 71),Z6400,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R u42 Z2162 42) u46 46) u58 58) u170 170),Z7475,(R (R (R (R u42 Z2162 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2162 42) u46 46) u58 58) u170 170)⟩,Z3320⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5517 u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6668,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2423,(R Z7692 u28 28),Z2423,Z2423⟩,Z3823⟩,⟨⟨(R u71 Z740 71),(R Z5719 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7068,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2646,Z7825,Z2646,Z2646⟩,(R Z4819 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5032 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1049,Z6180,Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R Z7255 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z325 71),(R Z5338 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6460,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2250,(R Z7524 u28 28),Z2250,Z2250⟩,Z3388⟩,⟨⟨Z599,(R Z5577 u117 117),Z599,Z599⟩,⟨Z1649,Z6889,Z1649,Z1649⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7734 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4393⟩,⟨⟨Z780,(R Z5789 u107 107),Z780,Z780⟩,⟨Z1847,Z7099,Z1847,Z1847⟩,⟨(R u56 Z2672 56),Z7851,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5203 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6248,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u56 Z2038 56),Z7292,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3106⟩,⟨⟨(R u71 Z364 71),(R Z5361 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z6524,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7590 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3470⟩,⟨⟨Z647,(R (R Z5621 u107 107) u117 117),Z647,Z647⟩,⟨(R u65 Z1701 65),(R Z6907 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2506,(R Z7753 u28 28),Z2506,Z2506⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5819 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1865,(R Z7136 u28 28),Z1865,Z1865⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5245,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z6324,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u120 120),Z7421,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z424 65),(R Z5395 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,Z6584,Z1490,Z1490⟩,⟨Z2345,Z7625,Z2345,Z2345⟩,Z3665⟩,⟨⟨(R Z703 u94 94),Z5658,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1759 u106 106),(R Z6993 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7780,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z869,Z6032,Z869,Z869⟩,⟨Z1925,Z7168,Z1925,Z1925⟩,(R u56 Z2826 56),(R Z4939 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4989,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z969 u67 67) u91 91),Z6126,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1973,Z7240,Z1973,Z1973⟩,(R u57 Z2945 57)⟩,⟨⟨Z296,Z5293,Z296,Z296⟩,⟨Z1184,(R Z6412 u28 28),Z1184,Z1184⟩,⟨Z2200,Z7484,Z2200,Z2200⟩,Z3324⟩,⟨⟨Z515,(R Z5538 u117 117),Z515,Z515⟩,⟨Z1606,Z6688,Z1606,Z1606⟩,⟨(R Z2449 u107 107),(R Z7696 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z3973 u76 76)⟩,⟨⟨(R u71 Z748 71),Z5725,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,Z7077,Z1821,Z1821⟩,⟨Z2658,Z7831,Z2658,Z2658⟩,(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5040,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z6196 u28 28),Z1070,Z1070⟩,⟨(R u71 Z2010 71),Z7262,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z332 71),(R Z5344 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z6476,Z1235,Z1235⟩,⟨(R u42 Z2254 42),(R Z7529 u28 28),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3415⟩,⟨⟨Z621,(R Z5589 u107 107),Z621,Z621⟩,⟨(R Z1654 u94 94),Z6893,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2487,(R Z7740 u28 28),Z2487,Z2487⟩,Z4524⟩,⟨⟨Z788,(R Z5794 u107 107),Z788,Z788⟩,⟨Z1852,Z7105,Z1852,Z1852⟩,(R u56 Z2677 56),(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5223,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,Z6264,Z1106,Z1106⟩,⟨(R u56 Z2047 56),(R Z7322 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3118⟩,⟨⟨(R u71 Z368 71),(R (R Z5369 u90 90) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6538 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2310,(R Z7594 u28 28),Z2310,Z2310⟩,Z3519⟩,⟨⟨Z652,Z5627,Z652,Z652⟩,⟨Z1712,Z6933,Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z7759 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u1 Z830 1),(R Z5828 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,Z7147,Z1888,Z1888⟩,Z2731,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5254 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z6348,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7439,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u65 Z431 65),(R Z5401 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u94 94),Z6600,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2384 126),Z7629,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3689⟩,⟨⟨(R u7 Z710 7),(R Z5675 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u106 106),(R Z6999 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,Z7792,Z2608,Z2608⟩,(R (R Z4788 u76 76) u90 90)⟩,⟨⟨(R u20 Z879 20),Z6048,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7175,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u63 Z2836 63),(R Z4944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5021 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z983 20),Z6136,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1977,Z7245,Z1977,Z1977⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z312 7),(R Z5303 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6428,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2242,Z7497,Z2242,Z2242⟩,Z3375⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z5557 u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6708,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7723,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4221⟩,⟨⟨Z758,Z5733,Z758,Z758⟩,⟨Z1829,Z7083,Z1829,Z1829⟩,⟨Z2663,Z7842,Z2663,Z2663⟩,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5052 u117 117),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1075 u117 117),Z6216,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2018 71),Z7279,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z337 7),(R Z5350 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z6494 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2258 42),Z7557,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3427⟩,⟨⟨Z629,Z5600,Z629,Z629⟩,⟨Z1659,Z6897,Z1659,Z1659⟩,⟨Z2495,(R Z7744 u28 28),Z2495,Z2495⟩,Z4665⟩,⟨⟨Z800,(R Z5800 u107 107),Z800,Z800⟩,⟨(R u68 Z1857 68),Z7124,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u56 Z2683 56),(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z5231 u117 117),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1123 u94 94),Z6288,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2061,Z7392,Z2061,Z2061⟩,Z3123⟩,⟨⟨(R u1 Z389 1),(R (R Z5384 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z6552 u28 28),Z1447,Z1447⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7603,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨Z663,Z5633,Z663,Z663⟩,⟨Z1735,(R Z6949 u28 28),Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z7763 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4770 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5841,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z7154,Z1902,Z1902⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨Z269,Z5263,Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z6362 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z7444 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u42 Z453 42),(R Z5410 u90 90),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6632,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2401,(R Z7633 u28 28),Z2401,Z2401⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R Z5689 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z7042,Z1788,Z1788⟩,⟨Z2613,Z7799,Z2613,Z2613⟩,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z909,(R Z6062 u28 28),Z909,Z909⟩,⟨Z1952,Z7203,Z1952,Z1952⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4948 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4975 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z6104,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1959,Z7219,Z1959,Z1959⟩,(R u56 Z2885 56)⟩,⟨⟨Z289,(R Z5280 u107 107),Z289,Z289⟩,⟨(R u71 Z1169 71),Z6386,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R u42 Z2159 42) u46 46) u58 58) u170 170),(R Z7449 u28 28),(R (R (R (R u42 Z2159 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2159 42) u46 46) u58 58) u170 170)⟩,Z3317⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5514,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1582,Z6652,Z1582,Z1582⟩,⟨(R u63 Z2413 63),(R Z7689 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3754⟩,⟨⟨(R u71 Z733 71),Z5700,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u67 67),Z7055,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2635 u59 59) u179 179),Z7817,(R (R Z2635 u59 59) u179 179),(R (R Z2635 u59 59) u179 179)⟩,(R Z4815 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5029,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z6168,Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z7252 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z5331 u90 90) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z6448,Z1222,Z1222⟩,⟨Z2247,Z7518,Z2247,Z2247⟩,Z3384⟩,⟨⟨Z559,(R Z5568 u117 117),Z559,Z559⟩,⟨Z1640,Z6886,Z1640,Z1640⟩,⟨Z2472,Z7731,Z2472,Z2472⟩,(R Z4308 u90 90)⟩,⟨⟨Z774,(R Z5743 u117 117),Z774,Z774⟩,⟨(R (R Z1844 u4 4) u164 164),Z7091,(R (R Z1844 u4 4) u164 164),(R (R Z1844 u4 4) u164 164)⟩,⟨Z2668,Z7847,Z2668,Z2668⟩,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5200 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z6236,Z1088,Z1088⟩,⟨Z2024,Z7288,Z2024,Z2024⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5357 u90 90),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6516,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2285,(R Z7578 u28 28),Z2285,Z2285⟩,Z3446⟩,⟨⟨Z641,Z5606,Z641,Z641⟩,⟨(R u65 Z1692 65),Z6904,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2503,(R Z7750 u28 28),Z2503,Z2503⟩,(R Z4738 u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R Z5812 u107 107) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u68 Z1862 68),(R Z7132 u28 28),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2700,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5241,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z6308,Z1129,Z1129⟩,⟨(R Z2077 u120 120),Z7412,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z418 65),(R Z5391 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6572,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2339,Z7614,Z2339,Z2339⟩,Z3647⟩,⟨⟨(R Z699 u94 94),Z5645,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1751,(R Z6982 u28 28),Z1751,Z1751⟩,⟨Z2576,(R Z7768 u28 28),Z2576,Z2576⟩,(R Z4777 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5855,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u117 117),Z7163,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z2818 126),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4985,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z6116,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1966,Z7226,Z1966,Z1966⟩,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z293,(R Z5288 u117 117),Z293,Z293⟩,⟨(R u71 Z1175 71),Z6404,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z7481,Z2194,Z2194⟩,Z3321⟩,⟨⟨Z493,Z5519,Z493,Z493⟩,⟨(R Z1603 u127 127),Z6672,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2429,(R Z7693 u28 28),Z2429,Z2429⟩,Z3854⟩,⟨⟨(R u71 Z742 71),(R Z5720 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z7069,Z1818,Z1818⟩,⟨Z2647,Z7828,Z2647,Z2647⟩,(R Z4820 u76 76)⟩⟩,⟨⟨⟨Z35,Z5034,Z35,Z35⟩,⟨Z1051,Z6184,Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R Z7256 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z326 71),(R Z5340 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),Z6464,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2251,(R Z7526 u28 28),Z2251,Z2251⟩,Z3390⟩,⟨⟨Z609,Z5579,Z609,Z609⟩,⟨Z1651,Z6890,Z1651,Z1651⟩,⟨Z2481,(R Z7736 u28 28),Z2481,Z2481⟩,(R Z4405 u117 117)⟩,⟨⟨Z782,(R Z5790 u107 107),Z782,Z782⟩,⟨(R u68 Z1848 68),Z7100,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7852,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,(R (R Z4850 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5204 u90 90) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6252,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2041,Z7294,Z2041,Z2041⟩,Z3114⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5364 u90 90) u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z6526,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z7591 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3471⟩,⟨⟨Z649,(R Z5623 u107 107),Z649,Z649⟩,⟨(R u65 Z1703 65),Z6919,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z7754 u28 28),Z2507,Z2507⟩,(R Z4743 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5821,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z7141,Z1871,Z1871⟩,(R Z2716 u84 84),(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5247,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z6328,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u120 120),(R Z7434 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z427 65),(R Z5397 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u94 94),Z6592,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2346,Z7626,Z2346,Z2346⟩,Z3666⟩,⟨⟨(R Z704 u94 94),(R Z5659 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1760 u106 106),(R Z6995 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2589,Z7781,Z2589,Z2589⟩,(R Z4782 u76 76)⟩,⟨⟨Z873,Z6036,Z873,Z873⟩,⟨Z1928,Z7169,Z1928,Z1928⟩,(R u63 (R u56 Z2827 56) 63),(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5004,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z971 20),Z6128,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1974,Z7241,Z1974,Z1974⟩,(R u57 Z2946 57)⟩,⟨⟨Z297,(R Z5294 u117 117),Z297,Z297⟩,⟨(R u56 (R u20 Z1189 20) 56),Z6416,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2207,Z7486,Z2207,Z2207⟩,Z3328⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z5551 u107 107),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1614,Z6694,Z1614,Z1614⟩,⟨(R (R Z2450 u107 107) u127 127),Z7714,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u71 Z749 71),Z5727,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1823,Z7078,Z1823,Z1823⟩,⟨Z2660,Z7832,Z2660,Z2660⟩,(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5045,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),Z6200,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2012 71),Z7270,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5345 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6480,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u42 Z2255 42),(R Z7530 u28 28),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3422⟩,⟨⟨Z623,Z5591,Z623,Z623⟩,⟨(R Z1655 u94 94),Z6894,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2488,(R Z7741 u28 28),Z2488,Z2488⟩,Z4545⟩,⟨⟨Z794,(R Z5796 u107 107),Z794,Z794⟩,⟨(R u68 Z1853 68),Z7107,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u56 Z2678 56),(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u68 Z180 68),Z5224,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1108,Z6272,Z1108,Z1108⟩,⟨Z2052,(R Z7354 u28 28),Z2052,Z2052⟩,Z3119⟩,⟨⟨(R u71 Z369 71),(R Z5371 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6542 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2313,(R Z7595 u28 28),Z2313,Z2313⟩,Z3524⟩,⟨⟨Z653,(R Z5628 u117 117),Z653,Z653⟩,⟨(R u42 Z1723 42),Z6935,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u57 Z2524 57),(R Z7760 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),Z5830,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z7148,Z1893,Z1893⟩,Z2735,(R Z4887 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5259 u107 107),Z247,Z247⟩,⟨(R u7 Z1146 7),Z6352,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7440,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u63 Z3231 63)⟩,⟨⟨Z436,(R (R Z5404 u90 90) u117 117),Z436,Z436⟩,⟨Z1553,Z6608,Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z7630,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3690⟩,⟨⟨(R u7 Z713 7),(R (R Z5676 u107 107) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z7036,Z1765,Z1765⟩,⟨Z2610,Z7793,Z2610,Z2610⟩,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z881,Z6052,Z881,Z881⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7178 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u63 Z2839 63),(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5022 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u148 148),Z6150,(R (R (R u20 (R Z996 u4 4) 20) u28 28) u148 148),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u148 148)⟩,⟨(R u7 Z1981 7),(R Z7248 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z316 7),Z5305,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,Z6432,Z1196,Z1196⟩,⟨(R u42 Z2243 42),(R Z7502 u28 28),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3376⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z5559,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6710,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2454,Z7726,Z2454,Z2454⟩,Z4224⟩,⟨⟨Z765,(R Z5734 u117 117),Z765,Z765⟩,⟨Z1830,Z7084,Z1830,Z1830⟩,⟨Z2664,Z7843,Z2664,Z2664⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5194 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,Z6224,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z7283,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z338 7),(R Z5352 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z6500,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2260,Z7561,Z2260,Z2260⟩,Z3430⟩,⟨⟨Z631,Z5601,Z631,Z631⟩,⟨(R u1 Z1663 1),Z6898,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R Z7745 u28 28),Z2498,Z2498⟩,Z4667⟩,⟨⟨Z804,(R Z5802 u107 107),Z804,Z804⟩,⟨Z1858,(R Z7128 u28 28),Z1858,Z1858⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z5233,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z6292,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2067,Z7398,Z2067,Z2067⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5385 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1459,(R Z6554 u28 28),Z1459,Z1459⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7604,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3635⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5634 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1739,Z6955,Z1739,Z1739⟩,⟨(R u121 Z2542 121),(R Z7764 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4771 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5843 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,Z7155,Z1908,Z1908⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4921 u90 90)⟩⟩,⟨⟨⟨Z270,Z5266,Z270,Z270⟩,⟨(R u71 Z1161 71),Z6368,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7445 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u42 Z456 42),(R (R Z5413 u90 90) u117 117),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u63 Z1562 63),Z6636,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2402,Z7639,Z2402,Z2402⟩,Z3725⟩,⟨⟨(R u7 Z720 7),Z5691,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,(R Z7043 u28 28),Z1790,Z1790⟩,⟨Z2619,Z7801,Z2619,Z2619⟩,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6068,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,Z7204,Z1953,Z1953⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4950 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4977,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 (R u20 Z919 20) 27),Z6108,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1960,Z7220,Z1960,Z1960⟩,(R u56 Z2888 56)⟩,⟨⟨Z290,(R (R Z5281 u107 107) u117 117),Z290,Z290⟩,⟨(R u71 Z1171 71),Z6392,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u42 Z2160 42) u58 58) u170 170),(R Z7450 u28 28),(R (R (R u42 Z2160 42) u58 58) u170 170),(R (R (R u42 Z2160 42) u58 58) u170 170)⟩,Z3318⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z5515,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1600 u91 91),Z6656,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u63 Z2415 63),(R Z7690 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3756⟩,⟨⟨(R u71 Z736 71),(R Z5717 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7058 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2644,Z7822,Z2644,Z2644⟩,(R (R Z4817 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5030,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z6172,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z7253 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z322 71),(R Z5333 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),Z6452,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2248,(R Z7522 u28 28),Z2248,Z2248⟩,Z3385⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5570,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1641,Z6887,Z1641,Z1641⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7732,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4380⟩,⟨⟨Z777,Z5745,Z777,Z777⟩,⟨Z1845,Z7092,Z1845,Z1845⟩,⟨(R u20 Z2670 20),Z7849,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4844 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5201 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6240,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2030,Z7289,Z2030,Z2030⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z362 71),(R Z5358 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u27 Z1353 27),Z6518,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7588 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3449⟩,⟨⟨Z644,(R Z5617 u107 107),Z644,Z644⟩,⟨(R u65 Z1698 65),Z6905,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,(R Z7751 u28 28),Z2504,Z2504⟩,(R Z4739 u76 76)⟩,⟨⟨(R Z810 u76 76),Z5817,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u68 Z1863 68),(R Z7134 u28 28),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2706,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5242,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6310 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2078,(R Z7413 u28 28),Z2078,Z2078⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z421 65),(R Z5392 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,Z6576,Z1485,Z1485⟩,⟨Z2342,Z7615,Z2342,Z2342⟩,Z3651⟩,⟨⟨(R Z701 u94 94),(R Z5648 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1754,Z6988,Z1754,Z1754⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7778,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4778 u76 76)⟩,⟨⟨Z859,(R Z5858 u117 117),Z859,Z859⟩,⟨(R Z1923 u117 117),Z7165,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z2821 u117 117) u120 120),(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4986,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6120,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1971,Z7227,Z1971,Z1971⟩,(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z294,Z5290,Z294,Z294⟩,⟨Z1177,Z6408,Z1177,Z1177⟩,⟨Z2196,Z7482,Z2196,Z2196⟩,Z3322⟩,⟨⟨Z500,Z5534,Z500,Z500⟩,⟨(R (R Z1604 u91 91) u127 127),Z6680,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2431,(R Z7694 u28 28),Z2431,Z2431⟩,Z3866⟩,⟨⟨(R u71 Z745 71),(R (R Z5721 u107 107) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R Z7072 u28 28),Z1819,Z1819⟩,⟨Z2648,Z7829,Z2648,Z2648⟩,(R Z4821 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,Z6188,Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z7258,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z330 71),(R Z5341 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6468,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2252,(R Z7527 u28 28),Z2252,Z2252⟩,Z3412⟩,⟨⟨Z615,(R Z5582 u117 117),Z615,Z615⟩,⟨Z1652,(R Z6891 u28 28),Z1652,Z1652⟩,⟨Z2482,(R Z7737 u28 28),Z2482,Z2482⟩,(R Z4408 u117 117)⟩,⟨⟨Z783,(R Z5791 u107 107),Z783,Z783⟩,⟨Z1849,Z7102,Z1849,Z1849⟩,(R u20 Z2675 20),(R Z4851 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z6256 u28 28),Z1103,Z1103⟩,⟨(R u56 Z2042 56),(R Z7297 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3115⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5365 u90 90),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z6532,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7592 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3472⟩,⟨⟨Z650,Z5625,Z650,Z650⟩,⟨(R u65 Z1704 65),(R Z6922 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z7756 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4744 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5824 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z7145,Z1879,Z1879⟩,(R (R Z2717 u84 84) u120 120),(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5249 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z6332,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u120 120),Z7436,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z428 65),(R Z5398 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u94 94),Z6596,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2377 126),Z7627,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3668⟩,⟨⟨Z705,Z5661,Z705,Z705⟩,⟨(R Z1762 u106 106),(R Z6996 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z7790,Z2602,Z2602⟩,(R (R Z4785 u76 76) u90 90)⟩,⟨⟨(R u20 Z875 20),Z6040,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1931,Z7170,Z1931,Z1931⟩,(R u63 (R u56 Z2830 56) 63),(R Z4941 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5008 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z974 20),(R Z6130 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1975,Z7243,Z1975,Z1975⟩,(R u57 Z2947 57)⟩,⟨⟨Z298,Z5296,Z298,Z298⟩,⟨(R u56 Z1191 56),Z6420,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2210 u59 59) u171 171),Z7488,(R (R Z2210 u59 59) u171 171),(R (R Z2210 u59 59) u171 171)⟩,Z3372⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5552 u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6698,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2451 u127 127),Z7715,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4105 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5728 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1824,Z7080,Z1824,Z1824⟩,⟨Z2661,Z7839,Z2661,Z2661⟩,(R Z4831 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5047 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1073 u117 117),Z6208,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2013 71),Z7276,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z334,(R Z5346 u90 90),Z334,Z334⟩,⟨(R u57 Z1242 57),Z6484,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2256 42),Z7541,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3424⟩,⟨⟨Z625,(R Z5594 u117 117),Z625,Z625⟩,⟨(R Z1656 u94 94),Z6895,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2489,(R Z7742 u28 28),Z2489,Z2489⟩,(R Z4595 u107 107)⟩,⟨⟨Z798,(R Z5797 u107 107),Z798,Z798⟩,⟨(R u68 Z1854 68),Z7113,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u56 (R u20 Z2679 20) 56),(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z5227,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1114,Z6276,Z1114,Z1114⟩,⟨Z2057,(R Z7357 u28 28),Z2057,Z2057⟩,Z3120⟩,⟨⟨(R u71 Z370 71),(R (R Z5382 u90 90) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6548 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7596 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨Z654,Z5630,Z654,Z654⟩,⟨(R u42 Z1726 42),(R Z6936 u28 28),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u57 Z2525 57),(R Z7761 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5833 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z7150,Z1894,Z1894⟩,Z2738,(R Z4889 u76 76)⟩⟩,⟨⟨⟨Z267,Z5260,Z267,Z267⟩,⟨(R u7 Z1148 7),Z6356,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z7442,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z440,(R Z5406 u90 90),Z440,Z440⟩,⟨(R u27 Z1554 27),Z6622,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 Z2390 126),Z7631,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R Z5678 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,Z7039,Z1773,Z1773⟩,⟨Z2611,Z7796,Z2611,Z2611⟩,(R (R Z4791 u76 76) u90 90)⟩,⟨⟨Z882,Z6056,Z882,Z882⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7189,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5023 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z6162,Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z7249 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z317 7),(R Z5308 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1197 56),Z6436,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u42 Z2244 42),Z7508,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3378⟩,⟨⟨Z547,Z5561,Z547,Z547⟩,⟨Z1637,Z6712,Z1637,Z1637⟩,⟨Z2459,Z7727,Z2459,Z2459⟩,Z4248⟩,⟨⟨Z770,Z5736,Z770,Z770⟩,⟨Z1832,(R Z7085 u28 28),Z1832,Z1832⟩,⟨Z2665,Z7844,Z2665,Z2665⟩,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5195 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1077,Z6226,Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z7285,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5354 u90 90) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6504,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2261,Z7563,Z2261,Z2261⟩,Z3441⟩,⟨⟨Z632,Z5602,Z632,Z632⟩,⟨(R u1 Z1666 1),Z6899,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2500,(R Z7746 u28 28),Z2500,Z2500⟩,Z4704⟩,⟨⟨(R Z805 u76 76),(R (R Z5803 u107 107) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u68 Z1859 68),(R Z7129 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u56 (R u20 Z2685 20) 56),(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z5235,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z6296,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2069,Z7400,Z2069,Z2069⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z6560 u28 28),Z1461,Z1461⟩,⟨Z2332,Z7607,Z2332,Z2332⟩,Z3642⟩,⟨⟨Z680,(R Z5639 u117 117),Z680,Z680⟩,⟨Z1741,(R Z6961 u28 28),Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z7765 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4772 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5845,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z7156,Z1919,Z1919⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4926⟩⟩,⟨⟨⟨Z271,(R Z5277 u107 107),Z271,Z271⟩,⟨(R u71 Z1163 71),Z6372,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u42 Z2145 42),(R Z7446 u28 28),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u42 Z459 42),Z5510,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6644,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u63 Z2404 63),(R Z7643 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3732⟩,⟨⟨(R u7 Z722 7),Z5693,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z7049,Z1791,Z1791⟩,⟨Z2620,Z7808,Z2620,Z2620⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6080,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R Z7205 u28 28),Z1954,Z1954⟩,(R (R Z2876 u120 120) u127 127),Z4966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4982 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 (R u20 Z926 20) 27),Z6112,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1962,Z7222,Z1962,Z1962⟩,(R u56 Z2897 56)⟩,⟨⟨Z291,(R Z5283 u107 107),Z291,Z291⟩,⟨(R u71 Z1172 71),Z6394,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170),(R Z7451 u28 28),(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170)⟩,Z3319⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z5516,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6664,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u63 Z2418 63),(R Z7691 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3757⟩,⟨⟨(R u71 Z739 71),(R Z5718 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7064,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2645,Z7823,Z2645,Z2645⟩,(R Z4818 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5031,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,Z6176,Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z7254 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z5336 u90 90) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6456 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2249,(R Z7523 u28 28),Z2249,Z2249⟩,Z3386⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u140 140),(R Z5573 u117 117),(R (R (R Z572 u4 4) u28 28) u140 140),(R (R (R Z572 u4 4) u28 28) u140 140)⟩,⟨Z1642,Z6888,Z1642,Z1642⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7733 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4392⟩,⟨⟨Z779,(R Z5748 u117 117),Z779,Z779⟩,⟨Z1846,(R Z7097 u28 28),Z1846,Z1846⟩,⟨(R u56 Z2671 56),Z7850,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5202 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6244,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2031,Z7290,Z2031,Z2031⟩,Z3102⟩,⟨⟨(R u71 Z363 71),(R (R Z5359 u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u27 Z1358 27),Z6520,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z7589 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3469⟩,⟨⟨Z646,(R Z5620 u107 107),Z646,Z646⟩,⟨(R u65 Z1700 65),Z6906,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2505,(R Z7752 u28 28),Z2505,Z2505⟩,(R Z4740 u76 76)⟩,⟨⟨Z811,Z5818,Z811,Z811⟩,⟨(R u68 Z1864 68),(R Z7135 u28 28),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z2714 u84 84) u120 120),(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z6316,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u120 120),Z7419,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5393 u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z6580,Z1487,Z1487⟩,⟨Z2344,Z7623,Z2344,Z2344⟩,Z3663⟩,⟨⟨(R Z702 u94 94),Z5655,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,(R Z6992 u28 28),Z1757,Z1757⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7779,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4779 u76 76)⟩,⟨⟨Z864,(R Z5864 u117 117),Z864,Z864⟩,⟨Z1924,Z7167,Z1924,Z1924⟩,Z2825,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4987 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6124,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1972,(R Z7238 u28 28),Z1972,Z1972⟩,(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184)⟩,⟨⟨Z295,Z5292,Z295,Z295⟩,⟨Z1182,(R Z6410 u28 28),Z1182,Z1182⟩,⟨Z2198,Z7483,Z2198,Z2198⟩,Z3323⟩,⟨⟨(R u27 Z503 27),Z5537,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6682,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7695 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3868⟩,⟨⟨(R u71 Z746 71),(R Z5723 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,Z7075,Z1820,Z1820⟩,⟨Z2649,Z7830,Z2649,Z2649⟩,(R (R Z4822 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5037,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1060,Z6192,Z1060,Z1060⟩,⟨(R u71 Z2007 71),Z7261,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z5343 u90 90) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6472,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u42 Z2253 42),(R Z7528 u28 28),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3413⟩,⟨⟨Z620,Z5587,Z620,Z620⟩,⟨(R Z1653 u94 94),Z6892,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2485,(R Z7738 u28 28),Z2485,Z2485⟩,Z4425⟩,⟨⟨Z787,(R (R Z5792 u107 107) u117 117),Z787,Z787⟩,⟨(R u68 Z1851 68),Z7103,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u20 Z2676 20),(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5222,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z6260,Z1105,Z1105⟩,⟨(R u56 Z2044 56),Z7303,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3117⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5366 u90 90),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z6536 u28 28),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2295,(R Z7593 u28 28),Z2295,Z2295⟩,Z3475⟩,⟨⟨Z651,Z5626,Z651,Z651⟩,⟨Z1706,Z6928,Z1706,Z1706⟩,⟨(R u57 Z2512 57),(R Z7758 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u1 Z828 1),Z5826,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1885,Z7146,Z1885,Z1885⟩,(R (R Z2718 u84 84) u120 120),(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5250,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z6340,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z7437,Z2083,Z2083⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5399 u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u94 94),Z6598,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2382 126),Z7628,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3670⟩,⟨⟨(R u7 Z707 7),(R Z5673 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1763 u106 106),(R Z6997 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,Z7791,Z2607,Z2607⟩,(R (R Z4787 u76 76) u90 90)⟩,⟨⟨(R u20 Z877 20),Z6044,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1937,Z7172,Z1937,Z1937⟩,(R u63 (R u56 Z2834 56) 63),(R (R Z4943 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z977 20),(R Z6132 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1976,Z7244,Z1976,Z1976⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u7 Z305 7),Z5301,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1193 20),Z6424,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2212 u59 59) u171 171),(R Z7491 u28 28),(R (R Z2212 u59 59) u171 171),(R (R Z2212 u59 59) u171 171)⟩,Z3373⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R Z5555 u107 107) u117 117),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6704,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7716,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4197⟩,⟨⟨Z754,Z5730,Z754,Z754⟩,⟨Z1826,Z7082,Z1826,Z1826⟩,⟨Z2662,Z7840,Z2662,Z2662⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5049,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u117 117),Z6212,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2016 71),Z7277,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5348 u90 90) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6492,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u42 Z2257 42),Z7548,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3425⟩,⟨⟨Z628,(R Z5599 u107 107),Z628,Z628⟩,⟨(R Z1658 u94 94),Z6896,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2490,(R Z7743 u28 28),Z2490,Z2490⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z799,(R (R Z5798 u107 107) u117 117),Z799,Z799⟩,⟨Z1855,Z7117,Z1855,Z1855⟩,(R u20 Z2681 20),(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z5229,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1118,Z6284,Z1118,Z1118⟩,⟨Z2058,(R Z7358 u28 28),Z2058,Z2058⟩,Z3121⟩,⟨⟨Z387,(R (R Z5383 u90 90) u107 107),Z387,Z387⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6550 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7598,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3632⟩,⟨⟨Z657,Z5632,Z657,Z657⟩,⟨(R u42 Z1729 42),Z6942,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 Z2535 121),(R Z7762 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5838,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z7153,Z1899,Z1899⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4892 u76 76)⟩⟩,⟨⟨⟨Z268,Z5261,Z268,Z268⟩,⟨(R u7 Z1149 7),Z6360,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z7443,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z452,(R (R Z5408 u90 90) u117 117),Z452,Z452⟩,⟨(R u63 Z1557 63),Z6628,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2394 126),Z7632,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3692⟩,⟨⟨(R u7 Z716 7),(R Z5683 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,Z7040,Z1787,Z1787⟩,⟨Z2612,Z7798,Z2612,Z2612⟩,(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z897,Z6060,Z897,Z897⟩,⟨Z1951,(R Z7192 u28 28),Z1951,Z1951⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5024 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1024,Z6164,Z1024,Z1024⟩,⟨(R u7 Z1986 7),(R Z7250 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z318 71),(R Z5327 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6440,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u42 Z2245 42),(R Z7512 u28 28),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3380⟩,⟨⟨Z550,(R Z5562 u117 117),Z550,Z550⟩,⟨Z1638,Z6884,Z1638,Z1638⟩,⟨Z2461,Z7728,Z2461,Z2461⟩,(R Z4288 u90 90)⟩,⟨⟨Z771,Z5738,Z771,Z771⟩,⟨Z1835,Z7086,Z1835,Z1835⟩,⟨Z2666,Z7845,Z2666,Z2666⟩,(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5196 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,Z6228,Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z7286,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨⟨(R u7 Z343 7),(R Z5355 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6508,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2262,Z7566,Z2262,Z2262⟩,Z3443⟩,⟨⟨Z635,Z5603,Z635,Z635⟩,⟨(R u1 Z1672 1),Z6900,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2501,(R Z7747 u28 28),Z2501,Z2501⟩,(R Z4734 u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z5805 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u68 Z1860 68),(R Z7130 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2694,(R (R Z4871 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z5238 u107 107),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z6300,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2071,(R Z7401 u28 28),Z2071,Z2071⟩,(R u126 Z3195 126)⟩,⟨⟨(R u1 Z402 1),(R (R Z5388 u90 90) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1464,(R Z6562 u28 28),Z1464,Z1464⟩,⟨Z2334,Z7608,Z2334,Z2334⟩,Z3644⟩,⟨⟨Z687,Z5641,Z687,Z687⟩,⟨Z1744,(R Z6972 u28 28),Z1744,Z1744⟩,⟨(R Z2556 u117 117),(R Z7766 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4773 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5848 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),Z7158,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z2815 126),(R Z4928 u107 107)⟩⟩,⟨⟨⟨Z287,(R Z5278 u107 107),Z287,Z287⟩,⟨(R u71 Z1165 71),Z6380,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u42 Z2151 42),(R Z7447 u28 28),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u126 Z3306 126)⟩,⟨⟨Z461,(R Z5512 u107 107),Z461,Z461⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6646,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u63 Z2407 63),Z7662,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3752⟩,⟨⟨(R u7 Z723 7),Z5696,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,Z7050,Z1797,Z1797⟩,⟨Z2623,Z7810,Z2623,Z2623⟩,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R Z913 u84 84),Z6092,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1956,Z7211,Z1956,Z1956⟩,(R (R Z2877 u117 117) u127 127),Z4968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28537 ok28537)
