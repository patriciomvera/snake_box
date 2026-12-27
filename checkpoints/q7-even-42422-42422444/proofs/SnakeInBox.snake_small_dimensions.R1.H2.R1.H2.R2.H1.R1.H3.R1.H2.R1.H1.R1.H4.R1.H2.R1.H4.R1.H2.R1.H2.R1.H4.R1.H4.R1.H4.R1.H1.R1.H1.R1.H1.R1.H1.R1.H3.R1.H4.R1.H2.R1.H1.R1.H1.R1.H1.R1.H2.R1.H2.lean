import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26568 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123155771768860) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 8486367065097252634678) (lf 1417261) (lf 1417261)) (node (lf 136903762026697) (lf 137999850012710) (lf 136903762026697) (lf 136903762026697)) (lf 3277079)) (node (node (lf 1187979) (lf 15704342580) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 1053968763756265530) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772442787) (lf 5534689831825006821388) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 1515669) (lf 819749693805723692) (lf 1515669) (lf 1515669)) (node (lf 15235326147) (lf 8486529211176512684116) (lf 15235326147) (lf 15235326147)) (node (lf 13355929156955920744490) (lf 8560262121186212380714) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441023)) (node (node (lf 12953329823) (lf 864791188308672564) (lf 12953329823) (lf 12953329823)) (node (lf 6376005711) (lf 1130491477466808342) (lf 6376005711) (lf 6376005711)) (lf 7986798679) (lf 116554004594699))) (node (node (node (lf 1335443) (lf 1008916278163341340) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 1116992771199778870) (lf 103915728511141) (lf 103915728511141)) (node (lf 12765570287955625001034) (lf 1130531061228175402) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326241)) (node (node (lf 11879587985) (lf 14630469690) (lf 11879587985) (lf 11879587985)) (node (lf 34638576115755) (lf 981890277923536960) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108474425541) (lf 8191102043237306908684) (lf 128108474425541) (lf 128108474425541)) (lf 3359067)) (node (node (lf 120407194837147) (lf 8633895976193365557292) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295834821) (lf 1117015867520909402) (lf 14295834821) (lf 14295834821)) (node (lf 16040943791) (lf 882809985938522174) (lf 16040943791) (lf 16040943791)) (lf 11543863340)) (node (node (lf 3422871587) (lf 900825483422728244) (lf 3422871587) (lf 3422871587)) (node (lf 184723389923400) (lf 1103509462121775126) (lf 184723389923400) (lf 184723389923400)) (lf 1121531563521802424) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 8486484144393913319452) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 1026926274868150330) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 138003608961118) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 1220629) (lf 119860189937736) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 8043735289215570313288) (lf 4228341815) (lf 4228341815)) (node (lf 1071984270166999206) (lf 828750302298767380) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3539301)) (node (node (lf 10478164982626875817996) (lf 8412580083304722071596) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5436416069) (lf 1103472078054785036) (lf 5436416069) (lf 5436416069)) (lf 13651122103079349665842) (lf 94561490010123)) (node (node (lf 10773348923200854310916) (lf 123159530078260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132995624981) (lf 1130534358689366042) (lf 51132995624981) (lf 51132995624981)) (lf 210014103650366) (lf 774704901707366428))) (node (node (node (lf 1155085) (lf 119858310889516) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1117009263874179130) (lf 3691421747) (lf 3691421747)) (node (lf 15101264032) (lf 1103509465611436106) (lf 15101264032) (lf 15101264032)) (lf 3391803)) (node (node (lf 152837887811602) (lf 15435874390) (lf 152837887811602) (lf 152837887811602)) (node (lf 106115691389089) (lf 1117015866312949832) (lf 106115691389089) (lf 106115691389089)) (node (lf 136904835899593) (lf 8191210140623480274976) (lf 136904835899593) (lf 136904835899593)) (lf 3449251)) (node (node (lf 14966595743) (lf 1026915279752052780) (lf 14966595743) (lf 14966595743)) (node (lf 12175328513094792527882) (lf 1130493676355878932) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9224480056518695862450) (lf 105557411708939)) (node (node (lf 126456052433063) (lf 1117018059967332404) (lf 126456052433063) (lf 126456052433063)) (node (lf 5973401683) (lf 134702523777060) (lf 5973401683) (lf 5973401683)) (lf 3383707) (lf 123155771719708)))) (node (node (node (node (lf 548875) (lf 1116978477548388380) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 1008916279908171830) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101272265) (lf 1103512761730449446) (lf 15101272265) (lf 15101272265)) (lf 3244315)) (node (node (lf 1302667) (lf 109963377180726) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 8043681241621995257920) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731139264549) (lf 7010438364923710062604) (lf 57731139264549) (lf 57731139264549)) (lf 3244363)) (node (node (lf 1777825) (lf 94563771777068) (lf 1777825) (lf 1777825)) (node (lf 1613893) (lf 1026940568519524438) (lf 1613893) (lf 1613893)) (node (lf 1126030764498763978) (lf 8191327243009885143088) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 10469212171)) (node (node (lf 12953329821) (lf 981884780365135924) (lf 12953329821) (lf 12953329821)) (node (lf 7449731147) (lf 1130496975025029142) (lf 7449731147) (lf 7449731147)) (lf 16712130743) (lf 15033090059))) (node (node (node (lf 1089541) (lf 954848888681562140) (lf 1089541) (lf 1089541)) (node (lf 846773498580123812) (lf 1026943872557416502) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12765570287405265141786) (lf 1103500667773452336) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227943)) (node (node (lf 5570207763) (lf 16643981370) (lf 5570207763) (lf 5570207763)) (node (lf 1414164371814629418) (lf 1008926176184057920) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099004218327990436) (lf 855785093665898508) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539291)) (node (node (lf 8043492070650799079562) (lf 954857684640153644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369674949) (lf 1035953273654001764) (lf 15369674949) (lf 15369674949)) (node (lf 16040927409) (lf 8191327250706466537534) (lf 16040927409) (lf 16040927409)) (lf 12885426187)) (node (node (lf 12013838499) (lf 123158187737140) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 1130493676758532122) (lf 6107603027) (lf 6107603027)) (lf 958557) (lf 105563585773596))) (node (node (node (lf 1646725) (lf 1053965468576858140) (lf 1646725) (lf 1646725)) (node (lf 167130062790700) (lf 109956934729786) (lf 167130062790700) (lf 167130062790700)) (node (lf 123710025195679) (lf 138004682702958) (lf 123710025195679) (lf 123710025195679)) (lf 3309873)) (node (node (lf 46732801122309) (lf 128656283091016) (lf 46732801122309) (lf 46732801122309)) (node (lf 864796144030826654) (lf 9150539933640156676168) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 101165136740374) (lf 1908841) (lf 1908841)) (lf 3539307)) (node (node (lf 103914386186381) (lf 7822320301741961707564) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047094345) (lf 134702523580428) (lf 7047094345) (lf 7047094345)) (lf 2007251) (lf 94563771711499)) (node (node (lf 125355869642914) (lf 119852807929908) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132995510293) (lf 1130500274231050272) (lf 51132995510293) (lf 51132995510293)) (lf 3195139) (lf 774704903586414620))) (node (node (node (lf 1206988891270258698) (lf 128654404042796) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3959840787) (lf 128649974693946) (lf 3959840787) (lf 3959840787)) (node (lf 6778806339) (lf 138003608223824) (lf 6778806339) (lf 6778806339)) (lf 3522875)) (node (node (lf 12282159251) (lf 125358956118106) (lf 12282159251) (lf 12282159251)) (node (lf 106115557105825) (lf 9150639012831959007304) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030211084363) (lf 101166076264484) (lf 61030211084363) (lf 61030211084363)) (lf 3187075)) (node (node (lf 12819095703) (lf 8486484153190006341676) (lf 12819095703) (lf 12819095703)) (node (lf 15772246211) (lf 134702523645972) (lf 15772246211) (lf 15772246211)) (lf 958517) (lf 119852807700491)) (node (node (lf 58827831861283) (lf 981884780365168694) (lf 58827831861283) (lf 58827831861283)) (node (lf 52232641470487) (lf 1103500666968145956) (lf 52232641470487) (lf 52232641470487)) (lf 3293453) (lf 7084369465202851627036)))) (node (node (node (node (lf 9518817198302440800260) (lf 8043645193033766928412) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11068532859376786292772) (lf 8043735279319965663286) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794139) (lf 138001058709546) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 1695903) (lf 125356540198966) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 9150485886046581620800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 59930430971941) (lf 7010456379322219577356) (lf 59930430971941) (lf 59930430971941)) (lf 3244369)) (node (node (lf 1269787) (lf 1035922479140732972) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 136354475212886) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742821) (lf 972881985465417790) (lf 7315742821) (lf 7315742821)) (lf 85767678558219)) (node (node (lf 123708011454621) (lf 105557411708980) (lf 123708011454621) (lf 123708011454621)) (node (lf 14966972619) (lf 1130507970141470742) (lf 14966972619) (lf 14966972619)) (lf 13872496543863466164312) (lf 1035947770391609434))) (node (node (node (lf 4630683653) (lf 981870486714236956) (lf 4630683653) (lf 4630683653)) (node (lf 846773498580074636) (lf 8486529194683838267446) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1126021967331868874) (lf 134702926594110) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244331)) (node (node (lf 10134659219) (lf 119859653066816) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 1026943873228505152) (lf 12953559213) (lf 12953559213)) (node (lf 7047274535) (lf 8191210129628363997196) (lf 7047274535) (lf 7047274535)) (lf 3277151)) (node (node (lf 1286173) (lf 1035922479140782124) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 9150639028225121796196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15973810352) (lf 1044953867785797712) (lf 15973810352) (lf 15973810352)) (lf 1138774)) (node (node (lf 15235080355) (lf 954873077803057204) (lf 15235080355) (lf 15235080355)) (node (lf 14698586323) (lf 134702523695130) (lf 14698586323) (lf 14698586323)) (lf 2007229) (lf 119857237147676))) (node (node (node (lf 106507) (lf 8634112140179386712092) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 1053952271081603130) (lf 11879702701) (lf 11879702701)) (node (lf 1008928926708908190) (lf 1130522266477199422) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473717)) (node (node (lf 117108525670547) (lf 15034122324) (lf 117108525670547) (lf 117108525670547)) (node (lf 864796144030826654) (lf 1117002666804428872) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66527500738633) (lf 828750302701420570) (lf 66527500738633) (lf 66527500738633)) (lf 3391859)) (node (node (lf 720662262378037388) (lf 9150485875051465343020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564270277) (lf 137998105182220) (lf 14564270277) (lf 14564270277)) (lf 2023635) (lf 105557411659787)) (node (node (lf 56628540137507) (lf 136347495612468) (lf 56628540137507) (lf 56628540137507)) (node (lf 102762974726246480931749908) (lf 1103500666699710496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3285391) (lf 8633850931400998748188))) (node (node (node (lf 10537279629) (lf 12885426228) (lf 10537279629) (lf 10537279629)) (node (lf 1387172460461703204) (lf 1035947767908483130) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15504023779) (lf 1130525566756962392) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 12416376981) (lf 15436873830) (lf 12416376981) (lf 12416376981)) (node (lf 869299194305052832) (lf 1035944469373567060) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 59930564976683) (lf 8781623046772594769956) (lf 59930564976683) (lf 59930564976683)) (lf 3416479)) (node (node (lf 1318945) (lf 1053965469650599980) (lf 1318945) (lf 1318945)) (node (lf 13624713357) (lf 134700107169812) (lf 13624713357) (lf 13624713357)) (lf 2023543) (lf 128649974464523)) (node (node (lf 96218878664867) (lf 1053942375476838454) (lf 96218878664867) (lf 96218878664867)) (node (lf 1777753) (lf 1103512761596231716) (lf 1777753) (lf 1777753)) (lf 3244303) (lf 1008906382558543900)))) (node (node (node (node (lf 1597573) (lf 8633941003393546321948) (lf 1597573) (lf 1597573)) (node (lf 103915728511147) (lf 8634031089679745056822) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232909905995) (lf 1103500667370799146) (lf 52232909905995) (lf 52232909905995)) (lf 3178785)) (node (node (lf 10805715085) (lf 12885426234) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 8412670166292385923136) (lf 136902151184567) (lf 136902151184567)) (node (lf 107598678076773038304280612) (lf 828750301761896460) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597)) (node (node (lf 10404368996933625331722) (lf 7822239236948668891180) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 117111478853827) (lf 1117021358502264918) (lf 117111478853827) (lf 117111478853827)) (node (lf 7449960551) (lf 118759604551760) (lf 7449960551) (lf 7449960551)) (lf 1053928081825431563)) (node (node (lf 1335331) (lf 119852807700532) (lf 1335331) (lf 1335331)) (node (lf 184723389923400) (lf 1103500666028621846) (lf 184723389923400) (lf 184723389923400)) (lf 136905775325369) (lf 136354475212811))) (node (node (node (lf 1351813) (lf 1053928081825906716) (lf 1351813) (lf 1351813)) (node (lf 16040468655) (lf 954868679756480570) (lf 16040468655) (lf 16040468655)) (node (lf 6241869909) (lf 16443179088) (lf 6241869909) (lf 6241869909)) (lf 3391789)) (node (node (lf 10403111059) (lf 128655746220096) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 8634103152771341254720) (lf 1564735) (lf 1564735)) (node (lf 131407143526567) (lf 8560262104693537964044) (lf 131407143526567) (lf 131407143526567)) (lf 3375461)) (node (node (lf 15944730714125) (lf 7822284272944942678060) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229558850879554) (lf 138004682154094) (lf 1468229558850879554) (lf 1468229558850879554)) (lf 974899) (lf 15435874315)) (node (node (lf 1351717) (lf 1026930672914726964) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 137999044706330) (lf 14698569875) (lf 14698569875)) (lf 7449862207) (lf 128653330300956))) (node (node (node (lf 1155211) (lf 105564659515436) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 123159530078266) (lf 11879686289) (lf 11879686289)) (node (lf 15101313240) (lf 1103500669115629636) (lf 15101313240) (lf 15101313240)) (lf 3408183)) (node (node (lf 117108525670533) (lf 136353669906516) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926223028272) (lf 9150566955237920948296) (lf 175926223028272) (lf 175926223028272)) (node (lf 16712016103) (lf 8191210137324945391642) (lf 16712016103) (lf 16712016103)) (lf 3252619)) (node (node (lf 846764701413179532) (lf 8486457131592242069548) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1663051) (lf 1103464382010146836) (lf 1663051) (lf 1663051)) (lf 2056371) (lf 136347495333899)) (node (node (lf 127005875298467) (lf 1117012562409111604) (lf 127005875298467) (lf 127005875298467)) (node (lf 1098997070630109332) (lf 1130534359092019232) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3416479) (lf 864776894657495068))) (node (node (node (lf 11610988677) (lf 14630469684) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 128657893703738) (lf 1499191) (lf 1499191)) (node (lf 15772475619) (lf 1103509466953613406) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 1777815) (lf 128658162139236) (lf 1777815) (lf 1777815)) (node (lf 5033730115) (lf 8412697198885266473044) (lf 5033730115) (lf 5033730115)) (node (lf 58830516477995) (lf 972878685722574886) (lf 58830516477995) (lf 58830516477995)) (lf 3539325)) (node (node (lf 19327877153) (lf 9150611975841031946284) (lf 19327877153) (lf 19327877153)) (node (lf 1605772) (lf 1103509461987557396) (lf 1605772) (lf 1605772)) (lf 8121147447) (lf 123158187737099)) (node (node (lf 8633859947400709554314) (lf 864791189785149494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426865737) (lf 134702523793446) (lf 66526426865737) (lf 66526426865737)) (lf 3195157) (lf 864776894657544220))))) (node (node (node (node (node (lf 286725) (lf 1026906483658801180) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 8633941017687197483062) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564368585) (lf 1103500667102363686) (lf 14564368585) (lf 14564368585)) (lf 3293463)) (node (node (lf 1302673) (lf 16643981364) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 1117019159478976570) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 1777813) (lf 94561892728876) (lf 1777813) (lf 1777813)) (node (lf 14161633475) (lf 8634103163766457532500) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164155175485482) (lf 855785096081817648) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473791)) (node (node (lf 15100813471) (lf 900819985864507444) (lf 15100813471) (lf 15100813471)) (node (lf 7449747535) (lf 1103472078725873686) (lf 7449747535) (lf 7449747535)) (lf 7986798647) (lf 1026937269984591883))) (node (node (node (lf 1597587) (lf 8412616103305648078876) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1008926175512969270) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765570287955625000986) (lf 1130534359763107882) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227941)) (node (node (lf 1204243) (lf 1835066) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 123158187917376) (lf 34638576115739) (lf 34638576115739)) (node (lf 128108474179749) (lf 7453250294686092181516) (lf 128108474179749) (lf 128108474179749)) (lf 3391835)) (node (node (lf 120407060603027) (lf 9150404810258172526636) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369576645) (lf 8634103167064992415834) (lf 15369576645) (lf 15369576645)) (node (lf 16040911055) (lf 7969876249829001691198) (lf 16040911055) (lf 16040911055)) (lf 425995)) (node (node (lf 3422904355) (lf 954868679756480564) (lf 3422904355) (lf 3422904355)) (node (lf 22549241928) (lf 1130531059885998102) (lf 22549241928) (lf 22549241928)) (lf 1121530463204868280) (lf 10469408796))) (node (node (node (lf 11074183301) (lf 8634058096983858167836) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 1035933474257109050) (lf 16040452263) (lf 16040452263)) (node (lf 6376087639) (lf 134705745166440) (lf 6376087639) (lf 6376087639)) (lf 3211569)) (node (node (lf 29139004465171) (lf 15034024008) (lf 29139004465171) (lf 29139004465171)) (node (lf 1432179870104240182) (lf 1008922878185996360) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1108013067185963174) (lf 828753600833699860) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3391851)) (node (node (lf 10478164980977407000588) (lf 8486367059599694495788) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5973286981) (lf 1130494775330652172) (lf 5973286981) (lf 5973286981)) (lf 2023669) (lf 819749693805658123)) (node (node (lf 125905692565667) (lf 1026937269984591924) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734814781461) (lf 1103472079396962336) (lf 46734814781461) (lf 46734814781461)) (lf 1720439936224313406) (lf 7084324429206577840156))) (node (node (node (lf 9887652997285959254020) (lf 15033794604) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3959857203) (lf 119852807929914) (lf 3959857203) (lf 3959857203)) (node (lf 1859683) (lf 1130531063375659082) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 152837888065559) (lf 15704342614) (lf 152837888065559) (lf 152837888065559)) (node (lf 106115691323553) (lf 9150611991234194735176) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016073) (lf 7969759141945038684196) (lf 16712016073) (lf 16712016073)) (lf 3473785)) (node (node (lf 10671579287) (lf 1116987273641639980) (lf 10671579287) (lf 10671579287)) (node (lf 14698537163) (lf 1103473178103300116) (lf 14698537163) (lf 14698537163)) (lf 991349) (lf 109955995090955)) (node (node (lf 1035927981531652258) (lf 900819985864540214) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6376071255) (lf 1130507971080994852) (lf 6376071255) (lf 6376071255)) (lf 3178765) (lf 1035913683047710748)))) (node (node (node (node (lf 286739) (lf 7379562406379015110684) (lf 286739) (lf 286739)) (node (lf 59926403964965) (lf 8486403093894271664182) (lf 59926403964965) (lf 59926403964965)) (node (lf 16711950553) (lf 1130534359494672422) (lf 16711950553) (lf 16711950553)) (lf 3277083)) (node (node (lf 1433739) (lf 116560447045686) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 1008916280579260480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 59930162520133) (lf 7453160222693544607756) (lf 59930162520133) (lf 59930162520133)) (lf 3293515)) (node (node (lf 14564139169) (lf 981879282806980652) (lf 14564139169) (lf 14564139169)) (node (lf 46734143692867) (lf 1053962166686400598) (lf 46734143692867) (lf 46734143692867)) (node (lf 1126030764498763946) (lf 8560262124484747264048) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 85765396856843)) (node (node (lf 15100813469) (lf 123157516566580) (lf 15100813469) (lf 15100813469)) (node (lf 778319) (lf 1130500273559961622) (lf 778319) (lf 778319)) (lf 16577781943) (lf 136347495612427))) (node (node (node (lf 1409392645) (lf 8412670146501176623132) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 1035951071812173878) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245066955) (lf 1130522265537675312) (lf 122610245066955) (lf 122610245066955)) (lf 3260711)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629402) (lf 8412697187890150195264) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099005867796758692) (lf 909828289194442764) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3178845)) (node (node (lf 981871590655615114) (lf 981879282807029804) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14295801989) (lf 1053967672163516516) (lf 14295801989) (lf 14295801989)) (node (lf 1949928) (lf 972885277557784644) (lf 1949928) (lf 1949928)) (lf 12886040640)) (node (node (lf 15235063971) (lf 1026926274868150324) (lf 15235063971) (lf 15235063971)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (lf 893021) (lf 109961632350236))) (node (node (node (lf 1646737) (lf 1117015863360159772) (lf 1646737) (lf 1646737)) (node (lf 20401496108) (lf 981894675969933370) (lf 20401496108) (lf 20401496108)) (node (lf 123160269373646) (lf 1130514569895690302) (lf 123160269373646) (lf 123160269373646)) (lf 3375413)) (node (node (lf 10182981046450943836164) (lf 136352864600136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935550638) (lf 123158724788296) (lf 105565935550638) (lf 105565935550638)) (node (lf 66527500755045) (lf 7969849206241004863510) (lf 66527500755045) (lf 66527500755045)) (lf 3285391)) (node (node (lf 88521223348365) (lf 8043681230626878980140) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047159881) (lf 1130507969470382092) (lf 7047159881) (lf 7047159881)) (lf 2007219) (lf 123156845395979)) (node (node (lf 125355399856260) (lf 15033090100) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726248130400632900) (lf 134702523744288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227907) (lf 8043555121041219354652))) (node (node (node (lf 1206988891270258692) (lf 136350985551916) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12282388643) (lf 136347495612474) (lf 12282388643) (lf 12282388643)) (node (lf 7181492323) (lf 134705744511056) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 12282224791) (lf 128657491050586) (lf 12282224791) (lf 12282224791)) (node (lf 106115288670369) (lf 981901273039814740) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030211084331) (lf 8191210142822503530532) (lf 61030211084331) (lf 61030211084331)) (lf 3219847)) (node (node (lf 14966579351) (lf 8634058105779951190060) (lf 14966579351) (lf 14966579351)) (node (lf 15772377291) (lf 1130507970007253012) (lf 15772377291) (lf 15772377291)) (lf 2040053) (lf 119856096297018)) (node (node (lf 10994520700901422022666) (lf 123157516599350) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5839151127) (lf 1103503965503078436) (lf 5839151127) (lf 5839151127)) (lf 3326221) (lf 7822239228152575868956)))) (node (node (node (node (lf 1138821) (lf 1008911880116764700) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 1008922876978036790) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52233044189259) (lf 1130507971483648042) (lf 52233044189259) (lf 52233044189259)) (lf 3473693)) (node (node (lf 1695919) (lf 126456051843126) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 954868679890862144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731139018789) (lf 7453178237092054122508) (lf 57731139018789) (lf 57731139018789)) (lf 3342673)) (node (node (lf 50031738724379) (lf 1116987273641361452) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021381) (lf 1035953265466703958) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315742765) (lf 107764488208452) (lf 7315742765) (lf 7315742765)) (lf 85771235803164)) (node (node (lf 15100813457) (lf 109955995090996) (lf 15100813457) (lf 15100813457)) (node (lf 16040714443) (lf 1130514567211335702) (lf 16040714443) (lf 16040714443)) (lf 1693419988264583272) (lf 1117012562409111563))) (node (node (node (lf 4630814725) (lf 123155771998236) (lf 4630814725) (lf 4630814725)) (node (lf 11879702699) (lf 8634103147273783115830) (lf 11879702699) (lf 11879702699)) (node (lf 1126021967331868826) (lf 138001461477438) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260715)) (node (node (lf 10403094675) (lf 15033958464) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 1035951072483262528) (lf 12953559197) (lf 12953559197)) (node (lf 61029808365607) (lf 8191264172823892541452) (lf 61029808365607) (lf 61029808365607)) (lf 3318163)) (node (node (lf 18143888236565) (lf 1053936877918699564) (lf 18143888236565) (lf 18143888236565)) (node (lf 5839118409) (lf 137999045009434) (lf 5839118409) (lf 5839118409)) (lf 1900720) (lf 14630469643)) (node (node (lf 12013887651) (lf 109956934729780) (lf 12013887651) (lf 12013887651)) (node (lf 14295916739) (lf 138001058578458) (lf 14295916739) (lf 14295916739)) (lf 16779215036) (lf 15033663516))) (node (node (node (lf 221195) (lf 11543150636) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 1117002666804314170) (lf 12953460911) (lf 12953460911)) (node (lf 123160269275294) (lf 1130525565012131902) (lf 123160269275294) (lf 123160269275294)) (lf 3506485)) (node (node (lf 10537312389) (lf 125358553464916) (lf 10537312389) (lf 10537312389)) (node (lf 105015575691422) (lf 1008926176720928840) (lf 105015575691422) (lf 105015575691422)) (node (lf 15638257893) (lf 828753601236353050) (lf 15638257893) (lf 15638257893)) (lf 3424627)) (node (node (lf 846764701413228692) (lf 8043735273822407524396) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15638012101) (lf 1103500665357533196) (lf 15638012101) (lf 15638012101)) (lf 2023603) (lf 116553870114827)) (node (node (lf 161631833481250) (lf 123159932780596) (lf 161631833481250) (lf 161631833481250)) (node (lf 102762974726248130400518164) (lf 1130522264463933472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3293443) (lf 9150359765465805717532))) (node (node (node (lf 11611021453) (lf 13422362676) (lf 11611021453) (lf 11611021453)) (node (lf 1387172460461703188) (lf 1053962166686400570) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15772459235) (lf 1103509466550960216) (lf 15772459235) (lf 15772459235)) (lf 3440961)) (node (node (lf 1319063) (lf 15705309290) (lf 1319063) (lf 1319063)) (node (lf 869299194036617376) (lf 1053958868151484500) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030076801099) (lf 882806693175001126) (lf 61030076801099) (lf 61030076801099)) (lf 3441021)) (node (node (lf 158333969637404) (lf 1117015864433901612) (lf 158333969637404) (lf 158333969637404)) (node (lf 1654980) (lf 137998642053140) (lf 1654980) (lf 1654980)) (lf 991351) (lf 128652189450298)) (node (node (lf 129204361732267) (lf 1116992771199549494) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106603593) (lf 1130534359360454692) (lf 48934106603593) (lf 48934106603593)) (lf 3260687) (lf 8412535038512355262492)))) (node (node (node (node (lf 1204363) (lf 7822320292945868685340) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 981884780365398070) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909905947) (lf 1130522265135022122) (lf 52232909905947) (lf 52232909905947)) (lf 3211553)) (node (node (lf 11879456909) (lf 13422362682) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 8486457142587358347328) (lf 16711622839) (lf 16711622839)) (node (lf 107598678058756990325784612) (lf 828752500785184780) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490133)) (node (node (lf 10404369013426366930954) (lf 819749695953223724) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 14295802051) (lf 1026943874973335642) (lf 14295802051) (lf 14295802051)) (node (lf 7449927759) (lf 122058139484240) (lf 7449927759) (lf 7449927759)) (lf 1116978477548142603)) (node (node (lf 2617548835) (lf 15032860724) (lf 2617548835) (lf 2617548835)) (node (lf 184723389923400) (lf 1130522263792844822) (lf 184723389923400) (lf 184723389923400)) (lf 136904835801273) (lf 136354475368568))) (node (node (node (lf 1613957) (lf 1116978477548617756) (lf 1613957) (lf 1613957)) (node (lf 11745452199) (lf 105558888153146) (lf 11745452199) (lf 11745452199)) (node (lf 6241869853) (lf 16845832272) (lf 6241869853) (lf 6241869853)) (lf 3440941)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 9150611986836148224064) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941351) (lf 8781623033578455236620) (lf 135805726941351) (lf 135805726941351)) (lf 3391845)) (node (node (lf 51129237069845) (lf 864785692227010604) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468229559387799624) (lf 1103464381473275916) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 811091) (lf 15704342539)) (node (node (lf 55528894275619) (lf 1117002666804314164) (lf 55528894275619) (lf 55528894275619)) (node (lf 1744981) (lf 1103500666297057306) (lf 1744981) (lf 1744981)) (lf 210014640652382) (lf 136349911810076))) (node (node (node (lf 1269899) (lf 109962706092076) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 1026937269984591930) (lf 12953460881) (lf 12953460881)) (node (lf 123709958062240) (lf 138002265931850) (lf 123709958062240) (lf 123709958062240)) (lf 3424567)) (node (node (lf 954848892909928580) (lf 14630469718) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028256) (lf 1026943873765376072) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638257865) (lf 828753601639006240) (lf 15638257865) (lf 15638257865)) (lf 3375481)) (node (node (lf 10805829787) (lf 8634031084182186917932) (lf 10805829787) (lf 10805829787)) (node (lf 58829979639883) (lf 1130488178797658132) (lf 58829979639883) (lf 58829979639883)) (lf 1859795) (lf 136348770959412)) (node (node (lf 127005875364007) (lf 125359358771252) (lf 127005875364007) (lf 127005875364007)) (node (lf 9002984002601856041108) (lf 1103473179177041956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3449251) (lf 954848888547082268))) (node (node (node (lf 11611119757) (lf 1835060) (lf 11611119757) (lf 11611119757)) (node (lf 34638307581975) (lf 136354475212858) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 1130531064717836382) (lf 15504007363) (lf 15504007363)) (lf 3227973)) (node (node (lf 14564139159) (lf 136354743648356) (lf 14564139159) (lf 14564139159)) (node (lf 614467) (lf 1026943874570682452) (lf 614467) (lf 614467)) (node (lf 13355938164705535475786) (lf 999900283486847014) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359103)) (node (node (lf 10805829789) (lf 8634112148975479734316) (lf 10805829789) (lf 10805829789)) (node (lf 1695823) (lf 1130531059751780372) (lf 1695823) (lf 1695823)) (lf 974951) (lf 1026926277485690944)) (node (node (lf 1053937981860438154) (lf 8043645207327418089526) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 123709622493385) (lf 138001058676774) (lf 123709622493385) (lf 123709622493385)) (lf 3162391) (lf 900805692213379100))))) (node (node (node (node (node (lf 548869) (lf 1035913683047759900) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 7822320307239519846454) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711885013) (lf 1130522264866586662) (lf 16711885013) (lf 16711885013)) (lf 3326231)) (node (node (lf 1433745) (lf 12214288438) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 7822320312737077985344) (lf 105015777091735) (lf 105015777091735)) (node (lf 59930430972003) (lf 666609716033650700) (lf 59930430972003) (lf 59930430972003)) (lf 3342663)) (node (node (lf 14564139157) (lf 864785690750517292) (lf 14564139157) (lf 14564139157)) (node (lf 15235375299) (lf 9150639019429028773972) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 101166881570864) (lf 131407411765419) (lf 131407411765419)) (lf 3506559)) (node (node (lf 123708011454623) (lf 954863182198259764) (lf 123708011454623) (lf 123708011454623)) (node (lf 647243) (lf 1103473178237517846) (lf 647243) (lf 647243)) (lf 7986667575) (lf 1117009263874179083))) (node (node (node (lf 1597603) (lf 8633977032190565351452) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 8412697182392592056374) (lf 103915728511117) (lf 103915728511117)) (node (lf 12765570287955624935450) (lf 1130507971886301232) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3309861)) (node (node (lf 1543675923) (lf 15301640250) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1026926274868330560) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099005867797004484) (lf 7969759128750899150860) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3440987)) (node (node (lf 120407194820755) (lf 864785690750566444) (lf 120407194820755) (lf 120407194820755)) (node (lf 13490495621) (lf 9150612001129799385178) (lf 13490495621) (lf 13490495621)) (node (lf 16040911023) (lf 8191237178713918963774) (lf 16040911023) (lf 16040911023)) (lf 12214255627)) (node (node (lf 11208532131) (lf 105558888153140) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 1130534358420930582) (lf 1728595) (lf 1728595)) (lf 2056427) (lf 100066027552796))) (node (node (node (lf 13221666949) (lf 1026943870812586012) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 1053947873035026490) (lf 16040583343) (lf 16040583343)) (node (lf 1576312102422495310) (lf 138004280049768) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3244337)) (node (node (lf 46732801122323) (lf 125357748158536) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691372719) (lf 8412670170690432434248) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365787996326) (lf 101165002522644) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3441003)) (node (node (lf 88521223397517) (lf 8633941012189639344172) (lf 88521223397517) (lf 88521223397517)) (node (lf 7047028805) (lf 1130496974353940492) (lf 7047028805) (lf 7047028805)) (lf 2056437) (lf 94561892663307)) (node (node (lf 125905692565637) (lf 1035944469373550644) (lf 125905692565637) (lf 125905692565637)) (node (lf 51133264076869) (lf 1130494776672829472) (lf 51133264076869) (lf 51133264076869)) (lf 3162371) (lf 7379472334386467536924))) (node (node (node (lf 1206980094170578948) (lf 125355869110316) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3557187603) (lf 15033090106) (lf 3557187603) (lf 3557187603)) (node (lf 6913040483) (lf 1130534361910591562) (lf 6913040483) (lf 6913040483)) (lf 3473723)) (node (node (lf 1252047979033059346) (lf 16643981398) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 106115557171377) (lf 8634112164368642523208) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117020816129425608) (lf 7969786163542802956324) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506553)) (node (node (lf 12819095707) (lf 1008926174841880620) (lf 12819095707) (lf 12819095707)) (node (lf 15772278987) (lf 1130496974890811412) (lf 15772278987) (lf 15772278987)) (lf 958565) (lf 116553870163979)) (node (node (lf 1400875) (lf 954863182198292534) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 134701180911652) (lf 52232775720983) (lf 52232775720983)) (lf 3195149) (lf 1116978477548339228)))) (node (node (node (node (lf 548883) (lf 7822284264148849655836) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 9150485880549023481910) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711885001) (lf 1130500274902138922) (lf 16711885001) (lf 16711885001)) (lf 3375389)) (node (node (lf 1695883) (lf 119858981978166) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 8412616123096857378880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 59930162520101) (lf 8781325796003048243212) (lf 59930162520101) (lf 59930162520101)) (lf 3178833)) (node (node (lf 1777849) (lf 123156845461548) (lf 1777849) (lf 1777849)) (node (lf 55530236715075) (lf 125359358771286) (lf 55530236715075) (lf 55530236715075)) (node (lf 1126030764498567338) (lf 8781623053369664536624) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 85765799510027)) (node (node (lf 106113677893777) (lf 1026920777309929524) (lf 106113677893777) (lf 106113677893777)) (node (lf 909391) (lf 134702523662358) (lf 909391) (lf 909391)) (lf 2039929) (lf 123159932780555))) (node (node (node (lf 2483134469) (lf 8486457122796149047324) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580123788) (lf 1053965470321688630) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122610245001371) (lf 1130525564072607792) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 5570224147) (lf 116561118134336) (lf 5570224147) (lf 5570224147)) (node (lf 1414164371814563866) (lf 8486484164185122619456) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892455) (lf 101164465651724) (lf 1892455) (lf 1892455)) (lf 3342685)) (node (node (lf 981870491076804746) (lf 123156845510700) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15369543813) (lf 1117018066946818148) (lf 15369543813) (lf 15369543813)) (node (lf 15973810352) (lf 1044942872669454404) (lf 15973810352) (lf 15973810352)) (lf 13422362635)) (node (node (lf 11476983971) (lf 1035933474257109044) (lf 11476983971) (lf 11476983971)) (node (lf 5839151171) (lf 1130496975293464602) (lf 5839151171) (lf 5839151171)) (lf 208914994790492) (lf 116558702215196))) (node (node (node (lf 13422952580) (lf 8634103132980131954716) (lf 13422952580) (lf 13422952580)) (node (lf 20401618993) (lf 123158724673594) (lf 20401618993) (lf 20401618993)) (node (lf 1008928926708908190) (lf 138001460625470) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391797)) (node (node (lf 10537312403) (lf 14227783764) (lf 10537312403) (lf 10537312403)) (node (lf 105565935550622) (lf 1026930672914841672) (lf 105565935550622) (lf 105565935550622)) (node (lf 57731273498697) (lf 8191210135125922136086) (lf 57731273498697) (lf 57731273498697)) (lf 3482023)) (node (node (lf 103914654638221) (lf 1008916279237083180) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729796874309) (lf 1130514566540247052) (lf 57729796874309) (lf 57729796874309)) (lf 2056439) (lf 1026915282369413164)) (node (node (lf 125355869642884) (lf 125351037157428) (lf 125355869642884) (lf 125355869642884)) (node (lf 102762974726248130400632852) (lf 1130507970812559392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3252619) (lf 1008900885000323100))) (node (node (node (lf 9731940485) (lf 12214255668) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 123159932780602) (lf 12282388627) (lf 12282388627)) (node (lf 6913024067) (lf 138004682096720) (lf 6913024067) (lf 6913024067)) (lf 3350935)) (node (node (lf 100066162565266) (lf 136354072559706) (lf 100066162565266) (lf 100066162565266)) (node (lf 869299194305118384) (lf 123159530094676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930565173323) (lf 8191327236412815376420) (lf 59930565173323) (lf 59930565173323)) (lf 3375485)) (node (node (lf 14966841503) (lf 1026943871886327852) (lf 14966841503) (lf 14966841503)) (node (lf 129207314768067) (lf 1103489670777962516) (lf 129207314768067) (lf 129207314768067)) (lf 2007269) (lf 15032860683)) (node (node (lf 10994736873683535806474) (lf 1026920777309962294) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6376054807) (lf 1130525563267301412) (lf 6376054807) (lf 6376054807)) (lf 3162383) (lf 819740899860201500)))) (node (node (node (node (lf 1204357) (lf 8412580074508629049372) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 8412670160794827784246) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52233044189211) (lf 1130514568553513002) (lf 52233044189211) (lf 52233044189211)) (lf 3490077)) (node (node (lf 927837191354318986) (lf 128655075131446) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653868811560468630) (lf 8043735284817523802176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930162274341) (lf 8191048000041778364428) (lf 59930162274341) (lf 59930162274341)) (lf 3375445)) (node (node (lf 50031738707987) (lf 819749694074175532) (lf 50031738707987) (lf 50031738707987)) (node (lf 11953868501719538221060) (lf 1053967664244621398) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315693613) (lf 972885284000301124) (lf 7315693613) (lf 7315693613)) (lf 981870486713761803)) (node (node (lf 15101075617) (lf 116553870164020) (lf 15101075617) (lf 15101075617)) (node (lf 16040845519) (lf 134700241387542) (lf 16040845519) (lf 16040845519)) (lf 1693419988264583256) (lf 125359358771211))) (node (node (node (lf 1155205) (lf 1026906483659030556) (lf 1155205) (lf 1155205)) (node (lf 11879702695) (lf 8634112154473037873206) (lf 11879702695) (lf 11879702695)) (node (lf 1126021967331803290) (lf 134703329247300) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309867)) (node (node (lf 12013707411) (lf 125357211287616) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 1053965470992777280) (lf 12684992669) (lf 12684992669)) (node (lf 7449927719) (lf 8781559983183671934988) (lf 7449927719) (lf 7449927719)) (lf 3342687)) (node (node (lf 18143888236557) (lf 1116987273641410604) (lf 18143888236557) (lf 18143888236557)) (node (lf 6912925769) (lf 138000118751274) (lf 6912925769) (lf 6912925769)) (lf 974947) (lf 1835019)) (node (node (lf 15235113123) (lf 981894675969933364) (lf 15235113123) (lf 15235113123)) (node (lf 14295916691) (lf 1130507970409906202) (lf 14295916691) (lf 14295916691)) (lf 7986864191) (lf 125354795368476))) (node (node (node (lf 352267) (lf 100067101294636) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 116554004594746) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610177917086) (lf 1130531062570352702) (lf 122610177917086) (lf 122610177917086)) (lf 3522869)) (node (node (lf 14295474325) (lf 126458065109076) (lf 14295474325) (lf 14295474325)) (node (lf 1581121) (lf 8412697192288196706376) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 909828290133966874) (lf 136904835916005) (lf 136904835916005)) (lf 3506547)) (node (node (lf 846764701413228684) (lf 1008922876306948140) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15638143177) (lf 1130525561656688652) (lf 15638143177) (lf 15638143177)) (lf 2056419) (lf 119852807651339)) (node (node (lf 161635054706722) (lf 1026940568519524404) (lf 161635054706722) (lf 161635054706722)) (node (lf 119311307415701) (lf 1130525562998865952) (lf 119311307415701) (lf 119311307415701)) (lf 3318163) (lf 819740897712701468))) (node (node (node (lf 95118293049477) (lf 14227767348) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716796102272647188) (lf 125359358771258) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15369789635) (lf 1103512765085892696) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 12416458903) (lf 16644833400) (lf 12416458903) (lf 12416458903)) (node (lf 869298094524989600) (lf 1117009263874195540) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61030076801067) (lf 909828290939273254) (lf 61030076801067) (lf 61030076801067)) (lf 3473789)) (node (node (lf 19327623196) (lf 8486529189186280128556) (lf 19327623196) (lf 19327623196)) (node (lf 1654924) (lf 1103500665894404116) (lf 1654924) (lf 1654924)) (lf 8121147495) (lf 136347495383051)) (node (node (lf 129204227498147) (lf 7379562420672666271798) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426882133) (lf 1130496976098770982) (lf 66526426882133) (lf 66526426882133)) (lf 3293455) (lf 8486322014807327686684)))) (node (node (node (node (lf 1335435) (lf 900805693153017884) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 123157516828726) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232909840411) (lf 1130525563669954602) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 1319057) (lf 14227767354) (lf 1319057) (lf 1319057)) (node (lf 16711688377) (lf 8634031095177303195712) (lf 16711688377) (lf 16711688377)) (node (lf 107598678076771388835266596) (lf 7969732107153134878732) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539285)) (node (node (lf 10404369013426299748362) (lf 1008906383632285740) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15369543875) (lf 1035951074228093018) (lf 15369543875) (lf 15369543875)) (node (lf 16040943847) (lf 127555697705040) (lf 16040943847) (lf 16040943847)) (lf 1116978478823964700)) (node (node (lf 2885984291) (lf 125351036928052) (lf 2885984291) (lf 2885984291)) (node (lf 184723389923400) (lf 1103503964563554326) (lf 184723389923400) (lf 184723389923400)) (lf 1121531563521933528) (lf 1117018059967332363))) (node (node (node (lf 10000375941) (lf 1008926173768138780) (lf 10000375941) (lf 10000375941)) (node (lf 12819226795) (lf 981890277923356730) (lf 12819226795) (lf 12819226795)) (node (lf 6241820701) (lf 134704671424600) (lf 6241820701) (lf 6241820701)) (lf 3457325)) (node (node (lf 14161240211) (lf 116561655005256) (lf 14161240211) (lf 14161240211)) (node (lf 4362592315) (lf 8634112159970596012096) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365787996386) (lf 8781650055176219508748) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3424613)) (node (node (lf 18143888187405) (lf 8043645201829859950636) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229559387799618) (lf 1130488178260787212) (lf 1468229559387799618) (lf 1468229559387799618)) (lf 811059) (lf 15704612970)) (node (node (lf 55528894341157) (lf 116554004594740) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933972369429) (lf 1130525562596212762) (lf 48933972369429) (lf 48933972369429)) (lf 210014640652350) (lf 774704901304713244))) (node (node (node (lf 1400971) (lf 116559775957036) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 1035944469373550650) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101313184) (lf 1130522267282505802) (lf 15101313184) (lf 15101313184)) (lf 3522871)) (node (node (lf 1237015) (lf 1835094) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 1035951073020133448) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712016101) (lf 101165807829024) (lf 16712016101) (lf 16712016101)) (lf 3408249)) (node (node (lf 10805829783) (lf 9150539918246993887276) (lf 10805829783) (lf 10805829783)) (node (lf 58829979607107) (lf 1130491477332590612) (lf 58829979607107) (lf 58829979607107)) (lf 1859763) (lf 100059450884107)) (node (node (lf 100067236438178) (lf 126458870415412) (lf 100067236438178) (lf 100067236438178)) (node (lf 1098995421161226388) (lf 1103475378200330276) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3514795) (lf 85767678754844))) (node (node (node (lf 6346382602072256233604) (lf 15301640244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 1053967664244621370) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 1319061) (lf 136354877866086) (lf 1319061) (lf 1319061)) (node (lf 13624713411) (lf 1035951073825439828) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164705535475754) (lf 7969786166841337839658) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3383707)) (node (node (lf 106113677910173) (lf 9150638997438796218412) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436465227) (lf 1130534358286712852) (lf 5436465227) (lf 5436465227)) (lf 974935) (lf 1035933476740448320)) (node (node (lf 1053936882281627786) (lf 1008911881861595190) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 136904298930389) (lf 1130507971215212582) (lf 136904298930389) (lf 136904298930389)) (lf 3211543) (lf 954848888547131420))))) (node (node (node (node (node (lf 155659) (lf 1053928081825677340) (lf 155659) (lf 155659)) (node (lf 59926672416811) (lf 900819986804178998) (lf 59926672416811) (lf 59926672416811)) (node (lf 136904298930377) (lf 1130525563401519142) (lf 136904298930377) (lf 136904298930377)) (lf 3195163)) (node (node (lf 1695889) (lf 105565330604086) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 900825484362317888) (lf 101717107859607) (lf 101717107859607)) (node (lf 57731139264581) (lf 7969660049559096819724) (lf 57731139264581) (lf 57731139264581)) (lf 3195211)) (node (node (lf 1515681) (lf 954857684640104492) (lf 1515681) (lf 1515681)) (node (lf 1017928978064244931) (lf 123159932780630) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 129207851638955) (lf 972878686393663536) (lf 129207851638955) (lf 129207851638955)) (lf 3539327)) (node (node (lf 10805813393) (lf 100061329932340) (lf 10805813393) (lf 10805813393)) (node (lf 6375989323) (lf 1130494776001740822) (lf 6375989323) (lf 6375989323)) (lf 16712130791) (lf 1117009265149542484))) (node (node (node (lf 873787397950750852) (lf 9150485866255372320796) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 103915460010125) (lf 8486484158687564480566) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765561280206010400794) (lf 1130514568956166192) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211559)) (node (node (lf 1812111379) (lf 15704342586) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 1053947873035206720) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099005867797004452) (lf 7969786150348663422988) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490139)) (node (node (lf 711654513434574986) (lf 900814488306401324) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377215173) (lf 8634112174264247173210) (lf 125908377215173) (lf 125908377215173)) (node (lf 1076488969238724782) (lf 972881979022901310) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 475147)) (node (node (lf 11476967587) (lf 981890277923356724) (lf 11476967587) (lf 11476967587)) (node (lf 5839167571) (lf 1130491477735243802) (lf 5839167571) (lf 5839167571)) (lf 2056411) (lf 10469457948))) (node (node (node (lf 13221798021) (lf 1035951070067343388) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 954873077803057210) (lf 1450033) (lf 1450033)) (node (lf 123710025195727) (lf 134706147819630) (lf 123710025195727) (lf 123710025195727)) (lf 3260721)) (node (node (lf 46732801187861) (lf 126457259802696) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691372703) (lf 8634031099575349706824) (lf 106115691372703) (lf 106115691372703)) (node (lf 1108016365720846502) (lf 828753600967917590) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387)) (node (node (lf 86322065875085) (lf 9150449846254446313516) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973352521) (lf 1130500272888872972) (lf 5973352521) (lf 5973352521)) (lf 2007267) (lf 864785690750451723)) (node (node (lf 94569074278532) (lf 1117009263874179124) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933972254741) (lf 1130496975696117792) (lf 48933972254741) (lf 48933972254741)) (lf 3187075) (lf 7822194192156302082076))) (node (node (node (lf 1206988890263601156) (lf 126455380754476) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3959873587) (lf 125351037157434) (lf 3959873587) (lf 3959873587)) (node (lf 7181475939) (lf 134704670638160) (lf 7181475939) (lf 7181475939)) (lf 3506491)) (node (node (lf 10671546515) (lf 15034171482) (lf 10671546515) (lf 10671546515)) (node (lf 106115557171361) (lf 9150620998433449492552) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 855785095276511268) (lf 1925227) (lf 1925227)) (lf 3539321)) (node (node (lf 14966579355) (lf 8412697176895033917484) (lf 14966579355) (lf 14966579355)) (node (lf 14698504387) (lf 1103478675661520916) (lf 14698504387) (lf 14698504387)) (lf 958549) (lf 5771837451)) (node (node (lf 58827831877675) (lf 100061329965110) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973401623) (lf 137999715794980) (lf 5973401623) (lf 5973401623)) (lf 3260685) (lf 819740897981153308)))) (node (node (node (node (lf 548899) (lf 864776896133988380) (lf 548899) (lf 548899)) (node (lf 59926672416805) (lf 954863182332723254) (lf 59926672416805) (lf 59926672416805)) (node (lf 1117015867454554312) (lf 134702523826218) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391773)) (node (node (lf 1433759) (lf 15033876534) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 8633977051981774651456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 59930430971973) (lf 828747003226963980) (lf 59930430971973) (lf 59930430971973)) (lf 3211601)) (node (node (lf 972878685320429716) (lf 1026915279751774252) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 55531042021443) (lf 128657893703766) (lf 55531042021443) (lf 55531042021443)) (node (lf 1126029114627145898) (lf 104465953325118) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 864776894657298443)) (node (node (lf 123705863938193) (lf 1035927976698888244) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449862223) (lf 138001058545686) (lf 7449862223) (lf 7449862223)) (lf 66528440295513) (lf 123159933182042))) (node (node (node (lf 2483200005) (lf 9150539909450900865052) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 1117015865104990262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410684874907) (lf 1130534360165761072) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 3422773267) (lf 12885606464) (lf 3422773267) (lf 3422773267)) (node (lf 1414162721943142426) (lf 8634058116775067467840) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7449944167) (lf 7453340366678639755276) (lf 7449944167) (lf 7449944167)) (lf 3244383)) (node (node (lf 981871590588432522) (lf 1026915279751823404) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 1117021365481701482) (lf 125908377182341) (lf 125908377182341)) (node (lf 1949872) (lf 8560262135479863541828) (lf 1949872) (lf 1949872)) (lf 14227767307)) (node (node (lf 12013854883) (lf 1116998268757737524) (lf 12013854883) (lf 12013854883)) (node (lf 5839151123) (lf 1130500273828397082) (lf 5839151123) (lf 5839151123)) (lf 2056381) (lf 10469687324))) (node (node (node (lf 1138699) (lf 9150611967044938924060) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 1026930672914726970) (lf 106114751783085) (lf 106114751783085)) (node (lf 123160269373598) (lf 1103500668712976446) (lf 123160269373598) (lf 123160269373598)) (lf 3424565)) (node (node (lf 14295408787) (lf 119860995244116) (lf 14295408787) (lf 14295408787)) (node (lf 105565935485086) (lf 1053952271081717832) (lf 105565935485086) (lf 105565935485086)) (node (lf 66527500755017) (lf 8560262110191096102934) (lf 66527500755017) (lf 66527500755017)) (lf 3359091)) (node (node (lf 103914386137229) (lf 8412616112101741101100) (lf 103914386137229) (lf 103914386137229)) (node (lf 128107668906181) (lf 134699570298892) (lf 128107668906181) (lf 128107668906181)) (lf 2023651) (lf 3892740107)) (node (node (lf 1368103) (lf 126450683002932) (lf 1368103) (lf 1368103)) (node (lf 102762974708232082422267924) (lf 1130514567882424352) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3260675) (lf 8412490002516081475612))) (node (node (node (lf 95118293082253) (lf 475188) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 1026940568519524410) (lf 29140480991253) (lf 29140480991253)) (node (lf 6913024035) (lf 1103503968992739416) (lf 6913024035) (lf 6913024035)) (lf 3375425)) (node (node (lf 1237141) (lf 15302656100) (lf 1237141) (lf 1237141)) (node (lf 869299194305118368) (lf 1026937269984608340) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930565173291) (lf 8560262117887677497380) (lf 59930565173291) (lf 59930565173291)) (lf 3391869)) (node (node (lf 8191210140627843104918) (lf 1035951071141085228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634058124478159274122) (lf 1130514567077117972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007253) (lf 125351036928011)) (node (node (lf 10994736881380117200906) (lf 1035927976698921014) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 103367511432038939215151126) (lf 1103509463061299236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535) (lf 8043600157037493141532)))) (node (node (node (node (lf 1335429) (lf 8486367050803601473564) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 8486457137089800208438) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133398212635) (lf 138000118448170) (lf 51133398212635) (lf 51133398212635)) (lf 3522845)) (node (node (lf 1187981) (lf 136351656640566) (lf 1187981) (lf 1187981)) (node (lf 12953526455) (lf 1008922877649125440) (lf 12953526455) (lf 12953526455)) (node (lf 107598678076773038304280644) (lf 8781343810401557757964) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391829)) (node (node (lf 10404224881745549475850) (lf 7379517379178834346028) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13490495683) (lf 1117018059967332438) (lf 13490495683) (lf 13490495683)) (node (lf 1957999) (lf 1044942878038360132) (lf 1957999) (lf 1957999)) (lf 1026906483658555403)) (node (node (lf 123708011454609) (lf 5771837492) (lf 123708011454609) (lf 123708011454609)) (node (lf 130856783569098) (lf 137998776270870) (lf 130856783569098) (lf 130856783569098)) (lf 1693419988130267224) (lf 128657893703691))) (node (node (node (lf 1220741) (lf 1035913683047989276) (lf 1220741) (lf 1220741)) (node (lf 12819243183) (lf 900825483422728250) (lf 12819243183) (lf 12819243183)) (node (lf 1126020317460381850) (lf 138002266783818) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326251)) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (node (lf 105565801250972) (lf 1117015865776078912) (lf 105565801250972) (lf 105565801250972)) (node (lf 131407277777063) (lf 8191327223218675843084) (lf 131407277777063) (lf 131407277777063)) (lf 3514795)) (node (node (lf 51129505521691) (lf 7379562415175108132908) (lf 51129505521691) (lf 51129505521691)) (node (lf 1468220762757857346) (lf 138001460928574) (lf 1468220762757857346) (lf 1468220762757857346)) (lf 974931) (lf 15301640203)) (node (node (lf 8338730055520019054755) (lf 123158724673588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569923) (lf 1130514567479771162) (lf 14698569923) (lf 14698569923)) (lf 7986733119) (lf 126454307012636))) (node (node (node (lf 614411) (lf 11543199788) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 981901273039798330) (lf 12953460909) (lf 12953460909)) (node (lf 123710025179297) (lf 1130534361105285182) (lf 123710025179297) (lf 123710025179297)) (lf 3359031)) (node (node (lf 14295408773) (lf 128657088397396) (lf 14295408773) (lf 14295408773)) (node (lf 35738356162593) (lf 8634058121173113978952) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608659657) (lf 7453340374375221149722) (lf 128108608659657) (lf 128108608659657)) (lf 3539315)) (node (node (lf 846763051944411276) (lf 8412670155297269645356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127557845983428) (lf 1130534357749841932) (lf 127557845983428) (lf 127557845983428)) (lf 2056403) (lf 125351036878859)) (node (node (lf 1324114369164140578) (lf 1035947767908483124) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1098997070630109380) (lf 1130531060557086752) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326211) (lf 85765799706652))) (node (node (node (lf 10537246853) (lf 704564) (lf 10537246853) (lf 10537246853)) (node (lf 1387172460461588500) (lf 126458870415418) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15369789603) (lf 1130534362850115672) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 1515671) (lf 126459138850916) (lf 1515671) (lf 1515671)) (node (lf 565315) (lf 1008926177526235220) (lf 565315) (lf 565315)) (node (lf 61030076604459) (lf 101166210482214) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 158333969637404) (lf 8634103141776224976940) (lf 158333969637404) (lf 158333969637404)) (node (lf 13557596300) (lf 1130525562193559572) (lf 13557596300) (lf 13557596300)) (lf 8121147479) (lf 105558888153099)) (node (node (lf 783720904639398026) (lf 7822284278442500816950) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426882121) (lf 1130500274633703462) (lf 66526426882121) (lf 66526426882121)) (lf 3326223) (lf 8633895967397272535068)))) (node (node (node (node (lf 1597579) (lf 8043681221830785957916) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 1026920777310191670) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033349713947) (lf 1103509463463952426) (lf 50033349713947) (lf 50033349713947)) (lf 3277089)) (node (node (lf 1450129) (lf 704570) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 9150539929242110165056) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304034852) (lf 828753600296828940) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359063)) (node (node (lf 87421711769747) (lf 8412535047308448284716) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182403) (lf 1053965472737607770) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040943823) (lf 1044953873154637912) (lf 16040943823) (lf 16040943823)) (lf 11543085067)) (node (node (lf 2886000675) (lf 136347495383092) (lf 2886000675) (lf 2886000675)) (node (lf 22549241934) (lf 1130525562327777302) (lf 22549241934) (lf 22549241934)) (lf 1121531563521933496) (lf 1117021358502264843))) (node (node (node (lf 11074117765) (lf 8412697168098940895260) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 123158187737146) (lf 16040452267) (lf 16040452267)) (node (lf 1567303803656110108) (lf 134705074077790) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3522861)) (node (node (lf 7748434236364146507923) (lf 13422477384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 9150620994035402981440) (lf 4362592311) (lf 4362592311)) (node (lf 9076870068535266394278) (lf 828747003763834900) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381)) (node (node (lf 10477894764999764770828) (lf 1008911881190506540) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1646665) (lf 1130491476795719692) (lf 1646665) (lf 1646665)) (lf 679987) (lf 16643981323)) (node (node (lf 55528894275589) (lf 981901273039798324) (lf 55528894275589) (lf 55528894275589)) (node (lf 51132995625029) (lf 1130531060154433562) (lf 51132995625029) (lf 51132995625029)) (lf 210014640521278) (lf 6715389547731715719196))) (node (node (node (lf 1663115) (lf 11543429164) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 1053958868151468090) (lf 1466419) (lf 1466419)) (node (lf 123709958062240) (lf 1130525565817438282) (lf 123709958062240) (lf 123709958062240)) (lf 3359035)) (node (node (lf 152835740327954) (lf 15301640278) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115691389105) (lf 1053965471529648200) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241481) (lf 972878685319921696) (lf 15638241481) (lf 15638241481)) (lf 3424633)) (node (node (lf 12819112095) (lf 123156845740076) (lf 12819112095) (lf 12819112095)) (node (lf 12175256455500754599946) (lf 1103472078591655956) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1728691) (lf 864791188308672523)) (node (node (lf 126455515504802) (lf 136354475212852) (lf 126455515504802) (lf 126455515504802)) (node (lf 1098997070629994644) (lf 1130496975964553252) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3547567) (lf 981870486713958428))) (node (node (node (lf 18120032266) (lf 15435874356) (lf 18120032266) (lf 18120032266)) (node (lf 11437512784544503578646) (lf 1117018059967332410) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772442819) (lf 1130534363923857512) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 14563942549) (lf 136355146301546) (lf 14563942549) (lf 14563942549)) (node (lf 14161584323) (lf 1117015867118256212) (lf 14161584323) (lf 14161584323)) (node (lf 13355938164705535279146) (lf 972878685991010346) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408255)) (node (node (lf 123705863954589) (lf 100059450884148) (lf 123705863954589) (lf 123705863954589)) (node (lf 663631) (lf 1130488178931875862) (lf 663631) (lf 663631)) (lf 974903) (lf 1117002666804314123)) (node (node (lf 1053937981793255562) (lf 8412580088802280210486) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101272277) (lf 1130514568285077542) (lf 15101272277) (lf 15101272277)) (lf 3227927) (lf 981870486714007580))))))
set_option maxRecDepth 524288 in
private def p26568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1540b68c7d071601fc2f885cd0c52376413c8d43059517462e8860101bd1c861428bf31816066c5ab805903d208042d785a5048e08a411e81ff004237945e080530e4208f45ab80591bee0dec1c5809502da31f2390c07f049217c416a85cd059618a413c81d2850b2d5c0f48201043a088c6118c2f00aa0a140b68c7d071601fc2f885cd0c521c8460582491bb20b5413c82ca850b0a140988ddd17823124083810117b204cc5be47218482069449781dc828b05146ee4285850a2f640838c48850b375c13c8c49050a2e943908de69baf37b40498b5703d2087461180550b4e0b2c16a81730c32171c2f6807f0716375a6f6c17116ae07a411185af05a60b3c14b82f496af2d5c0f48dfd05c62f640288e0102da059463e8bc1026a37b26f3c0df1bce17ea700c1e91bfa08dc6a182ce9bff1bac3034dfd8b5e16946fcc22d0462017411e8df89bef07a42d785a50102020c04282cf04aa37dc1168dfb846237e60d381fe9bef01cc0f44df3868237ca6fac39108a919f6374867c9be70dfc6f8c07f1b5a17b26f7c6eb0bdd0b8e0af823705c60b3a0f4c1e91891370e2d78dc29ba305cc03f8dd10c3137762d38dcf80b604aa59ccb39026a01645ab41e99bba373c0f48c2f05be0b3c6f1c08304b9373e0af82e1059d07a60e68c2303d2080c5f9820516ae00fc02c8ddd0b4e2f646f1813100fa020c6e4812b04f20a141418bc1174a302c055819f1b9d378e02a8de302da31f46f6c38b1bd701fc6f4c5ed1bcf171c30c81749bc70b3c16a8de29bcb05944bb4ddd83d207346118085011608dc6178203040a2fcc5ab803f00fa04c46ee82cb05aa0b845ec8de382e6187c2e88647049937760e68c2303d208dc617820317e608145ab82411816067c0478279050a2e9401f81c7004225dc5e080ab1b9f037c6e5c1d30c571804365862a8bf3186c37585f89acf1bf43674d4385be31220e6c5a500ba0732390c0a30156350a25fc05f1acd0b362ea862c83d3169c43081e902da372c63e41e98b4a21a442b87211bba308c0f482cd097e1444233871f0b4e218415c8dcf05960b3c13c82411816074c31485cd0be201fc1c5835b0b8213ec6f0c6ff0d871bc43614dcf98920b5438f82df185e373c6364ddf8c5a01fc2ea85f49bab169c6ea4ddd8b4a073611e81fa8393072400b81cc9bb7016c6ea4dd9833e074a6ebc45518f9375605c812e849309246e9c07f0c82374637485ec9b9f092432085c70bda37361bf807e967304c4099813516fa2d5c3a6c03d00f90b361668b3905721d3411b886b0bb21324296474d8e9a0b4c0b68c7d0b4e21846e5c44310bd3726041808505a537060d281dc859b0b343a6c52b09be37043a64dc7888211726e0cdc11b8b16bc026810d0212020c6e1c085013e0bd41674dc18aaa151401c803b095136fe2b985bd1b5334fc2c84d4392ee2f0263bc5bd0bc31bec2f089618dda16b23a6c74d12c125de2d3897580b604ba4b0cc77174a0f9c42f45d98ae6350a25fc2b9097e25e42b985bd0df6178436d85d8925f0a0c624474d850a31222ecc5731672164c277c4c90a5512fe4b6840b097e15342a28da8897f12fc4bc82cd85960a7462442cb859a023c16544bf8e9a16944bb85a712ce24bc48f82b90afe16f437d85e10dda1bfc2ec86d109de090436d8b390aaa15344b08975097e13242c944ef84ce16940fd82d3184605b40b28c7d1782105420d84ee92c30ae448f857f0b7a1bfc2ec86d1125e099c2d389670b4a25dc59c846b0a820eac4b04dbd8b4a09142938091059d19762b7832107ad177e2ef865c9b2b365432f41b1835e06c42b04dbb8ad60a742d045dd8bba1b926dcc2b31b6f15bc2d94db580e20de26d9c5730b7d36466c8865e9b631b74326c6f10c99176e36f85db0ce60b626d7c24705b136b62e3868d073936ae2b58da9853616826cec16d1b3a0b3a6d3c5890ad60a642d04d8f8ad6363a0d5c1ab004d36962f0866e9b4715fc2df4da185b609fc6cfc66f0caf1bf432b4d9d8126114a6cdc40d1b153666271852a8c9f193c16d85db0ce5365e37d8d958dfa192a6c9c2731ad316b46b4864e8b2b158c2ca46d38da6150234cc6e10d311a8637e86a09b231bf436d4d8f89b216726c6c0a104b9362e2b584e30b3936260c884609b0f176c32d827e8d3f1bf434f4d858dc2193a6c1c25b04a602526c0c5290b3935fe2aa85471aa907e611d81f89afb0ca41b94679862a004433c86e90b8935ee1b58372894b15b42524d798afe0afc13e4d778ace0fcc1d383ca9aeb0ac42d94d73800a00041bf834707ce0cdc0708d718d0235be36586009adb02340134d6b8b5a1af46b4c6e10de506ae0d481ab0ac1359e1c8836e9acb14ac29982391ac70e5404a4d6186fa0e7a2d1c56b0b45357e04f804c9abb0d4c026444f873619f4374868c8897113c048844a9ab716b416c86ef0de219c2277c5630af216b427785409ab30ad42d94d578aae15246aac2b30b65354e21085ad0d42354637e86ec9a9f08fc0fd4d4d835a07da6a5c5630b2612646a4c6dd0d771bc435d4d478aae15242d94d458ac615cc26184c70992145c6a1c5931a8316f469fc6db1a7b1bf437d4d3b8ac615e42ca43b587660ed40134d3984ce0aec15441e3835a08ec0f14d378756108269acaa307ee2a2a699ca1d07ee28222c8c5630b21) (q (ReplayFast.packedGroup 6 0x1e445938a71012a08cc609825103ce25a277dc25703f53be637586869def017411980949deb096404a4b4397ea315c5a14ef38dd61a1c1af4ef19696315c6094b6598ae0dd2058c5590a9a02c407680fb051902c6049808d00a6169401080a3016207fc08e8119054a2d92324c07f0c920382777c24306770dfc2d28527095a0cea776c5a70b4a0dbe02f836e9dd713dc4f84ee9846a025275ac5550a9a169475a435d8c0e18bc343835c9dcf090c773435d80a60d72773c5271dcb12dc2994eb584723ad2771c1ff03323aca770c38506fe316a76fc5a71dbb0e5422a45f780fe17b4374868d0bed3b6e6038c7d1db315542a685a5098e3a2e25a8a8098af08cc74541e983d2315a76bc37d1be13b565a6822d1d8308147604ed380ba169411f81ff004a169c1c9836e9da33b3c6324ec99d92304a767c5b918bd3b365cf841d172531b61be8c6c86bb003c1ae4ec99d92308a5b2cbc702662d92765c4d303950b0e0f0825d04f20b541614e2981ea38a45e045f7874231a2227c5f700fd0cee227833a86c3113c19c435d89ee0d82007c2a5001a003c08e835d03dd3b262dc8c1c9d8f0fb40724ec5871a0e146324ec398a605ac5c84ec185ae0a944924ebf833e3aca75ec41d054a29b275dcbb5174e2ebc341c2d70d053ae61be807e9d6b3ad42934eb78122169404785270aaa153475ac52909853ace6ef81d49d631bc436885409d5f0af44424ead857e279a74fc2bf1d3d3aae2d389fb058228f2754c443147505e62fd86e90c3205e2753c25705e13a9615282c29c77023c04485a50332067c71d4ea3895a149a750c6cb0c3e05d274dc5f300fd093616b824c97af3a6c5eb4e9f8b4e0af44f44e9d8b72308a74dc52917b13a661f680e09d2f0e1c03f4609925e18226d2cda5148937be008807f1bde172274ac6b30c693a4e11c85269d233a445e04e81834e3a02748c2a5184519ee36c867a9d1f07240e58e8d834e08b2342c66d0d093a2e02c85a5043607ea701ce0300fd3a263758e878bde01fa742c2390a552d6e2d38b5b01be016c051812c9cbb017472e4e839cbe0b72740c5a500ba085c0fe4e7f84ae08b22e6c1a50b9939f605580de9cf70a940f54e798142056c4bb802117e6016c2ac854d05c60a5411a81df1ce6025273bc07b045d39d602a81ea9c93158c7244e738a4614aa095c05b0b5e169c11a825d0106026c0958e7192ee02cc0ac4e6f80b616bc2d38015008600fc096812f02b60562736c2bd05b139762d28e5c9cd71bfc734c6f10cc118ce36586329cc7169c7314e458b4a3912733c6930cda17aa732c09b04460972731c4610895383602c809b04463832730c19508c1397e36f86729cbb06b411d81fe9cb708d40ee4e598b26395e2d686dd0de21bba72ac015006a05640964e538b5e03f4728c10105dd17762ee869a9c9f08d46e04e4d83161182725c2d31c8f08dc7234e498ae6164a723c2450a5d390e02d85a7025e04ac2d78021002a02cc72181c69c8b0f94220845b161d390e11181589c7b1bfc351c6f10d4538be49786308e7b145c29642e18886314a07ac5a51c5e229c07a88b9057a05c416d8e3d0ce103d671780f50e7a2ed41708bb28e7b38bc2d385a50e7a056c0c4812a81eb03d406e85a5114e15642a682b90582225414b828e8dbf1b8436f45f58bea01fa720cbb517e62e4207ace2f1c8203d42d28e2f0e7a169c5bf815b025616940c588f29c5f169445385af1c5e0ae415e82c11172225414b82ee9c832e3c5f98bb29c5f169445385a711d6238c2be84430b7e1bfc37886611c5d1a5e37886969c7b1bc43308e3c9c7f15a413182729c7b169471788a69c7707fc6094da585aa169471d82c10b4a0af4501465f85b2369432f4e3b857e27c271cc26304e138d602d85a51c6938de0b282d29c6b07f40fd8021011e25da719c4cb1a952fce0b18bf2828f016c2d380b3028e04b2718c26705820aaa0a5c099029538be1558263110138b637e86fb1b6538ae2b182630556197c37e86db0b2538a65d684f7176d370e041809d1b85389e12385329c4b025c7004e238166379270ac5691c293886123852e9c2b098c70a4b5b81be02ac0528b5a9c3f07b470ec07f1bde18ba70dc19f096a075a70cc6d90c51385e106820517bd039603f864901c938561388d950555384e37e865e9c2315a41388db10b25190e31786430495383e25a8bfe8bcb1bac2f24dd39ba6092a6a8c5410b5a354436745e18bc216fa6b3c4990d7315046b386b89c1b00fc03e462780aa067c6ea81ed0c4e382e375862e9c13064417a4e07826a381603f80651c0717b437485e29c03016401a807c9bef16bc0798ded81de054a6f3c5af006a00dc0ab4dd98be201fa6ebc6d90cfd1a0e6e9824c8b8f171c2f6807e8c5b18b435986828bab17541254dd5833e075219ec2fb07da0cf26a1c5a708a92fce02d8dd48c871bac3214b578c9201fa2e8c5d100fd24be36c85fe8c9317fc36c85f08ba317442f945d58baa19223a6c05300aa2eb20a5c05902961d32390c6e90bf51736120828303b90a16365860a83d316bc2d281e916ae016414285cd04821c8411481ad03fd1c862e68c4905be0a0c16545cd850a2fcc605819b16ae01646fb81e90e4230bc11b821b184601542e682d304f2074c31486d90be202541bd807e8b9b07a45ab821b1846) (ReplayFast.packedGroup 6 0x2ce422e81d3178a037460341d380a616dc2f886d90c5216bc17885590a9a093414a8e9f0542074a126c0530b6e17b43748641049a107407b85b4849b09345ea4b398b4e30b420e845d166b2aa415e8a6c822f169408b8091011e149c04180b1164e0dd2599c03514352c9e01a8a358a66286e26d804c822f02c408b8a1b144f041c61b4a1b982a0a9461385af0b4e0bc45e782d71dba221e2d38a3d1d52317a428cc15184e16bc76a47918b5e041c176478f8f1e30b2209c0f7052907ae2d7822d02aa07ac15284130f2210745ea8ec116a91e462d38a3d12560b5c1028b3e8827169c5e48b47185a04d420e87fe83d7169c6068b45178e307409a82d7083a204208bc11703d6041c5fd41eb822e2fd415280b117ee16bc2d382f1178a0b5c51e841d1dba301a08bc0b108263b7c1ba8791054a067c3c78c6906fa0274029807f0bde1bac303862f03d60804700814b02622ddc05381168f2330743c7c41d020e16d62d785590a9a0a341768e9e882702c42d785a705e20dd476e809700a6104c152819f0b6e17bc37586070c5e07ac1008e010b6a04c408d811701563b322dbceb91d2e31a22dac0970b5e37b4700441388ba169c6068bc7183a037616b841d155102c62d280b10112023c06e8bb5176e015c2da8e2917823a0462b81fb07122ea459e8201082516d65d58bb700ae024404780890b4a149c5dc84ad06fa3b8c5db8bb906fa023c04885a50a4e12b402b8bab175a067c03f85f117661b6431480f703ae09ec5bf44e9820e30ca20bc4f71b490d7675788868547102423040dd80a602c40488eb51d8a0a8c6258bfd03d238ec17d80dd172202ac1ae84f718263bc47408be3005a37ba1aec54d17fa024475a81e9096a155426385af0b4a2c9c540841d0226314c4288c3302c204040a940dd97fa024475a81e9096a15342aa84c70b5e169c06e815d1d862f3420e8b2709ee304c7788c57026a055442042a38a9a02c40488eb50aaa131c04780890ab216941518bff18ca383c1ae8295172609ec4f782a5057a305477d8a0086bb05ac76742a38162024475a854d0aaa131c76280530ab2105c14a837500c2315c2da82a309d20d745a144e984f613a41528b888547169415182a51dd516d62a68555098e3b140298c0b174a3a4413d80ab13de0394258833518fe278c20fc35306e5105e05880911d6a3b1402985af0ab215340ae816b16fa3b2474080f7051a0bbc74f841d17da2f5462b8b55005a381a058cb650161104e01680679c06019a150c41d1d9a09ec60340b188260a8471480b1189607a427b8b27083a314c619810d020e398a058c54d0542155426384131c5215640588295054a105c5ff8b9318ca383c13d89ee882f104c1508e290ab2153405882950e9a105c20f8d4289e71f9c15f87f889d3169413d8ba5185e3a2a20fc2a51d8a107c274835d181513a613d8ba5185e3b6220fc0870a9a155426385a513e227bc27b8c0b09620dd41b98c7f006a357220bc2a50ab2153414a8b7d18e2107478b8c7c88270a8471485590a9a02c414a8c13182a2fd45c4827b0547308c59a85a70aaa15342d284c71d8e27bc5138a350546107c20b85b509e613a46a842a18ab2153405882950f1e2ed45db8bad17562dfc13d80f509f213c459985a71e2a2ef41f689e7143616dc15084128f1f02c43c785590a9a0a543a685a71e2a1e446258c5317220fb420e88da8f233c5475a82a50f2231c47668b3917fe317c13d83ed13cd31c674f81951e012ce6766841d180e09ec4f383e7021231c23c8c37b08ba3c04766879101562ffc7558c5e8f230dec20e8ecd180e02ac786478f8ab2153414a8c13182a2fd45c4827b1712169c78a8c1d07da107450d40b18f1e02c47148b390f212f662d385a508ba2c7a3c8c0f30a9a1554263809f0b5e16945ec8c4b17fa07a43c884b509ee2a040898ded10a12f662d38bd918ca16e47874bd98b4e11545bec2a516fa13dc2dc8eda96fb306c63e4b3981e62ce407b8c369673153405885550e9a1e3c26385a516722ff40f484b509ee2c9c54081131bee214259cc2a506f60d741bd808718162f640cf807f0bde1bac303862f03d6080459c8117014e03bc5be435d9d120d7278bc4f71db502c607980b11d69306e152845d083a3c023c7c78f0e9a3054611838900fe308c1c485f10db219fc17d8ec7182e0ce41a380f918351e3e0798239013e2eb460a85a701623b7c04a845d183a10743c740b1872a0dec3a6807f0bda1ba434680b11e2e3c641cf8bb89e3b10746204f1986f601fc2f786eb0c5e181c2f686e90d1a0e54043823904ba14a41008f19054a313462a8f1b86920e8278cc1eb0016067c08e8bff083a301a78bc5af01ee0bba058c5f30d961ac42f786eb0c0e0dec6098c15175a307420e844507c602c460d4f15872a3ad2789c37d17713c461ca8ee69e1f115462f4c6d871231b2785c2d702e530be7858ba48833309c60684f7185d104e20c84131aa13c3613d85d09e1713dc5c44ec7984612d45fa4eab84f63b1a593cbfd03d2169c2aa854d0b4a131c25a8b269d3f3a7c7554f099da63b82773c5a51dcd3c1e61683ed17153c1615288a09de70bec03f8ef30bdd3c0e02c805f06e93c062d38a6c9dff11742d38b8907da2c1a77ec2fb06bd29c62b185d88f2307a45fe85a70aaa15342d284b5098e))) (q (q (ReplayFast.packedGroup 6 0x5140f58091016201ec1c28b5b0bf6180437486cb0d1a1a041cc85a50a4e12b41c2833d18d107ae03d8ddc828b2fcc2d781591bba02440588b5716b502c62d3846108962e5c5cd8b9f07c60cea000c003000200a60ad814506e9000600180011896047404f804d067e015c76b8c4c801f0df41cd400180062fcc2ac854d052a047404f811101ea016c2d785a70b4a013419f800f1c6a315c11981ff0402008409681591ca604040008c36801f000c0078029016215542ac81b70a56027c08e804d17e6016c2aa855706aa0d4c08783070166009a08ec037023902c604f8039016214aa08ec05b0b5e169c72a4029820200a404f811c83af107c29540298b5e05646ee8167022203d45f9805b0b5e169c0ac812d01463b4402b8c2f18da01fc2f886d90bfe037c13d8bf509ee302a007cb65001d000602b8000801f08e40018bf30ab2153414a809f0b5e00a400782ef04ba08bc0a38035021e074e026817986a20dca007c5450a9a04340078d81053d003e0808bf305aa003c5ff8bcf17262dbc13d8067814a05e406f400f8aaa15640db809f0472003c02a8bf306ea00d4026833f0a520dcc18b8eb5070a35b405181d300aa2e1c5d1819f09623aca014c0290005000674f835b171e01fc0e985ed00021ba4033868d073a2d420e9c07f0bda17c437486d90d1a17fc1ce80df04f63002014ceb71c85003e5f98c1517ea2e2460b805704f60df403f85f10db217fc31480df0b4a028c005897703ae024475140038052000c5db8385001e092472e874d1d75003e0018bb70052397471483850e9a14a45dc800f177d000e0e98c33020e000a0e9c1eb0586000c01485590a9a0d8408380f3051e105c0e98c48882f090c2ac854d051e3b940f0436180061e44161c0030ab2153427481eb01e6041c1478c490586074e0e98c368587000c0838c370052000c72e81eb0ab215342d78361058608bc07980a1020e0a3c72d819900b20604774837b082d0b0e05082350ab2153412e84f105d6005c1618e5a86c3041c1b044f185d6028411a85590a9a03cc14781811cb6078400e8a1b1ce63ba2274c003144e00a42948003014208d42ac854d070a07ac1ba805901e6041c1478e5b03c2066420b8e9f1ce602540b08f1c882f000c08380291cba1d342d381950312112c70082011cf618d4359868b1e3a3bf21b0c5590a9a393c161c0f3051d07ae01480031cba041c608400383d6312c0148e5d0e9a000c297838500fe17bc375868705f63b9c1ca8c53083a0d7a0f5c5af00060bc40148e5d0b4a07ac6138bcf182a214416b82a5006a025c52288871e22319428c8a43143614b2153c1a5039507ae00181eb0a5d0a86041808708a907ae01480030b5e0bc472e8ee7010e0e540f58035016214ca001c003013e0dd408ec52b006a02c620f804c800702c401482350b4a0e542938529095a000c6258385189a047462a4003805214a472e874d0006316c631824d86fe003e1a48df0800700a411a85a501620e5429384ad0a5239743a6809f001e09740f78201070a01fc2f786eb0c5e39ec001819d00ce09345f3822316a109361c2807f0bda1ba43468d6083df0e1472e81ef182d003e01483851cba1d342d2823501620e542948527095a0b54126809f00fe17bc2f885f30dd61b6436586070c5e19fc335800f1d4a09e472d8017009a0cfc19c424d9cba305c77081ef984204761a482fb06c102c60148e5d0e9a02c46258c53083a314c1c38ef2816300a472e80b1182a0a9462f85a708ba29b42218a64816300a411a8e5d0e9a047404f8e5d016214ac01c81a51436077a058c1ef06fa02c20f7cc691836305a058c45d0162093463e8c1d054a13dc0ce8e1d03dd093660d8e9c823b00a411a8e5d0e9a027c1c2824d04ba080429482a1187601fc2f786eb0c5e181c2f686e90d1a310420e811d1e363082150c235013e09741008e5d08ba01fc2f685ef0dd21bac34686070c5e0a846348c17083a04761528e7b00160472150c2a11e3631ea150ce5d083a3a7c1438f01054a3bfa126c385013e39743a685a70a52095c1268c69182e1074782424d80fe17cc365866b0be21b6433f85ef0dd618bc303845d0b4e093420e88e6849b08d472e8c1d18f60a9400782c3095a0d2419c40b18b4e2f7c75e8bec805302c40148249820e2eca058c029176e02c45d78ba7176a3c4c02b868281bb01746a7402981ba13a406e80b1189614bc014824880d708fc2934029872a30945e680530b4a313475c85ed0dd2178c6a1808f0106149c2998b3314362d2c0148039026a01ac08b8e1684932f340298c53070e01fc2f986cb0d6217b437486ab083a145c59b85a708ba2f6453684450afa16f437d86ff0dfa1bc437686610da20924154826313a5092627884f9054e16b42a08137074e10fa0e9c5a5054a105a08bc05d0b5e16946fd81fa81bb02c429780dd022e074c51341178b5e02c42d2811700ba08fc0fd81ff034e08c406e809901222c9c29341d38b5e02c42d2811700ba08fc0fd81ff034e08c406e809900a63c2404a83950f1e08fc2d2805d03f608046e940dd822e08fc2d2805d03f60804058805301ba309c5e782d71e12092206ec0b10b4a045c02e823f03fe037404180910a4e005c51a40dd8b5e169402e823f03f607fc0d38231033203741ca8097012903762d782f10b4e) (ReplayFast.packedGroup 6 0x119c280469b8752109a349c23d1c6d1a2e00a81c68d0f0dbc17e83788cff00ac33b80b10e42178a33bc13d00c519d62b681ca8cdb11e40f5466b82c602e409346698812117a330c09f0cb700ec6ae4655824e373c05e835a828b12040a240e584f6372c072464385d216ca0a7c225029e389231fcd6904e918a609e862885cb0b942d9463d88e6129231cc23904b90e0e1c18df08c6b08942d9463382da18922e5c19d03da172c0e0462f85ee0cda316c51f012918a60ba80650bca186a312c2451ac5188e239839c8c3f098c15443a38a1e0e8a30cc025039510d60708d6f0869185e0428083059d18562b585b28c13038430481188c1f00fc04c8227029b053403e460b864635fc25246078056179e0318ea10bcd180628483018b920b6a17fc30105fe15822ffc203033a190c0f645cb8b9618c2149c14f0b650a2e1458553052517ee31683388bef15e471545f380aa39ea1d0c381074117c602181c68937159424d449d8aca12720f6c05503d90466029811880c70144031411b80a6046a1afc05706bd0196028806480d3014403442758ad209d2139c56904e509de2b48276879f159c1e743d38ace0f4a1e8c56707a10f362b383cc84e315a413845938ac6164a2cbc5630b2d0f2e2b383ca893f159424f44978aca125a24cc565093117be37086d28bdb1b8432d45d78dc21af227bc6f109ed174e37886388b9f1bc430744338db210ca2e5c6d90c45107e374841e8b9319dc33a45c58cee19a22dbc6770ca916d633b863e8b5b19dc30b45a18d6e1a9a2cfc6b70d35167635b86148ab31b3436345458d9a1afa253c6fd094d10fe336843e8a8319b435a450f8cda1a4a286c6b30c49142e365861e88631bac21845098df216b227cc6f70b5913de37785ac89e31bd42d644e98de616b2255c6d70a8112a636a8540894f1b3c2a0443f8d5a10fa008c5d7002110de2e98010886b173c00844338b960042218c5c90021107e2e28010883315a471c41f980ba07e220bc56d094d0f7e2d2850a83ff01740ff41f780ba07da0fdc05d03f50f7602e8d4c83fb01740fe43db8ad616721ecc56f07b10f5e2d38432873b169428743998b4e10d21b0c5a7086d0d6e2d3843080fb016403e433d8ada12aa19dc56d09510c1e2b783de85af15bc1ed42c38ade0f5a124c56f07b907be2d2850c83d7169428441d38ad6167a0bcc56b0b4104a602d8128824f016c093412d80b604b20b9c5871b1d051e01c8d5e828b11fc013412f8d9a18f2095c2b10451047611385b281cb09ec73e407f8d1a0e7a033c16108a900a6319860a800715342634001800600a4001811d00022fcc0338083009a0dd40a38179021d019e001811d00022fcc02d85af0b4e377409780b302b2043c04b81d28003041c001811100fe16bc00082f100062fcc0338c27179e2e4c08082d7021a3174072816718be116c1f28aa281cb31745f98b9316de02945e78ddd026205cc30e86d90bfe03841f28e6318bd019e00080670b5e0bc40018101021a04ac072808f02ce0e140a28b5d17a62f5405283e50491051622d81eb05ae015c02d85a7028a04b40988dd083d730ac61683e515460af453241458042028c0ee827903d6037a072c0030b5e04ac02d85a71bba04bc0ac80a3012e051407281ef049303840f5c6010d9617cc0f541ef97a60f947318bd4828b0dec04a824318d903960018ddd026204ac02b80e505ae3742072c0030b5e37740ac80970b4e016c09780a30042015c0008e5d17e630ac07284191c8a398c61640e5848602540ee839504f23c1c072412b80ae000400183850255019e001811100ce01fe7208c4b0202015c5b580a5021a314403f8ddd02ce314c1c583e50c9101fe5e68131189a015c6f48eb880cf000c5f9800100fe2ffc6138bcf1726040413d82d700ce2dba03fc00317e615642a682950b5e00041788e9f022203d402b835b0256051404181ef00fd0516001800117e615642a682950b5e0bc474f811101ea0d6c080810d023a013419f8057025607ac2f685f10dd21b6434685ff03de059c1248131028a02941cd8b728493016c2d3812d16b6028c13d80e1180a0f9460341ef80b6169c6ee812f0262028c0a241eb80ae01fa0a2c5ed0be21ba436c86190bfe037c13d8bf71e162f12095cbf317021a0c5c540b1814a037a000c001046a000c02d85a70162056c050812f0042005472d81df143639e2058c001000602c46258c330222390408e809f02022dac052804d067e39746098c4d06fa04ac07a8e5b09ee00840f489770122059c62983ed1ddd04ae13c80df1b5a17ea058c0011cba000c5f985af0ab2153405882ef051e04ac7278e5b045e005c04d804d067e30dc08880f51d3e015c1ad8df1187502c60018001028a396c010897702ce2fcc08880f5002e020c08681010122016c2d3812d046a0784256845d01622e4c62e8c5f07ca28741608a64816304c472e81eb00ae16bc0ac8bf3009a0cfc09882350a520e1405881ef00f617dc02b845d1bd62f4c1f28a6503ce257a0a2c00100062fcc13c8101028a2e4c5b780a501be180436585f31cba305402a8dcd18b5075e2498b0c828b027c001811d009a05140eb41eb8a5613240f58bc709ee2f5a0f5cc6d00ae37aa0a2c003023a000404f810d052e0404026833f04f2169c2308bf308960e1402b82350256)) (q (ReplayFast.packedGroup 6 0x105a281c46b0a32140a777c2bd14fd3bae1888d769dcf138c2994ee5880e1162372c0c70dc93b8e191833a8dcb15dc3724ee1808e0de276fc32506f13b6e2db82729db30fd46fb4dd19ba234ea6fbc261018e37dc69d4ed78ae615f44e84ed58ab21c0c2de46d38da634ea769c32d1da3071419d4ecf832a1172766c5630ace271a764c15b01293b1e19683789d8b13dc761c6dd1c913b0615e8e149d7b0d440874ebb87a61a7413b4eb9881e043a75bc29f021d3ace28c8a769d4b39ac2de48518aca14444284e7d879a397629f827290a3119c4284e2d853e30f25c4c57f1711315e2658c568c4b01643124bff8a222ffa5b9c18b16e519de015867688530eac2144bc182ce39f25dbc02b1c592e962888ba4975b0afc6d14bab80a6015c5db8055175a39745d58ed3178215542a68ea49d5f169c09680230b4a373c048836f02ca000262fc03518bd0f7611d83dc9d57014c02a86b49d530e5411f80949d4b12d426387389d4706f410a4ea18dbe164a74fc19108b93a7611a81e09d2f008400a81ca829b02640a64e918aba130a745c55f05213a262c584710979189604b86249d030ec41eb474d82ce1d3273fc56105fe36a623e8026885f15cc6d485ba83f306b40fc40bd817a10bc4ba4e7d872210b42284e7b88fe0da40f54e798f421ed40de87a29cc708d40ef4e57808201f262bc57508ca315c2c94e5584c23542729c465099636b66d6859283ab12d40ea4063827a018a727c43907520f2a722c5bb1a7e1652721c19b1d650e7e1bf839e859b0b340ea4e418432097271ec42d025118a601586289c77071c19d4e399cea3a542fa4e378ce6143636f8e48838314340e04063841a018a71ac2bd1bd938b609e80649c571294714c55b049138761948e1788e212921cfc50f073d383e0f38d389c0f17742cb4e038b6e09da700c5770b2937ee2c98df79b6209ca6f6cba91c9137a65e38c1680ff171c03f4c0188723002610cc211c7d377629c82729ba31b746e6c64d182d372e2c88dad894e1b6a6d2c6811bae35bc6ec800701c1368623385110931363e2388416898b193413b44c1898a153c2604d8798ae165a6c0c5730b7535b61b581ea9acf0af46d9435f85f60d7a6b1c6dd1ac319341384c25984a165a6afc1bd0a2a127a6aec2b104ae0bd26a7c5890532074a6a6c3a70795350e60d827099830acc65fc5a70b6531fe15f8da318fb0b6463dc5c90e0d31c615a807b04612e1e15a8b8698db1a7471f4c6988e2130a344c35f062a19ec3444c65810e02142934c63860a1582304c0ab0266182262fc09700993176278855909f5316e1ac84fa98af1b7435d849698ab100432e4c538a7a09d25ffc3110a77119c24b449d8a6e14e45ff43c38a760f0c24e4c5186d60dda26bc47109ad313615a807b0459312e15f82da985f0ffc59f4c138ad2304a3adc05f00ba30ba26bc4d709491c763ad80c70e39312602f805b073131062c381d29867102c0bc44a98952167c1e54c2f8a9e0e72616c5170b791e4627b8790985714742964c27998232fc09a8c82984b1b743268e3e984709cc610c5b70dce165260ec3fb0585306e2a2865097bf0ac45ef4c1784c209ca603c2b300b2016c6034c159b0a10622ecc56305821762609cd69083130462b685b2981b1b7432684189817119c24c4c0783220552602c1e709f930061d483cc97f7017c02d8bfa97ff0f345fec2730d3b16dc34e4bfb87620d825fbc013003a071a5fac4411b452fce2ac866497db156427e4be7845e2f8e009801d03952f7e02c805d1cfd2f5e2bc8bd697b3361c3804bc78b6e2f1a5ebc27f0b2a177c3734bd584c6364a5e9c18905dd2f3e2bc8267057636825e6c5ef0e011bc637884e897932d1c1e54bc78dce164a5e2c23b035a077a5dfc235177906ce0d981b50ac117d602a85f4977b06940ef4bb98336107a175c0a105d609725dac57b0b792ece0508baf82c2025210bc233042e069c0fb4ba99c5a1b6a5d3cd490b252e96233849c9747158c72b8d3a973f38f421142c9846e0b225cdc05d047a02525cbc24103b902ee05d89749727011c0134b918b16158219cc38d095e0ce25c7c163017203b25abcb5701c52e2e6c2867297130b0469d8d3f0b7d2e1e03d8158970308dc1694b7f9a7a16ea5bec46509312dde2328d6696e7102c22d4b6f8b1213740e94b6b8ab612925b2c3b10cb92d761d882c296b70ff459f4b558ad635625a8c3db0a9e105a5a5c2610b6e09c25a3c59f09f12d0e0b8845a967f0ec41ec46b18a221ac259ec56309ed10a6221842896730ec41244b37857a0ab2599c5a50b652c9e26f84a494cb01ec1bc4a3587620ca41244a27814211640b08d64910f098415f827e90a313c42ac85008f231b74377478f86520cea3a6c0b3024d1bf63318d851c7d1b961fa86e507991bee23981ea8df3064417746f786d60d6a37ac477004d1bce28b852a8dcb167c37285948d4b1a94378c69907991bbe2b985948ddb08f416746eb8dba1652374c309092d1b8606c82488db311dc23a80268daf0ec41ad46d584a23bd234dc4390d351b4e72f82da8da3063c0bf80948d9f05c422e46cd81aa0f620a1c0c702851b2e1fa86ac8d8f04140a946bf88e6105a35ece570b211ade12b852e8d6b098c15746b38802362a358c05700aa1a9a356ce570b291aae36f85948d4f) (ReplayFast.packedGroup 6 0xfdc5795053950a0fdc5495051862235aa827c26f07a141360de8fe0a09707941ac850085a3021404182d0a093119c27d5047857e0b62822c3a9074e2a82686c1bd10b933c63808f289977343465d820d19e1362e2c48d8a944315f42bf8a20a0870e44343504198f616f2180c2bf06023ca281fc40708c140f622086cea077062c1514faf87523eba81ccb0d07ee402c56d4f2d9e5a2bea7efcfdf093136a623d8da8a06f0c841b950278a2215940de84e91b0a175c813503591a20fd446e50338886257a7f4c3091fd140c618d8248a05f14fc2114d438a1e18825d4c57317511e4628885650f212e966a18ba498171444605502d86b20dca815c2610afe17ba4bec5150a2225f2733ce67073540a626588f08dd715e43755027974a0f1c13b495b8a2a14444ad4c0b8b22352460550258b0e13640e950238d3a0f42810c1bd10f52e7e2be83ab08862e7c2df501f80ee05627f6c4e31fd9407622085e0a03704440a95019853a2f4a80bc4651d613e062c38f80a02b2eb4809cd9718c53b5676a9010928714644a1501188ce13f22dac1bd1abe08542da86c0a01f06f4806cd4318152fb6278846717d92e2e5c58272a0170c847f5430387260c0c1b74f558aca3d52804c4a5008e071a6a0cd410b29401e1ac830906e53fb62068fec8d8f042c3635005810e114a73ac6ff0b7518c60ce84330c6239d2365c5770d952e462b684711721400e46a84cf117940062bc8575142d3ffe23b81c69d8f01dc7634e079c0e0f3a7fec2610af209f27fdc43916413fe64ef89b707f227027fbc43915513fd61b183729fe73fd47c58ff29feb2bb457f83f715853fce57083f316213fc60af81529fdf016c02c81569b2715e42bb89f88bf315a46c940cb819617e40ba4fed853a168a7f5c0d508060c1a7d3c0d51f4d3cce1d2853f1e653d7e2bb83f71ebd31f663e85bc9fd30e941614fe7888636027f2cf29057e31f2799cf3304913f8e2bc8f5e9fc339246a586dd0a7a35827efc5391a8500f601e807c9fbb138c1ab4fdb9e02165a7eccc1b16f92d2e28a8b4a9faf213428a87d09fab0ff422c4fd389923a4e749852a9fa306f44314b4b837a2d2a7e7c58b08fa15827e6c44316213f2e590843b10953f2603b8f3e9f8f1f8421d89d28d5b158c3564fc589a222aa7e1c1bd10c13f0606a82488d7b158c35e4fbf9c4a0de27d0cfa116353ef61848fb09f7735242c846c5899e1b147b64fb98ac61e420a5c14b06f13ede23884d309493ed61fb8b0c8f9f144428987ce928314444a04fb3872614c273fc58b1cfd2d2e2b48b4a9bc314647b68de11769176e2ed85929c43145c7104fb18a222e9c29d4f85848e3e127d7c3ab15e93eb67b68de11f493eae28a84f69f5306f442c4d6b9ad614ea7d3c18902b1121e2438d509f4b14642bd85ba9f470ea45e446eb84c23ac43754fa188862c327cfc43913a53e7627185a29283144c4a044bd8a86151c25e4f9b9d0a3d627ccc4e3081a168a5fecbfd07a53c361f983a71e193e5e0de8e3388ca15d47194f9584c2160c253490f8a22144c4874f938aea263a37ac33d082e0cb437a4f91899214ca7c7c5171e5e14ba7c6c5171ef13a1674285329d273a4c2994daf9b5e14b25b7c29b16dd3e2e1fa83f915952f262b38bc89eff16247bf4c95992a34ea6b1c573037a09846b185949f1306f428a8f87818e09dc21e8d698ace35a27c2c17105b93e0e2688bfe9f0313647bfc29b03a5362e2038d8a9efb0fd450f4f618aea3d827bdc5170a5d3de612385309eef136c2954f75832a116a7b9c1bd18c7098413843038606318a701ce030a113dc626e852a9edf06e47b14305804a00641824f6b8126021c7b54f6d88d6146427d4b4b969614227b5c25d1de938ee77d84c6860b0c1417e8e3a9ed3031c787c49d1e1d3d9e1fa89ca9d430afc7504f659a92165a7b1c47109a6105a7b0c4cb0b25397672e83d09ebf15a43564b47968e0f4a7aec87f110214645da4f5b80760d5a7acc3930a4d0c0618087069eaf144427b4f5588ce144464bcd6b093132561308d6298bb119c2888c5c9923324464b85b919293d4e043836e9ea338fc139826113d93d3e26788f69e9b044c4114f4b81a2009a6d8cdb10b2d3d262be84430bc1087610e83789e8f008c1b746e186561b82355c6630ae61aaa7a2c2b10c2927862b1856513c13d0e1fb8b0e9e830afc3694f3f86560de279ec021004607fc049836e9e2f023c0488f169e7705941674f3982221ad279bc02112e93cd60c482f09e6703041394f3186462992797c24705b93a0e74185949e5b0fd458646a78a221a9a795c30914c93ca62bf82bf0b793c9e0bd80949e4b030408881569e47062c22e4dad88d615d46d64f219b2a187a5eac56917a93c7e15e8e491b23364430f4f1d9c7e3c6e6d88e489e330e4c11f8f16836b06d40d384169e2f07fc012836e8a1b14343804acf87ea0fe45674f15982e3c4e6cb85bc89af0c8c26b4f1186121292094c163017204a2787c5951cfb1b7432686971cf93c3634e83cc9e13358c2cb4ea18c9e305a362c5731d421b126eec4f709d21b746c28ddd0b253c1626a84711e09385e26a8e169e0f2d1c1e84f058b0e12f2780c4c50db91b961d386e49dff14445584efd8032072a77dc5430b653bd61c9852e9de71ad46ca841897532ea42ca4ef189ba)))) (q (q (ReplayFast.packedGroup 6 0x1a2c0e381a9088210ac21681a5098639fc0a88571018239144e38e750c9a1a5c84b83cf074e274227dc01d0be2317c27d837906ea0c2419483591ed61a1c7918441085a1b1443589970a2623fa4cbc8fd1f5a23fa362c5730b2a391436d86e70a2e34f42e4852b0a5e36cc26482470d8a0b7415e817102a2030444e8e070a7e0e9c6118996993b098c85c44fb98be18a462f8379003a11cc2f88c5f06120dd41b58c9d110622ec45482bd11fa41f48408bb50d2a145c70984fa993b0dd41b28f03194a32742974ca58a2e148472286d11b8d32761ba836506d63c0c2398de3215a1b445c8c45508b92cd6727893c953f080c16c4a45863e0ecc12449698a3a0f7a498c2030c3d245628b84410b81007600e8c5f0c530ca41bc44fb87be103e0f2861e87971694608430588e6134c28e83df07ba130200ec01d11e9093679b81f684133194298420580be428200ec4fb166a42bc2f88c5f040a3d8c80483751ec63edc19681c7034a00740d4868b08e215b448a85a7210a42cc5c8829f081e33fc68c8055049908161028a9f0be21bbc36e864d09f62cd48578c5f081e08240dc83cb060a26a420c908a87971bbc36d8d3d0dba19345224305857a29dc2678a4c840b17c459a84fb215e317c1028441193a24c2102c3cb0be21bbc37385c909f62cd48578c5f060a0d6c207855b1972081420b893f125a06e415e90890c523f6a182cb3509f642bc62f8c9d079641642f88c4909f60c1437a81b90dde1b7432690af216e14c428b8dbf057a24b21e5c4fb166a42bc62f891506ee0c244b486ef0dba1a5c8018e4f153e19342078209037232941e5853f074e09c44e44ca59f3e106453642098412105a4b4d0af166a13ec48a8c5f06ee0c242f88969193b103c102cd0b197208341028cef201234024b4c6ef0dba1a5c4b490bb127924561828fb306dd082623b81fd122a33f4653820919c913ee85784fb08823dec72244fb98be0dd462f84fb06f1291655f8eb31eb9245648a8203041a329248acc9d040a338a27dcf3506c6134c182835920b2312485585f1166a13248578c5f065a12842518027122a13ec4a1840f148a32dc2dc8cbb00d638d42934cb799da32dc1068d08948b3dec55f44fb8b2e1b7436182cb148a0a7c68182bf057a16e44f884fb13dd2456264852f0a2e01ac2938dbf048624544a181b6922b0afc15e89149e6b317c79a837492d3165c36d8d3d0dba1a5c85d892b12d2424c82d50bb9c9e255285cc2bd05553cd659a90af1e691b1649888b9116e1b144554b35a15e14cc62f837506d617c426490af18be14bc28b837906122cd285bc9250832241285ac08101160972857d0af028e3d8a859ce7f053e103c68f50af8be242bc853852b18be19841bc505982464162119c23303f539c62d98e7102a942c62298398a147024c85150af98be0dd41bc830906d642ac12386ef0dba1b9c34b85c905b20af444e8e4f14d942b6119823907bd42ae2f888b2a153079c1544d039a0632a41068ce69857134c6154f8b9f16400a6f1c08f1bc5429e6328638a147021c12e4f359dea0c141b745f18566317c2b690a30b6617c412b8dfd1e6917c60c485f0a013069c0fe45f1856605540ac8de50be106a62ae81a9201142960b289748d17008434550a38566317c2b685b30aaa0cec0c48e2382aa056402d8de50166388c022800121430bf4013400781c2001c2e3509f814a038284ec2570461426e08284609bcb009401085a712ea379404890999dda000284bc271083209844f94b219f9a2c82327c64f04e142561f88e4c883739a4758841b0555424e4b5851912d1424625f83729d9b15a476640fb851a03ec14a4a81866a2a02847c24103bd423612285269fb739247ed86db1a7a3d72845ca43099e28da0aec11f02a6057405f49c7938e2572759c4191d65221e2bf8886a0ff026c83f5089857a0b6a37dc4730df60e740d3907a89f711ac28984fa8d8b144c362508782420f5a83ec6ff0e021a5c36f86ef21012a7e83e885a938f2a7c5308b05138e3c860f38f20a10b154426150798b16250c2b05075857a278a44bd079112d0d7683c835c948b41d45225083953e0af45304b358b2e1b7434b8a7111a2393c59a508191da393c46c507f98ca14ba83ec86b099e219a83dc39d0a4207da0a4c1490b6524c64988e449c6b090c0db494384d641ea498c9431c6a24c428c89329287250c4a24dad8ac636b283dc26d004d41e615f82c1113136f612181de9a8336f40004abf8ae63502541c5bb0b8215ec54182bd157d39162b98e44a0ef0af42df8e6b055929162178ded20ee0b045225077940614645004a45948a146452150759c9237b436d82bd057e34f44f88fa513dd3ace7598a78a0e704840bd8152a0e30ed401380d107b141be2678872a0db05640ab817b12e941ae220850c82df05ec0b7506980f60dd2752c2bd1d4a0ab2756c2bd1d59419e1fc8a48a0cb0af41544af795da110c57b4a3994720b044fb506382420d8205bc5ed0e0102d605a80b70ac13c9e20683da944315cc5104187830e3c9a790c419057a3c82830c26304c227aa82fc56d20b9404e8098f28a0bb0ad4599505b857a2ed278dcf1b083101be0378154a0b30ee41eb5057857a21ba82ac9a708862692286c50d1b010f162b985651f620f147625043a0860dd2567cacf158e) (q (ReplayFast.packedGroup 6 0xcda720ce9d047625a25e0c18308bd1a961d486a508412cd628a831116692ece15e82bf13d51146228808901291d6e15f907487fb21c47d488b4802714ac28f8e850a66004c1ed875b17661544230844b08a6059c85040138816004c6bd844a803f26dc71f8a4c802714ac28f8e850a66004c00f8167012a026c1fe8bc106e90ff600f8167002614ac28f910308a9007e295910506d6102c28f8e850a66169472086148027004c00f904907fa0cc2884c09f220f00ec02651058816112a881c5330892359404d910186d60dd2720c36108a615442ad808303a60e7414e8e40a1af0e9c1fa83cca18f031c86b4b6b864e2dac60e50b18652342262ed0c717590226046808900be016c8584b8b8aca3172226c26317150ff6046808917f60ff422644238756108a748c64d18c5154e2a98e90a1ff0a740e950f980be01741ce43d587aa0cc287bc08d011605cc2934f019c1a14ca76dcf011c9138a61948e288d8314ec7d886c10a723b6a400c801087a2962873c023076e42de1b090b706b53eee7dd853aa1c30d8c223835aa1bb169c539504980ba017c3114ed1865e3b4258fc47703861e3a424c84908762c7a820c2bd20824222061c265018609ca729d049211135862b690f69a9309141ef449b9a92126a4d9c4410ded20de1b281ea8e271aec1decd610a7a126a0bfc17f11b906860cd81a104e105fe4d983f121f2062c0bf90e721ba0f1c1de83f9018e4384729881d0e2643b441b50fd8af22f1c63149b3a1f205fc2b5856f137a27441e383f91366041c61a8353188543e687c83f108c2272a30cc0470c320cc287dcfd111dd43e686e80c721f2439c1fc881d05462bb287cc0c107e205fc87c856d170e11847e88b0ca1f30fc4230856d0ad62c345888fdf0a2a2e1c4af50f78446072287ac53d04e143ce178829ea1e315b401c81cb034e07242d88c5f028e08b2877c56f11a143b626d8a269ca711942ba85931ca61b7413786bb09351ae635c8496a1d717945db50e78ad6439a870c56d21c22732215c547085543a606388269ad714446b550e793a215ac2b78af5018e20ea872c84b018e2bfa871c3f915f51e1e0488d648e3b03042d8856b0ade3fbc38e8786a1c3031c41a4731847214aa0bfc4c907e2437443b8731018e1ebc46e90db02fd289e2998a2708c1437e06387b2a1bb15bc46650db8326118282dc03120b543662a4808d1a061132576c56f1066272c0638aec855f098c0f382ae9fc33f8474e852ca1af10f42fc50d58ade356205ac0b5004d434e0608e3f07e236c23a6c3610e9a0d6a868c329058508e61ca8238a09b15cc28a904ca19f15bc65f50cd814a032a865d09905fa0002668c0450585323e1608267055125a623c89689487290c6688c8e8c8b191412550c98a3a19b2521c13d191d280652182c1140107fe11f81fe8cbf34e415d865ea18f31ec62550c58ace10f427b4c9987fa0f6a647cc990266323a668c13919a1430e47d8883037a21aa323c50b0c8d038605580e0a1830acc0aa50bf8af215dc50350bd86b20d6a85dc267055542de0b38126a1670ffc230461b9bfe186a857c039094a072a856c47109aa105a11dc1ad04760772855c347073510ce4978433075a427a850c36b06c13f8612181e09fbf3f8429a8fdea12f031c700c43d1e1d17762ee8e008dd715a43755095874e15a437584891929424e2208c7e8b7715d428c85ba979b2f342df508b8b4e1852842cef50a3e07aa179c181058e0bca840c5170d6d41f621d84f69f47119c2a285591f461262753c2b11d4d2fb62b28bec97b315fc5ec8da285f70e1417d8336a0b70bdc1a183c70629414e23983dea09341243384d979c6239a43389088875f365c71f438d814a0ebc1f741d5871a066c0ea50499cd24022808c0c7182d402613182aa9fb70c9c59340b79e5202dc6bc4fb384c6129a7d6c64d04c63ccc2534fab84ce0aec13e4fa39e2606e40f282289eeb095c2994f6b84ae14b27aec58b196e157414a4e299c520cea79bc16d05a5018e01580629e6b01ec1bb4f198a224122789c51120213ace2828f188a77144429d462582da18924f0c56913c130ce2c4829b186539562b48e549ca7159472945fb80a637aa0eac4b50bf6075273fc5651f552d1e2b38b469ceb095412780949c6b031c71f4e0787fe0f6211cc239176536fe1ff8f7497172e2c8444d0b87be0f74263417f88b211840bf8d649a13016402f83769a07016c02f83609a030aec16c4cff88ea0c7c2524cfd88723e8a677c2e3000133b62ae854f051d12ee25d856099cb0acc0c8815899c70ea41e84cbb8882116a65cc16d059d32de2c584c2980b329c11649c788ee070c20b41b5836a07fa00ec01d056a317c4e38f6309a6070c602822d0a62329e28e852503fd329615a8c1082b7056c4ba49c798be0de400e8c5f056a301411689c7094641a42988fb30a0a01aa602c01d18be051c4e3c2b50462271c12c832d0099271e11782310676094423b847303fd265e117823104a207fa362c46b180917c615e8f13083105460f38b36803b054484a801c89f71484856852e885714841ef43cf83ce0842182c44116860b6a0d4d05307ea0fe4543415198be18a47f9801d8be2317c2b6801d09f60c147db8f6309a611c4184804703723c0c194831d06ea14ac7428f6b0a2e1b443438eed08ba) (ReplayFast.packedGroup 6 0x3696500855b214118265ec86ff0e0e193473485c91c7e422430490b8981b30343774d739b060bfa653c1450739321e122816d190e329c150842d06e9329e0b682450c66016c643d0c1059d321623285810955320e1d8836b0e9a0922640c51120a131d6191833c98a7132c2ba8e10855736cc37f8e690d4640bc1554c4787222e725e9c29717a530fe27e8bf3055130f615890ce986b3ab44fc4c278892421a607c02503ee07f411f8e7a981312045004bf98d761934629849897cf15a46ad462d8a4218b25edc32b04912f2e28e8f76977f0ad40a94bb184563acc1ba4baf86f20dd45cec2fd06dd2e560c98668903f10f440f4b9380be0e445d74b8d8aa2157c14746f985661be25c2c25705d92da608882a506c20d646f043d3887a031c63683d296c70c8418342d7864e0b5c2ad8b2696a7145c8294b4f8a2e3daa5a4c27f07ca368a014cc8f1c6207b401481189677079c6474aff8a2e36ba55dc4d70039290e268849e948305b42294a0186d60e724f7c027076a40c2497cffb15fd181e6aa825c867338346aa8e6485ff0acc17841dd810a0772143c1a505fd06c60d881de800f0a1c6408c8506720dfc00340098c0e002474e400796e20f9c0034607868e0f9c30346fd88e60cea33fc42d08a9188620882a0897712e425d46079b4a0cda2fec3410c5d05a60b480ec8be70e046f840078d221a3449780068bcf027c04a42ff85fe2e4a218c68d07410dee02a8ebe8673321c0868c82850f03dc641422f8dfa40220ebca43184d07567778aba835b2a6415e8a5a833b06744ff82c11481067615f82bd13d9057650082bf057a27ba05cc9fd058228fa058c4e50a55028e05180b1020e04342f38bd08163028c5e580b1021230f2058c0b116d2028c5e5817f01e60f9c5c640b18146040407e8bca8147028c2b5856f04b2095c0588279053e02e401b804d01b60cfc0988c3902ea0e8c31040e385ee0ce205cc2570ad602c413c829f16d2080405c8b49027a181a05cc2570ad602c413c829f16d205c410d822318be303c5f082a300aa067405c802f03aa03e41a88b8d187230d4052837f05ee37ba058c15d0206038c143815d021a06b42d881d70476396c5c68be116d208bc6078199014a02c40178c5f00aa17f41a8843105ee30d20ebc0e3050e057408681ad0a86152c12c828f03ae00d418bc03b06f1075e0868171009a0a8c1a883550a562f8418b8c430ada2e3461a8c3f07da075a18bc63302da4362143c039062d06b607c815d82e2118414381ad01de057461e41ad82e20a1c07180a30ade043c01b80db00f60c5c2d88259177e08bc50d81ad194e14aa143c101050e2dd40b885e6850f04042b5825701c60a7c141828702e208042f38b9916a6313c05280b10436088c62f85fd0c0a30645f4833f1c16143c0ce85f31776319c1d08b9d06f631ba2f3c46117050c5e2b682a681c7038c18b8c0317f2040407b8b63170a0f9c0bf4317821a2fe2071c0e301de03dc5b4817101c603e423080f7017230f2071c201062e038c2f3810d171a19fc081810d16d1179e0868b4881c70c5c051825704022e542f38b4f16e21a44347892f0bca2cec1f380e28bcf15bc080803701b604c45a48b8d187235cc2f34b958a86152c0ea8b5302020a425b8c37f21552d4e5a98b990cfe2dd25a7cb4f16e219fc5ca431797b6152c2a38223043606dc05182571762016401a8c5f021a009c18b83569763150c2a384c30a960a448818bb111252f6e0b88bdb043614a40b8856d0a8e150c2b584c709ca0a8c1aa8b8317cd174605285d097cf306463380551c360dfc6ef4bdb8a52317c1aa82a3170631d25cec0550ba10dee1bd816717392d6602280da96772d6433b8b3a973b15b42d882590daa3bdc02c8be683ab15ac716415d96d202e6576817e814715b474b80150036008412c825104ae013419f80b90a52136c1aa866103be075436a837b02ba028c2b5829f020e03dc13c82a317062e6463a8c03096a1ce42e84b8391ba2bb62b590ef07ea23d20eac56d1d2e150c2a5856b0a92039c0ae829f02022e0c14a415d97c230d46238bf905ee075205cc2590036151c2a182510a5602e42918095098614ac073801b0042150c2a585b10a92396c5ed8a2718120a3c080910502ba2e745cc8b7518de0fb45764b9d91ba0f9c1f18b9c9813008472d801b0c660a0c46e8b8d07da30fa5edc0e70a86152c2a4810d02060a3c5c1c165017d02e612b825104b214ac00d80210a86152c0ef80b9220603a414a8291174218cc080810d18f22de463984b187ca05fa05cc2510042077c2b68e97170602e4072c4b117b502e65c182510042077c12b85430a962ec405c80e9021a0a4205cc25704a200840ef8b8304b22ec400d85430a96289c05c8291020212c45c28c0316c603940bf4bb18ad60a7c2588bf8970715b474b8bb1170604345f04b838ada3a5c5d8801b144e2fa405c8b8307ce23825d8c25900362ec451388f097630054026856d06a2043407c8103220a30d461f8b8d09260fb458940b981de03dc07980b9170e2ec45e58b6902661eca072c52b00360fb41f38c6f1806359431981670336313c0728bba895f12c42578c08959b0fd456651058036152c2a48d6502d6059c05f4bbf978a2efc11751038ad60a7c621507586ea3ea617e83309d3b19246d2800d801a))) (q (q (ReplayFast.packedGroup 6 0x195c84a82a91ff90dee16082670ae634fc69d86dd0db62e247348657071e323c1bd827c9e9b25847098e3095ab3d3456a481f903e206c21e843b158107f63ad89f50eb60b0451b41b3836607f28bac25b0a5d45ce1588db69ddf11942ba85631ddd45c60f386a694971fec21d8a4aa2df098c8075169a2d221ca8b6ca531fe238528b5cc63182e06e47c2c0c11f093cce1848f330dd545a60de885a93df1b844f7516793c6249c6b189929f0b2e1c7c28c709fe33fc44dd4e77856a39da8b2c55b098d3fc60de89508d7b05947f8465587fe3932245c5771c15121e32a8398890b15dc1d382670916121c242848f0951122e2bb83a70d7a164436e86971bde122c6a6516385b207941238c4ca2c30acc30a515f881639328aecff307e239828adc3592191456686484e4897f12fc03e414d88b211848218099029a25f425fc019097d342e23c8d0a903f10e440f515787e211828aac3f5140d454e26588c694930fd452451519ec235ea874d0e91591451e1f88b3f03512d4e0f28b52824f0dac37b83991aae0ee4093415b86360b0a02dc07b18e2094412c8b8702ae016c834836506c6265c010815a98a7098c6294e098566382269bc4411a6d2a7e0ca82a285770aec54f8d389a530ad41144ccd9a523332895c261225517761fa85dd087a451a243c4871791453e21e90d6a29b161c0bc4dcb874e372a8a5cd6d0ab61bda8a3c3f51a99332e6948cca80df06340375141919623ec26688fc9e0f13247ba4e2b865238aa6b4cd6904e614fc78350fb89ba10145a842d788060b5a765c477034a105a764c2630c9a106475881b908c6105a4afc95f07ea2552744d0fb10f5363e41e84431065016e02d8ec89a6345044e94d2f9b1e0cc2602cd2f068234c2153c80b02262a220eec039034a0a9c0268085177a07740a381cb038e317c89c8c0483bb00e4153804d010a2ef40d281dd1d1200e4153804d010a2ef40d28eca9927014402b8c92a15f044c5cf4dbd876a0922694c3ed07ce34a2153c2a7228e069485781a51b790a9e26f82a6a2930eac54a511f8772447a5dfc18b177d447e1db8026a15f00e40e58471215d398e2ad911e9b7b398c6de85309d13069474481ca9e4f0bf47935147834a00e419181caa28b00e40e542a780720a9a0b0c46102c211628a1c0fd08c107b60cf81ec890312040fa83de817f0ee405f4ea980ba3aa28a0c443139534fe69d8d3f1e5144fe3dd84cb0f6d44f61fc894c83bb077402640b5806e02d26a4c23d1a91395e2998375013625f2598c167072225dc0118eec92fb0dd472b837292f325f44bc8513166144ee2d885af023a08841bc84a30a6544e67b184d3044214ca89bc409144d19b61b5866ca26b0ad43dd5133a1a2156c3c74e538222394a898c40316c5367e6cf82daa25f0794156512d934e1f6408989909ad715946b54dcf82ce373a895c5791bf544a6410843b15a537762b18ddca24f2ec4297506fa0de21fa5cec2bd1c6d180e1c98b9c84ff0aec13385790cb219c413f82d90c06427a892c45908c211048924cbb8ce21bfc16d8cbb1acd180e2ea8602a24b05c462e512380b208aa723ce47059d448612282ce9c6f38dc16d40db8046006406d4fc59f8a22d2745c5731bf50aae089843b055509065c682411d151f9e4bf87e7018e2792279c4f3057a0b043f44cbb82e232ea636cc6d180126064c88e311301447e05f8da8a23b359c7358c9ca237384c29c90b8a22f445c55f5119857642ea88bd115057a200288aca97087a204a889c4eb03d9444618883d2a21f2a6c28c8a9c8d571aac64e510d914a14444534e5f9cbe1bba77fceff1569442e88588808c130aec13386091759442e40380c714bd441652d90111005440e035822a8a0f141c2b043af875e359a87ac1b91d8143be09990889e2b0af45d4462b818e3c52154d0bb055203843158dd49e2b0b0478a50e78582368a86ec0cf01ae009a352c4390d490f3e1b390e6870b144c1e74143887a050a1afc38506bd17f61bf85fca1b716945aa412b84ae04aa86cc40921b50bce14b82f29bb7169486e416382c6376a1e2c51107892a0e6c08a828d97159c36544a98ace12a276ac5111da94036288900ca13b0ffc7304e238b5e388a807c513201d40ae2b4902a8b6b14542da4ea38a2a3a8a7e7c2b121393d3e1358fce9e9713447a74edf80da3b7a0d5c04303552e6e0b28b9a9e4f10b425f40e3868a038a745c5511d15034606c80d11b51315662a85510d6513862708323094a153c7934f05865207fe67f84a50ab611dc12486e11e95069e0d381fe9b83095c747909c8487161c7828c691b1e090c6e050cf88062d92855c2b3219d2f4e1598bd2a0a307640db4c7b8afa0af47368c7b0b7d413e18c82c2a037030480d4ec58ac63b126ddc5871b7540be15d90bb02661b4a7fdc171048e3a0a72fce5f21112e161588b849a9f13546a74f61866201041ba4eef98ae0c247b086dd1f5a1b6a1bbc367063a0dda75fc5110a2a251274ec5650ace2b12732c1ff04553966239801d164f0c8c59347318e6214ca70fc0551c3d0f5602283d49c5b098c13a4e1b822642ea378c5670de1367e6cf827c9c2315e4705c5631cb137be1338eb09bbf1a5c2b4904f1d6136be2b484f10a1215142db8dae9b6714540de86bb0c9a36be87a8498985b118c29a8c2d07bd) (ReplayFast.packedGroup 6 0x15244dd82670aca0b042bf90110c9616dc69e86571c2609f471881cf02220f5c5688441074e32142e18ae70a2e131a0cfc2670aca15fc08983a91c62198c33385ef0b421194233819f0d3504de00f813715c1067e573915b15d104de055801f15c6067c32a8136833f294c35589bb03220acc50682c1033e45b4088909b02a5067e2d38a531376064450682671d4e35642a48c2705a6091411e8f6b025610ac26481b9201a2ba209bc01f1592294c05589bb03222b6409b915718d904de00f8ae314a602ac4dd81910566283416080c102a604448b68ea7214a1a4c74b812a8157007c0558ae081eb169486a40ab803e2a4450680ab07e24492055c01f152228344dd80ab14a6099c07a83ff224903d64138ae3159243a486383d318da14441848ad91af62ba2055c01f15c6283452982c1059602ac32a80f48157144428a8ae912a202ac2d28c311ab103d600f89bb1522294c1658a0d05822b8c3bf8e9d15b2169c0558c311a1e35647f88383202502ae4dd8a91141a062c79184610882041480a8b871fe1007e13f80ab111204dc0cf83f103da07f45268adb01ea45ec59f864b003d03d6460856302263d34288851501ea45cc4a641fd84fe02ac4448137033e3c0c44d82c107e236fc22084611bda132439841ed84fe1eaa0cfc6ef0dba1b6c734819f03da0b0485d917b0226122456a41ed949e07b461e916683db1bbc36e856f149639fc49382b116661e44528419f8ff62e242208dbf104104de055915d111202ac13f8137033e1bbc36e8e69191e079471881130222099c36d86570af20b0413e81cf17122afc1c784411a7a158c0fe81ed07ae0e942a8855b1bde35142328467185a2b920f6c5790ac6207c56086ad1cfe121428881ed088a150431b41fd8c9a2b1480889b8833f09fc0558889026e1bbc36e864d148e40444c941378dde1b7441187fb05822afc28b86b71cd21f147188c8f03ce39fc08881e5104a369440f40e185622cca055c27f03fa02ac0708137033e29341f8857910420a9c22082ab0b7e2b4c37f8b3f0c9a007e060801e854f099c2bc82a71c62198c2e285ed0e0e2d2456542a78222044c7408ad2833f1bbc52686dd0db639a48bd90bb1042044c569413781c215e40fe819f07e217ec09b880b08b2110415585bf15121bfc8a3864d0182305c4d0413784ce0fc42bc82a705521abc0b8845b088237b42df84cb0dfe1c0473485ed191e42ec13e813709d639fc28886268553099c1f88579055205c422d84411bda16fc26586ff0e0239a42f68175191e09f4367861c855331745e783e510390a9e2fa8d9722fa2b520cfc6ef17521b7436d84411cd2067c8bd90bb0c120a9a0cfca371e820ffc5a140e183fa278c4fa80e11a6603841f8819f0bea42220cfc66f1a7a067c6b340e19752397c220817114120ffc22d40ab84fe02ac0708ff307e207f42fd82a90d9a06a41f885f50d5d1be61c78dd28d5f099c2bc82db1c6e31748208bcf1b2e367c33884cb071e0f940898e69088a323c35786cf9c323752366cacd15890aa61f8881b1046202c1fa85f504ce15e416d8e37179e367c33884cb1cd20aa22fdd125146d17d60b8846089d7158c76284f71ab6132437f8247040f1cf4794419f88821162070c0ab22aa2812055c27f03fa1b342bc84eb0b2a1b7436d8e690d2e195c5d48abf071e29341338e31191e2f5c13e80530156067c10380e11e8217ec09981370c92435c56140e18af2165436e8563222a2a143568e7f090a444c71780e089d71b342bc81fd0dde2ea455f86dd0db611041c78e690cae1b3c1338e31191e09f40cf820709d63d042fd81370bea1ab473f8e95222513ae2b1880b150a10f42428a86840f1bbc37385c917522afc1c786dd158a208c54690c505b213ac1038e1e8d9f28dc3678f408d9b07f44f189f51752397c220817108ba2822355c1911c121be45c0816d08b9122616086ef0dba39a44da8c0d1ac6187c0dc8489129509fe13f88c2875f14447d1427f84fe0644444889b22ae0eba244c1e502550ebe0c8918084ff07f4503827f075e1aac54582670af2158c56d894f07e203543668b3f074a26dc52484891bd9292656984431595253e09885fa8d57195413f4609971240f472f43af84fe1954526427f918629240fe8a0704fe0ebc0c581a923010ebe13381310c1226c40c585fb07e2116c2208bd918ba0ebc80a81bf2199182613385790262062c2fd83f107ea116c2208ded0b7e2f6426586ff0e0239a42f682a91f5517ee1338d3b171234fc72f86dd071e39a42fd90b884ff2b1454689b9031609fc30483f108b611041d7911d202a31fc0608111041e2efc4a746098af234ec3558c9518421b743738111018239a42e48bbf0576253a13fc27f23020fc41fa845b088218228c0cdc7171109fe133856308723d242848c1309ee17e42e485c5057609fa524c1fd140e291c5268a3714923d0481e8ba8a2ff01ec0aa4a079412278c32a89f51412062c5028a0707ea371c78a517b858234f47098da3088245ec85d517d98ba365c220917b82223a0270ac2c102263d342488e1489132f3424490149e9b044c21d8f4c847708ec260517983220bfa74ec2c104ce15fc5718ac91d3a0ea421c8d5109ee258423386ff1c262ba464781e5185945de0638dfaa12b0b0413385730b2a2f5c36e86db1cd2)) (q (ReplayFast.packedGroup 6 0x3ff24a8c049112117be024858d003e17bc4a7c0490b1a007c26880b5129e21f447c88650582079c6c886ee929f012444484d1112103fe07f810505dd2536194833c929715dc2ba89ce9263255421c8964924f0c74252490f80e60dd2021c03f008605620c3c18702b10aa615489c0865f0c7c197482786521292411c4631e21207688f835a88e33db422090bc865f11c419780de8eff11cc59346f5876a437470346278c8611722a9c44908b9130600a832f0c4e132467f856d1e0612942ad85550a9e1302104c56d0a5614cc104829107263a4c35f822116650a4612b83751a8218d2104c53304ae14ac2b68fb71ec6148c89c831d0b66154c84c404984120a44024435795460fd454b429189920c8c1ab8b270992135c07c810d05211b960b291208523157414846279e06132419e8417065e1b62148c54f0521182619e831d0de90826264862700921b94196860909921afc026809f0411189e0a3853285230a44313828e8dcb1b94026809706f11b9602484c900720cf2357cf03099233fc1948e2b094a1a7e23b90dc8c4f3b2c847460980923d8c2c584c908e2077426145539dda391c29983750446378a25cc52b0972395a25fc6ef0dce172436e8e69057a30344988e6c897714ac7cd8e568973145c62d44898a2a14444bd447b851225f2222c3f109d50a2e78184c90a5614cc31680a3214d012602480eb0516104e20484ea871b2f145de82288517012412fd02911dd06be1598fa682d705f417740eb9e96454c7a588c4816b1abc44d40498092132405a82c7082502d62648049090a3dd4781853317a6096c05a81950a5611741ca8d6508920e345d740b58b16012414b84c902d614cc12d825317a63c0c222825f012a060407582ef19da0a3c14585af0b6206bc05a80eb0b1a3ae2222c04902d6097c14b8f03099214cc6c1818101d6162c147826b05de16c42d78ced17a6111405ac0db01691116264804904be0a5c78185331b0606040758f7517a63af47df4399a1be23420b5c049052e0e6404182c7030203ac1778b8d19da16bc22280d7009a100c0b54445821e09242019106882739cc78184c91b0614ca1cccf03073201221f7cf030733132429585330a46360a1cbc3b10e990e3625f8e5686cf144443443199f8621e2144c08320090a0e1588dc081f70fdc46f406d8ade169c1d8856080930e3407d806d08063c0c264804903b20a24141836706ae057c18c90dd021d012607d806d071a3ddc29285231e0613240248cb70aa636a402580e9019e189c04a438d81f601b42018f03099213bc291836701d63d6c1ab8f5d0632432c0ec84b901bd0d9e07d84ef0a461494781804b012909b6190835683b73c0c26486d50a6505ae2b78f0309920d5c7ad831920f1038e2fa802681bf15bc1da907880db05ac0ed806d088203ec78184ef0a2e148c06f80e3035b10240b0416b80da03ec78184c9088a05ac0b681ad0a4a037a0d6c06d02d605b426480fb088a3c0c298823701bd05ae26480fb088a01b4781852b0a4a037c0b58f5c81c740d472240df88a6436404a406d81f611ec20980e300da11e428e8d6c80db038c07d826d073207640ed847b0ae609e4781836700da0fbc12385950dce172436d869f0dba1a5c32684bb071a21c445783970c121ab424484191752037c24881ac89770e3488a43ef899214c428b8397a22e0fba1c6ce6d0c1101b61c6806c86cf0d8c1cb406da0b202540368edf06ce009a244c5950dce17242dc86ad05b23bfa1c6c0eb0719097e29184ee81c703ec23d826d09de145c12f80e31c89121628e852a872f148c1cb426d899209b21f7cabf0c123ee415e8efe871b04840b740e38886239a06fd0d7074e35341c683ef01be35c4071447b899240d4136ce7304d90e6607d84c9088a09b481a839908270ae426486f3157d0e662c584c90aa60a36209828c86572bdc6c0426d9e0613242048b950a562f04242425f915e2afc15e889e81f70e6437284ef0a2e148c07d855f04da09ac12f84410896114c722816707e217d4161820506c1097e07d826b04da097c2af84ef0ae6145c37283991f8a11ec1f88e45157e1dfc15e86d70912308c06082490656081207dc4ef0a2e1b941cc856f0b1611ec1f88e45157e1dfc15c85a7076212ec07d447b87323c0c264847b196e076440dc7fb07b20b0c18d90dc8ff70ecc3fd83b488f73c0c23d47fba1ba0cac183447b88fa11ea3e2c45302ce0d823c8c55b01a20f6223dc55b08f643741ec46e5873219be1ff84ea87331b3c27785170dca19ba036c399024201b404a477f94921cf626888ee80db0dd41ad806d223d1b9627785170d9e391422085731f8a13242998ffb08b91b3e2f788bf07ea22f2357c4d1114919be7e28abf057a228a31fc43914d918de0518de28c4f05947314609900244347dc45fb921e22022faccd107b117be268854187f2234a275cf030992289a260c1ab049112264c984d1133912162928094888b148c260442b81aa27ba155c4d11f690aa621e87e0854f110c6b3427f887642ba13ec43d0dc907f621e8439107d07b61fd8b64817f048c05f41cf858e02520cfcf291c42411a09bcc7120d229940238fa88157007c50680ab026e2b845298ae3213a209c1338565159210f44dd90e9033e25447f885150c7d067e0cf8ad90562169c2d985470a86) (ReplayFast.packedGroup 6 0x26ac1d3846713223ac24ddc5790c9a1b0c60b89ab134a0fd44dd49e380d2069481d89e30caa06a24f1c57913c62a1c2c886dd0d7627ba543c18b170d278e2bc80c101aa37a44d141a5834a278c26bc58d003906964f180690af206941ab85910db62a5c55183a709ae2acc23589811351278e0d280690af20d5c2c886dd0ac62a5c5518ab1074e119c6f78a3e834b06948058d34834b278c06a8e29037206924f1c0690af2164436e86c30c9a1aec5588eff08ce14ec6d083090372253c4f14949837244ca419c83308762c1a49dc9a5127625245524a6d982e26aa529c4df16d5293e2c986dd0d8614442338fb11372352a526c1c30675264613089909427164c36e856308ce3ec475883091425292e19f8df08577318c43482bb114d29064488855209a21b251bc88b218a1e92519cf310039289e4dc853a94270e9460e4a11837238a2506c64d18c626d460b4a0789be31d24fac5790b22144436d82611fc60efc45649ef916a0ff46d0499184ce26424f1c9a91ee624fa4ddc5111816119c7dd89b983720c244a749b58372030471449278ad23eca02dc2b500b501be158806e81d703ac8a04787810e1e1a23ac475124d26c60298c92933b0ecc81840359bce005475785af0b4e00d401b906c886715a47d640ad815a10ca121c4d50485264e2b28c84930315a47ca4821904225ca4a8d0b11e091e1e0468786924301a4519904d1241253e73b904b1e690c361868469092d2526130900e9283165c36e864d0d76119c799853a90bb345c1a08d1c904344f44aa46d18da2054a400cf03144d0efe2b184671f620efc25347eb905210ec57547cf8f9e10f421c87ee8f9f284421d87ea8f43205421d8aaa8e7b1f0421d892a8cdf285486287f28c572a4c862880e8893201c21e8a5e8747452454942918ac613a470585d70a6a15dc2bc8497143d076e57e843d108d05be06390d6816b3df450a406980d202d4264840304d9047e20183d90806413c86e40fb82e2397a034c0b503b603ec03d804909923dd4165862b0262080419f858d053e343c6548069074617aa073c11f01ce05ba145c41918c627b20edc0fb0516020c04381da851719bc04880fb09923dd4224828b1f2214ac1c982908deb028c2d9466f9fa6112605a84d7016a104c37a9035099218ac55f85171ef218ac81a80490ae6165437385c908920b6477f866e8deb3c1c07d4449889244546808800897715e47c940fb81f612ec05a84c918ea3b1c7ff8b2681f712ec05a903b01f6097a25dc4c901f612ea367d12d1301179e1908fbe888b132c45b41a5992a26a207dc1a501f6402c05a40fb816a135c07d42ab8ada355207dc1a5016a40ec81a80b5034a40ec07d862b09922afc37786dd0dce39a42e48aff0092226443189fd16762ad207dcf03034a03ec05a84c91eee14cc6ab85170a46360c0be82b30556169c84381210b66290417786c7065707247448be8855715cc2ca86db1a7a0cac55f863f05820aaa07dc0fb016a40ec0d2418d810a020c043818d05a635ca07dc0b509ae3ddc28b903501f6179c5d140fb809203ec222868717da28a2224c44914251abe0c285528d0f1a1c48f851112411a1e2898515146519be81a8fb88a4b3afc4a08ab8888b149407d81e7088918ae024835c8bdf1f3c7eb45e7957e0b048864525809222121bdc40316b907b64ad89570a262c0a0d2c0b509ae02d41bd81a50f4210f442e886307f613aa0d2c0b5034a14943da843d0876234c47781ed11d1149605a852507e2358c3d1843d10ea0fec43d4525899213ac13684cf8a4a23420d2c0b5009213243d2843d034a223c1fd826c86f70dec267836710c9133e289851511f10dee1bd84450af202d426486ad07e213ac1369034888b012442a437b816a13247dc83f109d609b41bd887b169609842fc87b5018e234a1bdc0fb034a0124436902711210aae024888e834b012444540fb8092225205ac0b50d5e0aaa05ac37b016a069407d9002834b02d483740fb899e11140d280fb1369133e0d288c2898310f40638bfc834b06941bdc58d003a0aae05a80ea834b02d483780b5200602d402484cf07f2224c2bc85950dba193480887b681f737dc3d540b5816a19bc0d240b59186069478184c90556179c05a89c719fe130437a40b5855612b478384d112a202d47e280fb06f5179e26485e70e790aae26482ab0bcf38740d242ab929e0fc427582aa8b1f15cc2de43ef87de22f20d2c5ef099208240d24525887a1eca108c35d0b7906960d28f03099214ac29185250a66378c2f341a58bde3d8c0dc804904223c1c0d28a05158e25242c78a0518c626c22c7c64b1c262cec52341a5842217bc2c6801d009213242958517034a0fc42c784eb104226dc504862b14990846783821087df0fdc466421187de17bc7b18049099206e444588d710ba22742b982c11676144c0f386650b8a04bc38382111f1a16f21f7cf0707dd112621e87f087df0fe40d2c0490bde163400e8fb706123d8c0dc86cf008e15b426481c71326069472b852b0a660fbc1b885230d0e3ad422486269327325443d46cf912a21543d28513087a2d1c063886c8bdf1b3c2f7899d1e0e12b44c98950803f163400f49b5809222224c9c9931f892676024858d09a2007a4c9c6ef0db634f45d68d3f071e0afc32b86dd0c9a21f439b8c631c86))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6458283f315d1208e26a8c409033169c608480d9c5242c41948a4506f200fc6de8b1f00fa021c1b78d7c8fef11641b981611be91fa61f18fa48fb7450c18347b18f621f7c21c87da8f6310f421d89be8e571ec421c87ac8d4f203421d8a948d131aec361853b200e3c62337c1fd15f210ec41543c995de10f441a42fd908e10ec58e427d8f6610ec473413b879e250a091c6a71e260be41c4868881f7048c01340b5993a43bc71f40ab815602d409d8a0304fa1fdc44080691c921b9c2e480fb07e2118422c817108820b74710850c81f7425c50c83ff08c203ec4f8427d8b1a04ec36c813b031602ac05a888112420ad403d845d06f205547939068819f0fe484b40b585fa033c05580b50b5601a42b98593146e1b7205ac57300d202ac06782fd1d8a144c05a87bf1232240413e891a816b02ac06782fd00d2164c36e86970c9a02d410484df09a60f2433789870fda38d44f3466f89be0fd46a683090b97317c1bc43c9941e285c19a8a0485fb04ec4f180b4857727dc17e8d930fd2164406386dd0d2e27dc86b89f8819f04ec1ff872b016b0f24055898d13fe033c2d5813b00d2287c2bb85930dba193415d80b50cde062c2e586cb923e12fc4f645cb970e03047a842bb87920aec09d43c9815601a452085730b96033c05580690d96080423385ab0b263ec46a586dd0db60c24019864d0d86222c21e83c9061e0efc3ea8e3f102f0994407d02d0c611b2e2b98a4e8b9715cc034813b07fe3ec418482c316ba0ecc848845885fb27dc1fa89f8819f01a405580cf05fa3b14288898d0fe6285405a8f6885fb01a4055813b019e062c17e898d143e285405a8f0f0d9603045c3868685fb1444705903b0aee158c85f8c81141d033e055806902760ffc067851105770ffc2308171015627fc034819d1c6d033e7058577130e377406080cf060d0a463f8843b144504ee055888e819f0c2414840ab819e02ac440857900d2164c36e864d0dce172473482bb117102ae17e8201019e15e4034888104c202ac241813b101e37ec88585790b261b7473490fd04c237ec01785cb1a71203e067888105fa02ac09d82610af201a440b8818827709842bc8069029a0fc46fd89b5192902ae067888104c20bf42bc8069117237ec05587b9018e235a055c57900d2164c36e8e69110209846fd80c121fa16342b191310f72208c1ff8c2f1c0e0c1c1d283091d6202ac09d880f091a2c5453e83f7205d04ee21d813b223229ca411c88104c215e403485930dba39a46fd858d01563d0c8178a78902f45dc54e480f80d20a42405cc5f04610bf6067857900d20bf42c986dd0dce19342e4916b11010bf62c6880b03161b6481d807b06f22e1c230906905fa0f52405c0cf1569069621e81a48ff3119c7d889b91b41052e0a584608f432bec21c8b1a8c631ac431886a68efb2c6c21d88448e57053432a83291f7d1bd652383f714a91b6681d801c8d9b00745938a0708ee3b1c51981c68d5b317c33082308cf315e42c986dd0c9a305c0608a1121f915067b389c086af150436640cf8af2033c03485930dce172436d8d3d033d04de03d813714ca388c37a42d781aa2a1a0d2c439102105368588b1f0ff64342067c357019e06942bc80690b261b7432682d7029a19e428988ad218a1ea233cc9050f86404449c414d834a01a4067835705ae0ffc33c8557076205346db42d78af2164c36e864d0b1a0a7c35688ad0db20b5c4d246d98af2164c35688ad0dba158c1d383f50db2202c21e87d90e561fe42698ec88db3102426f8d1e8d5b15e42c986dd0c9a0ffc529877d0d5a0fdc36c89a48efb19344d086d99292318a356c99107fe347c2698679074a156c6d68ed10efa2c7c1da467987fe4342315c40905460dcc22c83ad8722019a1d1d04507450d5e1ab81a500d215e42c986dd0d76193431583ad0cf226ec4d14679835227d2315c9ab102a404454c43ad867e15e42c986dd0a223ec436c83ad134a268c1fa83c90d590eb62bc8fb10b261b7435d8da100661b0c35884670a221b6c2b1826103763844758862b077e02a41d686788db31a5c6e687d9134a453c4d14357819e06941ab44ed88ce125c7f484a686af01a41ab85790b261b7435183ff0db2030461783d9060e0e941848fb1154a26ac5468aab0f420fdc7f186eb09da34dc22c46d98af2164c36e864d0ac629b460b85111f621f6427b830908762d744d3435780d244c42bc85930dba19340608a6d1322284a067c0cf034a01a469a83570db24454405c5790b221b7434b880b134a26844d189ef1aed202e2bc85910dba193463181b91ec61cac8088a8515260cd454d472b9016203c19a88168db30d5c43880690af234d42c88a0d0db90d5e03485791a6a164436e8a91135201a469a89411561033e0d2857900d2158c54584df019e0d5c2c886dd222a31d40dc8e91134a268c4c8882285af404440740cf85ae3f6c06b80cf0e561b62545c1a50af201a454583570b221b74548d1151562158c7ab4a8b80d2100c32e826d074a136c4c88dad15652a262888e0a927710b40b38df4834b06944f1893a90471a5c1d38d4d10463ac24f7c309066a3edc4d649e3a076135a49dc9e300d206940c5893b207615e41dd81a90b221b7435d8b8713dd24ee060893a93772ffc4d0493b8af201a42b185930dba19344dd8c171276) (q (ReplayFast.packedGroup 6 0x28d4485425b855204b42b9825b0b261b7405586af025a164c37385c90db634f448e893f175a411c794838f14091abe35d8515209a39fc3578fc6855315cc12d85930dba1934154891d0f9a2434808895488ff04b4055848308fd0aa628a904d0551096e12d812d01560adc1d9425b84b6392437385c90dba04b4241858d015602645428e7f0812118422c81710882143428b852f048e0b7442c40999796026212dc12d01561f4412d87d58a3a11e4864852f09f635b41b28de31b1a2e423e8c12d0156120c2c986dd0db61b9c69e85c908fe207c73f8917033e24da23fc36b1af63d8423f83b7158d096e09680ab04b6164c54286dd1d8a1f4434b8e7f0a5614cc28b82470a1a110422c845d07e205c474189388fa3120c2c684e484b716342418098825b04b42648f75025a1344241825b0bce007a12dc12d0fa204b403484c906d614cc12d897c8fa301a42648483090a217439589588f7f145c34442a9855238444c546e986d632fc2a4854706b60d846b68167121e18b20cbcbdf0d6e065c2908ea71e6e1172357c3b106d6320c85b83090042254c24b42e98aca1f5c3ea87df0fc61f7413388ce830b0ba4230412d9c9204b40c282b1075e1b8a1eac2b1075f095c1d7412d87aa04b444081851c921b747348a2d21fa06e409581e5191e229a1eac1850d6e145c53882b9032a3a9a192c3210fb50616096832507aa120c35786e9030a25b476243d5864a04b41ea8e490dba193436d86af0dd21efc862891d22f625523dfc4830bf61a1c808917b12b51ba672486dd1cd241344408b3b13151abe496904d13350f560968e490dba1aec1ea4325825a392436e86bb064a145c17283d51c921b74734856509061abc51c907d022638c434346af9c921b747348a39087639fc762851112650f562418e791b42220482687d0864b14342208ece85cb1abc78191750a5e25f41b18d8283ef280456381f5223d075e03c832518a106164b2843b0f9904b60c282b10b4a36dc0968e490dba39a4326887b111e43f40dc812b03ca323c44e90110f4d06160968e490dba15940c284f703ae3f447ef41d79c921b7435d8fc705520ec456386e91905061672486dd1cd2120c28a818510aa43f455c8e78830b1454486812d825a061428e86b6830b04b42418f030b1a095c2998a4508121392096c5a51c921b7435d848315861efc5e584790a3a25a486484fb22ea39ec6b6852f06ca007c0fb8ef7002e00840c2816100fa04b41bc89f106120f542b78a4305ca075c73c47bf9c921b742b28ac309ee163424187bf0876026443c8fc31fbd02661b583751af6395c4be809914a613923dfcac309061efc73c904d1c661f8a563cd6d0dee2b1628b906a950b2a143d84ac3890614543df88551c921b747348ab921fa214a55ccab910ad2b061c88d829573323c71881e50222044c6d283188f7f1efc3de8e7921f928d61888a34832f06140cb47db87f61f6a551c443173e04cc62e4a998dba1b9c3268e690b9202d2549ce3f083203042468927074a381a548c0c704ee125472e4a8d88f241e2545c1e520c908f6047823d13692a1e0638ddc950b41343e3447d9e0643b20fcc47d03f10ece2b78b3282b70ecc0ad46b98aca1ae253ec2bd1975061e7f781868673358419c497b87f21272488c93318a625ea442c26104c62212480c90112062444484890704ce11942b183f51b95025660390e1012929e68408a70875f1adc28b83ae94db145c2ec42e985d2291252acc1b1abd2566265887f1696224a42ec8650996219a410ce89093e2df44ee8e490dba41345fc83c712b120762c68ff9209a208217fc18905fd0e866a183a09033043442e46f58dea0fd4833469f856a2062197c56d0b4e2fec1d88b5d1e9e0cba102c205103915862b685610d3e0f624decf4315bd20a654986e70b921b74734864d137a20a405a8a5484d70eac49340d9802a036483641f984d641420d9c58b03f203748b281b294a70d3c2304a4f869e116224ec0c7093a39f42c84a47818e408c8084a458a5e11840b08197832e18b24e5cdb1202126de4e583f7136d29060c181930c5928ee771801c9473223447588611676228251bc3a70f5d28d61fc8e4e9467132435f806892e3137c19e496d92e214444b64a19820e1182509c479098d188e0f283590c452466128852e919f0eac80b480d946a2032395c72b087610f4467463d899218f403440478a5e383410b8379008e2462508d07f00f91ba623186e8936b18b41ef4145828a26d401349b9942243e24a9c46313711f1e3e3843d0876254a508c55b1a05279e4f283f513cd283e88c8a031a7128361a78d7a8f8f1f1c21c87ca81732ecc05c4a058e96374a501c1e50222369249ccb35127127e6190837893eb110428b914a812b309c04a44f389e626fc35385dd112d27c61bc8fa912f927be1f9882e906310e421e883080cf019c23045459c2228a21e1c4f1168e2f242a283c293c711fc4dacc0f13691a9e61a82c11d5a28ea1a4cadb21c62cb21a2c34506960d0c1a38d2c868b30141a283491a5506960d286a6937f28e415e82bf13c926ee2b28c96937341ec0f549b586d20e724d2d0cb06f126466648d0f04f633da4a4c023066108ee28e823b12d1250628e8d0a924311dc19d491b92d2414c272491987be07bc02f8144808b0114198482b959e) (ReplayFast.packedGroup 6 0x6bc03d82b518e201dc74741af814635620bec4c9047603aa05cc0030156120c0be84c9099602e4275848510fe0fc442e8d63112505f600180ab02fa026405c816d0ae619540c58f2308c211041f885910dba07dc357417d817240ec04c40b98906000c165858d053e072474480b919cd05b61b58c5f06e901de03b8ee082cb07cc626414586d6454208dc10b020a2e1a00fcf9f1381000e00184d10906046c54f801e8237000c03484d10906007c5e5825e812b056c838408f8566056486080cd214901867a38974800701840018099056636dc6ab800101aa06bc1b8824880c30264159800301aa1af472540038132062404c800300f6430412b8ea70d263132001c09900c235fc001406183120262001c08f0572000c28b8a70800702640b28d57011e05b484382b3012201840a280e709063ddc001817d172d000e1598002811f02641598177012a01840b2808f03f602440a280e70906072417f811b036e14a42618e5b004a42641b785b306e631ac60f8c611a5e01541be8a4a836f05dc2418f77098e396c0bec02506de0cc41b941778a9a3bea08dc09905660b540988411198241cc090903501fe2eec5e88c4f18320a9408d861b02ed059604c81451e06063472582b301ce35cc2918a1b0a55000e0018e3a828b025403081650906051428a896c82cb15cc2c886dd0d7605946d08881209a24420b2c4831d1105162418573174e2082073c0d3203d01c61b5807106e9018604c8d7f21f2063403081db05fe094c0738b93047207aa073c099012a35fc03081db21f206346ab825b02ce428422540618132120c04a81c905662ccc0308e8917c1018603080991afe43e40c6823d05a6059415980951666120c363824d0655018604c8d7f21f2063417f8291013235fc0be809505fe3904123807700c243e40c6848303920acc599854b1aae04c4177825b01ce05140db81e50426207419f8e8917d62f0c5f282a9874205d2109c09909060cac36382130222165c36e8e691b661ad449642138b2e1b742b986f7090607241098bcb120234c48108bea84271a5c2e98483003e0aa428a821284b735fc87c862d106e35ca0bec0991afe43e40c6825b047a0b4c0be81652181096e04c8d7f21f2063417f825b052305f431688371b05096e04c82b31ca20562126c95f209a15020edc16d1a920b4a04ac0990322118422e83f10882076c04a85970dba07de6d981f6843f106449941f790ae2e2442a41db80f63a9c64386b6812b02640c8846107e215cc2c886dd0d76117460382b3012a220435586890a761b1c28b830902ce14bc5608372812b06442308d571afe117427d8c070566063435580950d8e059c12689b4834b009477e412da09a24a2092c2b10dd1047e20187fb023d026609284d10906007c09680ab179604b409284d10906007c055825b034a07dc26584450132104c53b84cb0aca385458e4099899616342b2848306d640dc04c81db14ee283c33185c51b0a142424884188133010404c41f7824a1344241801f025a132c10f81f684b70694092821f09a2120c00f812d01561ecc26584eb17960c941f88805212a20b210fc12d09961344241801f043e02ac12d836b05760a444f580b9144642bc50e42bb89d62f2c19283f1212e285a12dc4cb01564324449421f81562f2c3fa41a5825a049426884cb0906007c0fb81a501561344241801f043e132c264825b1352277428e85311a62091c63f425b89a2120c00f84cb015613ac2778bcb07e2145c69f89ac843f132c1b590c9206e0dcc4e283090bba273a0fbc0ab1796263a0d2c0ab17961f8a092c12d04b604940d281f70402392437385c90dba193409680ab09ce02e48308ded14e209c41c7821f05b217fc1258f1f0c821db42e3421f947e27f44098aa9022617da0fbc5730b261b7473489d30172262c3f08e1b1335075e0638d8e834b04b409280ab06d6069436b8441017237b20d2c12d0b1a0494055825b011211fc0eb8d7b061213cc0fb8ded0ab626ca0cfcf2913ea2eb2092c1a5064a096c09680ab0ae601042c98125025a02ac46785730b261b6c69e80410b1a120c0cf80b10a2e3f9c3538a70833f15cc2c986e70b921b6c69e86dd1cd21934096821f033e2ab451e8a931ddd087e3e889fa824b1b9c2e486db1a7a1b7473481250d9e067c4bf82a7130d06962b9812d0156096c46780410b261f7c36e86db0dce19347348d3d0b92087c3e681a5033e164c36d8d3d025a1f3c76282bb10520a9c4f242bb8dba0aec1fa89e715321fb215dc6971802393c3f38495181906962c986db0dba04b42b281a5074613dc3f782bb21fa12542468dde843f1b9c2e486db1a7a1b74734812d0156233c020821f05d21b3c31585dd033e261a315c3090c55233e2d2851d12d214bc40fc0a3043216ca3efc12d0156096c02085930d5e1b9c2e486db1a7a1b7434b8483003e1f7c51a89bf10520eac3f782d9048e14bc28b8fe68fdf2a6c4fb846513011f7e2c986e70b921b6c69e86dd1cd219343e6c12d0f9a067c3e847db89ca14ca3e8c9e9016a1fba3e6ca9513f6404440846af8dce172436d8d3d0dba1a5c092821f146a260c0cf89a0843f1b9c2e486db1a7a268c0cf8984824b1b9c2e486db1a7a26240cf89a680833c0c1b586e91af60dd40208073044a087c2978da5194e049431642a9920e))) (q (q (ReplayFast.packedGroup 6 0x55c296823300dd055e00c820114f62cbc0f380dd00df07245ee401f870a305431d4019851201bc2678019003e218c044829700f60acc0b581251cea0d8c83441259bf20bb2037c01f024a218a00cc863003e006403781258112049200cc01f099e218c0da8019125e000c3d0406f90c6006400f81db000628bc2bf8b2f14f60b040ab84c900de044471885c50e0e2d3c2de41578b56133c43181570032007c0018a2f191e0794290415788ce198c33285d70ab2289c6d0406f803228bc267886300f6007c159917f00de055c06082990646093c6268c7103ca06e453d89df062e323a191cb9320d1076e00f84cf10c606d400c8b2d145201a40ed4299803e133c6ab83d683b7006400f84cf10c606d45968189170e030489589da8033006400f856b099e0acc1914019803e133c7a2807b03b6000412b8b851dce3bd414c80191dd9076e12b8dfc833f055c0f28f38803f007c4318481003e218c26584cf00f6067c2d5856103b615cc72486dd0d761b0c3fc8ab506d63144864830918ae2aca2b0c8a3003e218c267819f0abb0ad47248b9d057a1b7437381711cd217248bf855d05b1132e2678061033e2ac45968a750996276a2aec247022244bc62644cb899e018479682630b2e309478484cb0dcd067e0cf8481956e133c15a89df090229ea0cfc4cf00d2067c0ed807b2201067e02484cf033e018403b87a0833f01a402484cf00c201dc514819f14ea1bfc7348a0e893701246f6446b84c60af42d585a90af614642358bb5187e1bfc7348eb1193a0e945b444718afa15cc4b1431d88ce16ac76a8539187d069e63881a71899007e2b584cf063a0c8c5aa85a7003e18fc52c401f899e2d542d3801f099e2d542d381db06ef0af424d4323997e24c218ec4cf056a218a116c57f058216f437f8e69191e280c718421d837228ca0e1c5ab08e216ea0bdc58707b5045e57a8a6b07a6274207dc0cd0ada18d41ba40cd8aaa3b4c03080cd082e12941918f010b5e01348848085022e08b2066c0cd01f6128c10e40fb8b5e155419d83230d5903362aa85af019a0cec3308228819b03342aa8b2718bd0336251837880c315b415a807b00c22e1c8bf80b31ab21a7c73890a501222692030d05f00f60ad40bd8ec706ea3c0c066815700b6070c03083931ee21b32066ca65063a3c0c066854103890186030837701f506d60da854189ba1b32298cf1712ed148e03d8fce836b06d4290c257189906d682f81b5047e3daa279ce350c961a84709869b0c461ad2265c1b90b923e12263c5690a12171460981b917ce187c12381e51a51126e24d80c11c7e192c3268e130ce2458c30f449b80f60ad45c3815702e2394a240c2bd00f61204338864d1cd238fc7929008890342247368171048e45fc638811121e910ae2b38d68826f329481d813683ff007426f81fe850715a4274404383220acc7e7804305050f762b484f687870f0c66543b58822112a148c29112250c6e0e490c317dd071e02181c680330064181cc5f009a021c6e489a485271a5c32690c5049310f45484217857a132c8268a711bda1be42ed41d9809241320e6c09d0cb502d62e485b70b8a02d20d9c2170a59034645d82bd1151025647e88cb066a239203ac4df00ea0cec330852e80eb051c297402389de01d404a858b004502fe2b98fbc812b000c055402380ea15bc01185a7076242ac5fd86e101560a4c0118bfb00ea42ac05583b10dc215746d480d1017d008e011855b08c63c0c3c880d107e20924184809500b606e424d8596812b0fc403a80950a2a361a04ac3f11eca14ec434402383661b8403a84831e0601dc0e680950606076401184db1b8a0002181cf0303661b8403b856f052741e418d899d05260de2011cf030dc2120c0e680950046076425b852f0cc23f020ecc10d1889008e24181cd1e06131c291836f004610aa0e6c56f004a3d3c0ec81cd06de148c26341cd800241a40e683dc836701d42b784830aae157c7e48f0300ee0ed40ec81b30606131a0d9cfc91e060ed42ab856f20d206cc1eec1c903f101d603a8076835f162c4a0407588f243e428e90c912d235b41b4807507ba13cc2b786e1035d01d623c85a509020ad403a80de89e7154450944ef809201da268c0691d8912a6319852e88ff132471344778a7a2a2c616445186460072222c2cb0001104e299852f09921efa1fdc5691c050fbe1fd8b62801b1c8433e83ed0716003474c43c387c633321d1c01512910e862db899286572f1c13b4327809229c218fc2b9170907560ea90af14fd07fe19381fe862f365471641c5938e009c0e2860885ff11dc52642e98b4e3d120b7c43d02dd0b563e584430f910b1e1d88b5d0bea0c7c4a18560826f0ad432a818b026d0aee316852a854b031c46c429192ba031c3e9428991a210e4473425f856a422a12dc57b0afa2382126c565078503a62d5887b11a2237447888a304c603a211ec881037a21a211cc11313b105ae15982c702d503a61d380e881cf0acc0c480e684270e9c2c084a883f71bdc6b68a0121420a240b38ea881d316040fb40bf81d202fa090cd6d21421bdc28f852102420a2422841f78aca2dda0f9c4151acd076e7fb8a96836f0fbc1fa83f9117d06be2d28a8c81b3317c18b804c817306e4060805a80eb01d406c405d80ba448a03bc0030172026405585a50906) (ReplayFast.packedGroup 6 0x2866c182b680fb022c01f822700f9022e02f845d007e15b465f85b32086033403ece0d02d214ca02fc03f0ada01f4045805f09be128c1bc860f0b660074066816880bf017c2958e850a66115c03e856d01ba36340c886271c1a02841bc40dd844202360668c1080bf01f42b684590e6214cc02f8cef0c8616cc11090b48117137404584a5007e3dc429980a1011a43dc398845881430b8c00083932195023626e84570a6602847b8807d0ada185431382210c71022e26e807d0aaa153c0e985331d0a185411082ea80fb01f426e840b16a101f603e810908b101f67b18195011600fc03e873109922b1447e851702e215ec06e408b832a14bc0c1818b0ada022c65f8447056e060c78186d481171154851839101f501f6045808d0a4d00fe824803f00fa026e520852e80fb076c01f85a50ada190c23984fb1b1900fe01f847309f615b459985a5022e089419c809b0c0e0cec196807c83b715b459984730412086429483de822f11cc1bc803f164e442201fc473007e1e3c593853309ba048419d845d08c214bc61583090a2e132422083f1022e10bc465411788820fc40ed81ef085e0cd408b41ef885e23f20edc42f0f7500fe29984dd024211742b68b33094635ec1bc8227007e0a8403e41b5822613ca0d9c1b320a5067e49a82bd128d05a625184d306f200fc508415790da21540de889082a3102c230414da1862f8209ac37520fe25f2071c15b01c504ce21e849c825301a47d840d7901a0ca41ff80d702b605341bc807d1ea60dca087c1e7063903ce7bc8e6c81bb22ec82088a881670d5c54f8f2c815f0ad403d819f1ced00de2d184e3009a005401b8169021d01c60898e30801f0af4193400d89a63dd2004c069091500160028cdb01e6001466d8cc700120f9c0848cf88013331c0068cf500120bec0028cdb021202ba004c00919861a046b7909e800b003467a800506fa33da002c00500e2327a002c005001e02be0598cf6801f02bc6798cf7001a33d402b844f0a1e003a057c00d19ea015c0048cc3015e037464f90eb1d0d037619f8c5e815f001467c800d19ea015c17c800919860f1c0188dd90cf60c52002c005001a0dca015c7c50895003667b802b19e6003466980531be5019628280dc801b003403281670cfd019667b802b19e60d041bf8cfb07361a446eb80ae801b33dc0158cf306820dfc0328cdb0012330c1c8836319f604d40ba839b026204cc3468cd3001a04a46634135805633cc30e8dd719f602be05785fc80cb042403240e986820dfc74c83ed0c0a1a14317402b80ca00246618371193e00ac09e810919b501960328c9f06e233cc67b8cf90012330c82d867b0d222dc2032c009198603a40328cda81d333e467b83470012330c67b802b026204e466980f3198e03a467d842d1b9d01c60048cc300cb04f4015c06519f233dc0048cc300560d1c038406599ee0024661802b06fe0014679834100c900160028351220d02be1f183ed015e33e204ec533028e105a007c371001d00260818cf919ee027419f80ef198e0f9c1bf800881d30034218409d820633e467b834702a222fa009c4dd1ee2004c1ca88231d25022659080771f4101c61bf80659cce0192002ccf706fe027466d8097193e022467c813501d22dc4348868f1bae3be42f28bb7198601c4002833702a30f9c0778cc680e3025c64f809d19b618840418bb700ca0d7c038400f801e33d209accfb012e327c0288cf70be603a667b808901670d1c67c4071998601c467a40af81f2331a044c097193e33dc04e8cdb01120e7c2f54089976e040c6614071826204d466980b31c7901be5bd8b790b65006605788a3011200640ab8e0f03ce197c03785c50e0e01c412384dd040d0226074808880df02bc13c806f02a205ae05588f480e3228c057801902ae079c32f82471c1e19942ac86630bae03a42d589db08ce3c4c28b852d099201c424c415781d2054444040e982a205ac0ab80af1146099c0378151003203a455881e7037a3dcc8078651099204bc2ac83851f1a3c4a0b5c8f302ae228c05780191c1e198c6c280710831055e03788b30032228c0a8828911e611ac7908f6f11e1054614480af11460dac160822d0a2e452c0f7844103ca368c7358c8e815f02bc44740e980de2ad2057c289015e03a47bf40af815e012447a40e981d21324057412189be0072057c4cf00321044037813111ea228c45982bd1c92126c19386dd08820e3c28b8e690e6a452c4798e9b03ce05441429065015e0462074c4c909b2137403880e911dd02264d4806f8512133c1598019040201bc0ab8cbf039201c414b8be080e300641008e8880df01bc0018071099e0a2400c858d0b4e0acc6088a75145205ac28b866d00d22cac59d8e131eee1b6c1a4859680e30a2426780891afe355c090836b00e235b4831862c8243133c144806f0242169c15588a311e206d428c80190b5615d42c986dd0d861b140dac0190b562cac7cb888082d70a2400c8a75058201bc2c7822d0dfe2cac7348b3a8243355c090806882af133c14485a7055501be037815713bd01be26782890b4e0aac0378b2d02af133c14485a722c101be26782b30512169c30a801914f606f46bf8d5700de13248b781fb165d04866bf81fa80df0a242678d571afe048426782b30512169c30a8cbf0032080453d8b2f03ce)) (q (ReplayFast.packedGroup 6 0x3541fa80bf07e201a41ab8b0308fa0bb458040b3817e02cc06a8577006601a4544803f0b1a038a06ac03f0b1a035406b80e3953e20aa06bc0bf01aa035c01984d081af144405940d58b1a02ac05f803f006601a406a8b1510562bcc44080fb0dba40ec149883881ab0fc476280fb0a221b6c1ab84591a7a11f422085bb162502fe009803fa06a035401f83f1017d035601f80c100660fc403489bd136e37742888299226606e476d40bf8cba155c5b2815b206e36dc4fc836f029e3bd201fc3f1006601a401f9131137a0a646b58309060d00fe1f88329060d00ce05f83f11c9a00fc39580d7007e02fc1f880d50aee0fdc01980e302520c243fb40e380d220941f780c111023c74403403387ee01a421d803315ae0fbc06088811e3a29ca019c43b00d215dc2c986dd0d861aec1fb83bb02523684019812303ca02641f8857702520c2403485930dba1aec6d081b90db6119c69e8d09103607e407187e913ad038e21988a081ab035c01f806901aa119c3d7843b0ae604a42c983090dba1b6c4e4843314c5035e01f80bf01c6070c15580d710690aae0e1843b01ae2c220e1c8310fd5038e01f80bf07ee038c06b83251189038e009866e81ab20e421d8b0a807f0fc42c680d5007e20ac5ae80e303860fdc1948b1483870ca446240e381320fc42c680d5007e20ac5ae8309167e03042d580690ae603ec36e86bb092e14f46fd8880807f035405f83f101c602642b9812906122d741f884590882398401f849a81c70fc406a82ab16ba0ec45fd856f0b4e0b1c05580fb0dba1b6c3618d3d03860be41978f4f0036038a17cc329118a0fdc58942c787e2398405f42ab817e004c1ab40d587e22d9406a82ab07ea0b1c05f83f105f2004c23e8b0085f301a4176c51905d70f8c28642c7817e004c58142ab81aa0fd404c88d701f61b6c69e86dd017e15dc1fa83f100d204a43f483091e06116423e841302c23fd4344844114ba091c6c18c7b221d035605f85ab07e201a45b280d5079202642b980fb0dba1b0c15583c502520c241b9847d06b23db457842ab907210f457940d5802602fe05f801907e201a406a88330aee0fdc43d912916c603046fd82631145035600c83f100d2169c5fd8b3f16ba030418480d5137a21ec8958d330d820a6489982c7037215c419540d596ca006205fc01907e202fc06a8b3e85333ed446240bf817e402c00c426d9c7e228a05fc0bf00320fc44de80d5060e15cc184812900320ca481c40bf817e0fc441983f7225201a428688490032146413640bf80320fc403480bf109220cc2b983f70b26292436d8d3d0fd209b613684db05f902fe14c801900d2018403d82eb20720de405f8b0e853301a476182990556228c00c8e6905d62c1c5878415055e21ea175c3f720162922155c01910660fdc2f38a48853340cc4b242898832228a010c88100d2368200dc0210036206c1d141b389ba06ca10ec5791b0a1b7c631821d0b250a1e2b48be71826142412381b90b8a103c11442818a221342015c36b00561bda133c473104d093e2c48dab081a065c7c0833511e109165b782428477317c0ac422d8b4e14c2104cef11475071e21c8ce281bb3abc2d78de5038e39bc06e81ca840f1444276420590320d120fbc245123106de6248204831b10f45234081810206320cbc8c3032e457c0db41979186065c45587ab036e1cb461988890eb621cc0fb88bd2022192c3268d3d0ce2368c79482d9071e374c7c481ee83ef21cc0cb88ab036e30cc3ad8889081607dc7508c1702e2192c22d8d3d17e907de0db8c331112065c455875b08161eac0608b3f118222fc21d8aa2832f06dc0cb840b1185065e43981b71b4e2224130857f053a36ec2d188bf118e132426e88c5118606540cb8d5d22d207dc1d3909d1179065e00988c50a2a144442d81971191074e15e8476836f074c46188cb036e012403b81ef802623120dbc8731196392445581b70f562a6444d41b7918622ac465818b0caa11740db84411e2a226a0edc5110ff1074e465887303a6132402480691112000c11d88c5002618f4519832903723e2c64a41d383a6231400988c283a7232c4398e490dba413442d8257090614cc209852f09ca1474464404380f6010a0d9c1b30d7d033628c85f0801b3dd426e88f5001a3dd406685410f6507161fc88d0819b3dd443d81c509be13242ba82b1019a36dc46881a9018e37a450441c59eea071442384df09ad071626f8add099221ec5158679035300644bd88d08307012414b8b85057229e20bdc113114505a626c848482430484305801c827306f4233851304c6079c20c8ef3174a1944018812f0ab23a8c27e850102720e24702413588ea071208bc0c711a103ee0248e48814313540bd4095816a1422045c0c7085501f628984d080bf3b74297403f83520af437a401380be118422e8f03007e15b403e84dd207e3dc400985331d0a0e542cc852718d242b470b82430b9a0a0406e868b21960a1a03ec6d900be117401f856d00fa3d8c0458cbf0b661554066833b188e04d2045c07d0116281c62f408b80fa3d8c02f845d1e0600fc1ba90430722154c04586d5220614ba045c07d140e017c22e803f20863d8c1ba83911d2613242a984411e06028429785170a1a025203ec05f08ba3c0c01f808b00fa0dd41bc90430722128c2a9853301ba) (ReplayFast.packedGroup 6 0x13c001873680af004c39a405180a203ec02740518e521b740a080571cd2028461e81271cd2174c0288055017a0192050ce69024e02843b28eab0ea5028602780031cd21b0c35880a1009202ec66085490a8e2b1c02740bb809e000c734805300aa02ec3a7870b087a39fc1568297063e1d0205dce690b9e014c0288eab025d015e36e86c31cd2013c02b81270d62028405d8002824f1d5c755876e80af1a8c734805300ae049c0a18eab027d02ee2d28db90766013c0248e690ba6014402a82b100ca3a8c28a80bb1d89050e3518e690eca3aac093414182c6004c36e8e691d5621ea09fc69b0ed1049e0298057024d04be0a1870c824f1d4c34d875481432204755877080cb1d147558740809f013c050871e809f014402a804f02e21cd40328613025e004c39b80bd9d461c8a032c0bd00a60144859872f02861c8a027c0bd00ca014c028804f028204fc39a843b087a03043998b5b0e5d013e02787250c22361409381b918c61c8a093c6111b0a013c39280bd00ca1c8c8088f730e5e43ec39b404f80ca2dbc0278723037a1cda027c0a1024e072403280a1009e014414d8e251935049e5b78064817b013c38440bb8eaa10ec38540a18142052405e878d0876049c3bc805311460af45cf87888143052439980bd024e014c02b80bb01421ddc33385a1085102ee21d8065024e014c02a81e30d5216842e28705166e1d9c2218b9f18662eb405d41e380ca014c02b869b085210942208fd50f0102f60f185a10179078e0a4804f0e2a014c02b84290e2102f633380bc8293010439d81270292078c02980550e9e2cdc3a841e3829206ce755872682c7004c45141498292019402b80550cca199c2ac859d0d62140c39c81b302c609143b741b38eae063e009887a82c701942c3805300a2050c0b1878309b232643ca416380ca014c02a90ad03723bca0a4c065009e014c02b80550e1a1c6405e86650ab21ac428187170e7242b40dc8ef30e1502f6027812700a601543868b370e1d028609380a080cb1e64009879d047202f43c2856f024e013c59982b700ca01043c940bd809e1c6c0ff875880cb013c38d805300a210ec03286a90b5a05040b890b304861e12027c04f0e7d0196029805708521e2a027c127009e0524032829b00a6015c0288c37195602f466a414980ca014c02b8051088a0b2c3bc81630eba0afc0a4416380ca1de4165844500a6015c02882bd0293335c05e8cae81771d7c15e875c80cb02ec0a48065017605240b182330a5d058e05d81b3031d05260a4816320a602ec0c7c05300a201543bc88a30e961e5459b8665025e3a8c43d416380aa014c05d80510ef2228c3a58797166e144c332812f1ee23a2410a41498a2e02ec0a4805300aa1de44518ea50af605a439c41498a2e014c02b80550ef2228c3a58797166e144c5f984fe817b15ac0a440bb831e01ec05d89b100a2015c02a8ca3017a32bc30b8b9a817b015c05d805100f602f465a82750b7232ca05ec07b00a2015c05d89b10dca32bc12f8163191609d405e8cb2831f097c03d80bb04ea014402b80931362058c6458cb31e7602f465740bb80f602ec0288055168a2d5205ec3ed04d902ee13a825f00f6014475980bb0b12161c165873903c60aac1168163051102ee12f8eb30ad60a7437682ab017602f40c785a50a0d0aae13a807b00a60144648429d84be436c78b4289851209b402885b907da3232144c051196232241f6878884eb097c225426d8eee0af43b340a18ec23aac3a8404f809e436c0508b54845b328425a8cbc831f3c5c79e89748143015c02880550b4e2eac03d8b45045a2d32027c1270142101c02784611dca05840c784e31ac90286391840b00a20154619865516e61104144826d0eca1d8c13a858701420f6c3b784c9062216d2144c05300aa1d1c3a487450e86161483b42758ec61d9c19a873884db014c02a8ef3037a004c39b4127824e048c39f422d9e7a08b211cc79f0d621b242e282388487050c3ac42398eea3aac3ac4127824e014c02b87990f1a00dc3c483ab10f6101400c84270d52171475588a2824f1e6411c82e90ad633041b5897d010611ec093423980ae015443d88a30f2e3aac33285590a061ac439c87951a9e090a0ffc05300a2050c3068e131d561dd20fcc1ff003107de277904d10f5073e16281ce83df09b443d41d586d61d320e1c239133d064e746823082bf370c0264151851221ea01bc29d006d04a652a8f72806b00d4181403781c6168c26e812311de048c2d18129006e369c0a884c9111e09847e8886304ea14547ec4151970a35740af81f705a5053e15990188253048c8a688f081c7048c43d403782f203042a883d901c600dc091c19502a100de43d80c71b4e1ecc159818920320bd404f803681c7398446840d7931a031c3f940d5962e075459240b389ca147448d403f8c660bc2019c0b3007e4274004c03300d23b1401f800901560fc406a8aa701f61b6c22c8d3d0882359c53440d5807e02cc32a8013001202ac2888aa5106a03ec4e68a9914cd02fe0c990b2801300cc00483f70aee02cc01f80690b2602fc288832503dd02fe059803f017e0c9454740bf910200fc05983250caa209454c8a50816700fc1f8806901aa0fd42bb80b3017e2a742c986e70b9211840b88f8f05d502fe05f80d50066144400440bf807e)))) (q (q (ReplayFast.packedGroup 6 0x25c43d809702923fb40cb803707e220f446888a30432444458d4097986601fe03f80a300fa025c04c8a25107e2be40fe8261018e3c3c09c83f109d62c6a051c07d00fe026484e8b1a80ff01fc476409780fe276404c818f13a901fe01b840b029200647f6819710f620f451188d102822c1a03ec01311cd01be273807c809f09e404c803f156209e401f8099102a2a944d58ed9115a02ac3bd804f182e030470383ff017e42cc617855b08b2058431683ad03d5013e13c803f013220545528ed9115a15e42db86e7064a16541fb8196807f0afc0278247007e3dec538404f857e15e42ed803f899214ac28b84c9057e15e47138c7c804b03544274009965207dc4b7400781ae01fc00380f7021a0024012835301b2013c5cc8c6718b231bc05280e8804b028c004807f0b62040408680f700de31cc5d084b118f1002603f85b1004a15b40e480390cea0404004819301ee025c5f1810703ba001c2a1854b0c660a5401f4025800e002401283550a6500960728025027a05fa012c0a3004a039438e80c1000e01fc004856d0b6215ac5f48c7306a6319c62c90c3046208a404b80f7047e2e6405280e918de18cc0a684b7071904f6003807f020e0a8c57640a38992028a072c07f01b2013e086804e81b30fc403f8a191705001e00485b121e2202c62f807f0202043406c8197004a16c42b5856f02b20394003815717862d045f4813d13de05fa0abc0250ada15ac861400780122d7c5b3820d000d03960cb856b0ade25741488b7507e6258a06cc10700fd009603f8107004a145c22080d90a1900fe025807f01ee043400485b10ad63adc781803e81b30364012807f001216c42b58f030092012c31990f281b3036401284410a2e065c72283f702fd036603f856f01b2065c086810116ea11840e240d980fe040406c8025001216c42b580f70096039478180490c660bc475b40e5958a009206cc3550145009603f80d9004a0434072404f82022dd2012c0250b6203040ac8c5f00fe043419f8025018204c406c804f02ae2f4463782a918cd009603f810d00fe040401280d90ade145c004804f01ca055c6148bd118de319c1c088d110f6031c1628abe82af15bc1e388d081cb04042b7903516e9013e2b7815711a203940278b6c81cb0024072415780123164072c3530a65009606c856f00fe15b40cb81c5021a31bc0728c5911a221ec01d83a306622d640128b75036e075a072c56f038a15b4633834d11a20c4417d40d980fe043422d407f98720dfc03f40d7801214ba051c0090a65027e06b8a14809f0fd40bf40098012027c06c40099e060024072856d153e028c0e48529067e0a7c5f2804f17e105365cc8c671806313c5ba827b06fe097a072c0e5046a028c0a640e5814603940a6c09f04b903962a1854b046e028c14681568013027c004856d0a8e150c2b582550556060405181c921860b240a68e41098603920c0c00903010aae12a8009048e15b42b580a3153e430c15540e58ad623f47f080e484ab00242b586370302028c85186391dd212f425788fc8303028c18d4009813e0604024831f18860954086800884ab18dc15d4181a26e15b403b88ee829b16c414b814d04aa39d40e7818105dd0c7e14b8c428593024404382ba801300240348c72829b15b42b581c902990a7e2b68e8882af18dc2b5829f0ada07245f083fd02ae0b2415f8c30863715b42b5831a862f0af43004315881211f2183c4f70a121bfc12242338aca14242db84f70dfe19642bd84651caa3ca460b8887175a02a428d83e90465061e05a870682cb098c1df40d3856a01ec82e81650146151c6388193210a061c069867482cb09440b242fd8ae6085a045c43d01150bee43d81a910890be688287e6845701dc11542f58f8e1ec4826866e838311bc23681c103650bb62bc8575200212ec3fa8a0b07f204ca152ce8902a107b603485fb0d0e17bc4e581ec845700642a242198432137427082a484331374299408d811a004c2b68cbf0895023603a913b1ec61e1c7494075811a01d425181f1844e0de2066c57b019901d626982f500ea248410c8661045607c42978f5906e901d617a837905ea128410c82ed00e9086626f84dd06ea0dac1e591270a52086448d42f589be317a0b5c2eb002605aa176c5291cc90bae158808c85d3317c7e742459e522eb41c782610b6e177c63182451af1050e0de814285a7102c0b942c78bf214fc37842c59e16142c10a42ab90f62cbc4b9801f11450a960a3910906790a7607d8b3d0db904b60968994851322940fb8856809f013c1c14275809e1a0a136c04f0869097e02785d0842f013c10b424d809e37aa056c04f015909160278e4280ff013c03f4243809e2ee211cc04f16ad08ce02786488023013c008422d809e107a10ac04f1d3507fe0278e8683c7013c6ec41b3809e10da0d3c4a908b9058e1cb8b388293101401b41438a2a36ba0a0d011018e3c3209fc1bd049904e60638e8a825f0d1c0cb41278686065a05ec341032d02ee0c99144815f0a9444140a1a16e156c1ce4065809e04e202bca6520d2180c29540558a2e02c2029c0c1015d014612b86b71666069a027c04f00a61b7407d872500a61bfc36e8671009e014469d83f1175a1104625817108be1cd2029c0531cd206ca029ce6900a2014c02a8b370e9d0146394805700a2) (q (ReplayFast.packedGroup 6 0x7404e84c909a60bb42c8830902da038204ec0b908e60272070c00b0dba1a5c72788d0807b02e401e80e508e61e3c25185ca807b02e4070858d003a03a4406803d0c5103a605580b901ca134c632917481cb001c05c8cff0b1a038400e894d17ee1a2c13380e50ab615542a781ab1019039641380b881c302e42c6816b00ea099a06cce6d04064192067c2cd036502e603b805f80be033c558805f019e02e44ff40cf819e038443d82990dde1b6c3738d3d0cae0362070c0cf00be02e602786550171033e0678197123e26344f680e1097d033e02f8197019e013c3f9898d13da2a6407086ee819f02e402f80f5015502e602f81970172013c3f9898d019e285205cc0ab017222b44ff89ab07f209843778dd10dba1b6c06280c90c9a1a5c32b819d1ffa2ea455f8bd70342110428b80e51c9e110c185826c81cb452c00540b9826202e44c689c3057e0fe43698ba901ca2afa06ccdd1192a00bc1308d3f057e2ea45eb82451af20e3c25981d103c602b437540b9817204c406c83f107f2071450a895714b6062c53e864d1cd20a2c69c82032126116a06cc19d0dde1b9c2e486cb05b634fc0728ba88173034c055409f800e3562040c007198101c60038d5480bf017c84e808100be15cc04f80710172165436d917b051102e60018890813f020402f83b101720fc459f81d50065017e0018357000602e402f858d013e15e406c80f70b6e1b9c074859081ef3d445c482f881b3110402f809f0af202040018071017203dc2c880d90dba07b43268dd1229629b417c40f78b1a03a60be806881b3000c2bc85910dba19347a882f90bb2145c172822a813f000c05c805f0fe6285404f8e00810302e402f819701b203a40e2808081d3065405c800301b219bc005807100be15cc1ab80e9013e32547f185950dba1b6c3268e691a7a0be47188c8f21ce044c10582d481d3002c001845d08820a844be83590d4a374450a40d9a13a0362070c3f7143d036600180b90ae628a47d082990efa002c2ca86dd0d460364211817b0f6903665c48a668173001c07382b3060616ca040c003145221146fb88d080e301c400188ee80e301c40c88c0704ae3a9c04081a680e3001c04b80690562017c00180b91a8e32fc00580d91c9244ac36e864d1cd201c40608e0705f1036602f8097000601a44f68f1b03720ba205cc06900061fcc42682611c921b7436d8d3d000e39a42b982b10ac632fc401800b0bb2439c1608c8f09ea106a04bc00701c1017e001887c806b001c074400b8016025c01a805f22be2aa204bc097001600dc02f82b30312040c11d409780163fb4458803590f200d406c809700be04c418c80b920264054072c38f049900d600580d904f200d402f40d78ad2035a01ac2b516aa05dc6cd803481b3002c4468c3301b102e613082bf0c9d025e005821911d1002e07b88ed00be002c05580971cb223a204bc8ed00ee002e47680b9012e07644cc88ed0172025c00580fb0dba1aec024853b06121b0c05fd02d22e1025e00580b911da017c0378097002615044a88018812f02e4005809703ce23b402480f715563c7c4ea4097801602e428988ed00be0a7404b876b03f229ba05cc05f017e039405c806114dd02e602f80bf11da03ec36e864d0172039405f805f00c22752072c05f017e002c47680fb0dba1b0c35d80490ae6076a05fc8ed0016139c4b28013017e259a005c8ed01f61b6c69e86dd1cd203dc02f81310282039449e892b001e359c1c7815703fe387c6ff800b0346046485c40e591da03ec02f88eb1cb2056436d8d3d009203dc0fb81d91332269c0728b9c82df19540fb41598dba193407b8aab14de27540a6c41904c604e20a0c00700be05046ed8d58828305340a04157857a4194156826902320a1410a414d80be23b407d86dd0c9a02e620c80b91c7d0506476804901ee017c2ae89a6827b392436d8d3d1e3e359c007838f1c3d03de003805f05662ccc09e88ed01ee000c07d86dd0d861aec024857300be076c475413d800e23b407b800300be0acc59980bf81f61b7435d804909060c646d080bf004104860dc820881ef23a4090805e81d30acc59940d59c921b747348f1d20360aba03fc2bf0c96193469e8671060a2eb202fc05f00fe22c202fc05f11da239c2058c33224a223203ec311032d017e02f80d501d203dc07d813d153201f453780fb0dba0a4c52b413d80fa035407b80e90ae620fc0ec87cb027a233c42082170ffd04f602f807d107e210c395828081ef03ec36e869701d2017c03f8811115a05bc55040d591ce004c06a40e991ce03a403f89a711ce026407d86db0dce34f42e489992112039681e8d6680bf03dc072809900fe03ec37385c911ce28f41ff90b308b205840b88f2f00bd03de47380f701ca026407d86dd0c9a38fc060841904c601246d986bb0db615cc2b183ff1c0e081c1d2892708ca01fc09c893d155a233c55741398dce172436e8e691cda17fc83240f781ca026402488e700fe269c1ff846102e22e744cc40e591ce03a447380e511ce004c06a80fb0dce01fc55580b514dd03a600989d481cb004c41f40d9849e236a06bc233060d035603f804f01322892051ca332266434c714407f80fe239a04bc01314dd01fe43c80a3012e23b403f801310c2076447440bf92d6076459140a380fe025c0c188ec812f) (ReplayFast.packedGroup 6 0x3ec36e8697000602042d2836b020226e4864802b002a207c05040678096000c241858d00cd02060058a3511a1019e46787da80b34564299404b80ce1694001804b01c2019c02580590126026c151406780ce0094004807701f61b7435d86df0092000c2b180730a2214ec27483090e560204044407391ae0a4c3dc404b800601dc03982b117be095c297804b052e0bcc316812481270094468807701f61b74033800905261eca039c067004a002403b80fb0dce172436e86bb00920de4184853b0e26024c14980730f521e9c05f801881271eb44568a99113901ce36e86970c9a0a4c72e87a904de04e43d34067801201dc07d86dd0d760124001806700b606e453283090779019e0018025001201dc07d86dd00f60ad437385c90d2e030426281b918e2091c03380dd013d019e0b8818b03120b7400c88af21ae22b2023ce3f114d003e07d86e70b9239b4710800e8013002443d402b8b4a04ec88f90a10dee07ec015866b1b3a153c04980b90529002600485a50006120c2c688cf1e0600f40238073044a14cc29784e5035a18b2023c58d0906000c00480ff00ee03f402388cf1296010478180fb06f20dd41b28067016214bc295834f02c21b52033c6e70b92145c5d8824700ce110422e817105ba4152033cb7f0db5011e2d2803d0082233c74b82270442011c1bc85330a3e13941a78067149d04060fa8c0881ff000c069800881fb0024010c5a5009e000a004c07701f61b8c0248003110203f41d780fd00ee03ec36e86bb004206e436188810a22000c23380490a760c244a78089001103f603b804901f61b7435d88810a760c24001808186f208942094009801603ec36d8d3d0dba158c83e811d0fb1000e0408009000603ec36e8049090603f428a81f71b66220401a8f0313c602740c2909d02020dac0a28a0d1cad03f60408009000603ec36e864d01fa220411e821e81fb120c004800301f61b7432680fd10ae00d473c80ff1c6a343484e82a481ff002400181af01fe241c012819710ce0cd443b40ff8012120c001803501fa39e407d86dd218a12542ee890881fb214c00485a50906000c07d86dd0d2e19340248419054a01c43e080fd213a24a2040c08100160024001804901f61b7435d8da10a221934241856320fa39e415280090006012407d86dd0d7614ec1848d09056600f42098e9f06e636246da825307222cc40e780ff0da10206004800301f61b7423385110d8619342418081054a104c25c852905c904661ad800a81ef32746b381110882105404cce81001501b62bb826a80470ec45fd8b39133a2f6c184894300da125a004c099090604643268077009203ec36d811f0012008c09680f70a2217ec0a6893281ef008c004811f00ee03ec36d804902321b0c35d856309ee03dc4998903125215cc29d8da1077e0c241878313102d03de00481190046158c08f84f7003201dc02480fb0db603dc096c5631d7e24944828945115a13dc2b981648047046403b80491b66047c36186bb110214ec184837306b245c4437400982de1954011811f10f6120c09688a31dde0022096c4830a22122429282fd1265047e08f88a3023e21ec24184e700ee03ec08c864d04c6106409c83fc823f195408f40f7809203da08fc119023e01dc02489e32076065c34b8483028a002c51a88ad01ef0af407b411f80ee278c81d80490906215c28a8ec50caa04b40a284390015046636e80fb00ed02fe15e8e6d08fe03da04cc483013203ec37382b7017e046404e85fa8233144428a8483013a14942f780b5126502fe15b809901f61b6c69e86dd023202fc0de80890ac613dc734800b0e7a41f413187c303e642e205fc2b7013203ec36e86bb009202fc29d809d110102fe15b809901f61b7436185630612047c4408089001641f43eb80bf0f79047e07d86dd0ac635ec005811f20fa1f6208fc0fb0db634f436e8563001641f408ec7d7054e1f7208cc09901f61b6c69e86dd1cd2193435d80490ac6368424c849f0a7a0c2413888811af6002c83e87d703a61f62080c04905ea0a7207ec249087a2a1a07bce37207a37b2047c08f0a4503762d289971bca0552047c2b3031203740c485a70566023c17840dd844603740aa408f80f6023a021c2eb008503d61f9819681df15a44b0406d88c601b2074cdc70b7d0396063822e80a7002c2d3809e80a3106471f81b900a5001e003805081c3001c31a40b9800e06c2044c007197d01a60038f4e809f001c6ba403d800e16ca012cc5500d200f486783250642342408f82ff0112278420182c30aae0e9480589f906e60d6405c8097004a01dc0274025800e0b2c225800b1f96225c0128d531a4a125408e8cea81730c841b989f9219e100c161815b06de155c6db82251de9013e0278a28813b001c599403d93f20c847f58e25007a44c4190837306ca0d644fc84030586156c87c85510abe0e94060837b1fd601cc08080ef01fa0a3c12081cf197219a4359827d03de002c32585b70d421b9c21080fb164100f601e806986423fac2f3403d88060c84161815b22620dec1b9836f020203bc07e809301222e346ae82ce803b065c05c8013007a0274034858d003a21ec0d487b2813b02e404e84d301c21bf42c6803d003a06e40cb8013038a132417685910dba193443d8c6303521fc2070c0b9007a065c00981c50b1a))) (q (q (ReplayFast.packedGroup 6 0x3fe15e84f712c231dc5c586ff1c2614e42e0841d2171010e03c82bd0092025c021896118ee03fc88d411f8b4e001c040818f13c2012403c82bd023a3b5c63b411d8402025c09b811d0031012609281210092010408f4121803a1444090404980860124095801c8093144c288804900c20402095c5a5008604ac0808515013e0122095ce590085047e005811f000e049602485150243063c080411f8b5601e404082bd215e027208ec049026e002204bc077012e0ffc08e800b228630ba08ec43b01250356009807680cf019c0394097812610f4011409190f6228c7448c1280bf098c130805e80d721ec11788a2801b037c4dd4007800e0ac4175800d05d1001e00380970039001e12b82b10a5e001c03580911dea0e54243811d08ba035208ec2b1000e01ac04882571dea14bc1ca8487032a035603582570a5e3bd408f82b905d6040429984c907aa145c08e80f70e0615ec06a85c2823f0ac4000803c80d7095c297811d09ce01ac175811d0562095c29784e7211a04ac0d290990079047626d8f7480130024451837710f50026004809a822f1bfc2df400380064392080c00311f502be00180ae81ff000c0e140fd8006067a07dc003052103de00188fc81bf000c86140d18006034206ec00314f503560018b208187000c4bc40bf800644d205dc003210502e60018fae8167000c7e640ab80061e6a053c00315e9028e0018a6a8143000c588409d8006274204dc003156d024e00187ba811f000c425408980061f4a040c003135d01e6001899e80ef000c47a407380062572037c00312e501b6001894680d3000c49a405f800627ca02ec00314c1016e001892280b3000c4044051800622a2027c00312c5012e00188e48093000c4894047800621aa021c0030fc900fe00188828067000c45d402b800620ea011c00311b10086001882e803b000c47f4011899a065a007c3b10015003662f81470175000e00680fb0dba19340078003003a004c008401d8006003407d86dd0c9a0074060801303dd0076001800d01f61b743268e290372004c0a8401190f61ecc08b81ee8007003c006800310fa23bc3da8011114a03ec36e864d000638d484e88d28023003c00187b510fa003407d86e7116a02d4452400f801a000c00e8011116a000c00788a48023000c00e887d0022003402482b30322010c432803511f20354452401d8026004600680fb0dba1934001887b11de0044459801d10c6228c0a882630372028c00c806f02710076001806111dd004600188ef05d60044479800311de003443d80fb0dba193443188a3083201bc0dc80a30031004600188ef001a21ec07d86dd0c9a11cc4518121083100360018011001a007443d88ef10c6223c45188850582087433187012152323c2c78b5311e50076009800300390036008800300420044001800d11dd0086009801d953e017a008c011015611cc593801c8023000c45a803f1121002604790d48007012c0cb800900ee03ec36e86c30c9a1aec0248003040200ac01985ab061a3f7c0dc81bf0042119c29d8309129e00440118b3902c603041ac827304ca18c2011c011004201dc07d86dd0d8600cc2d58467000600240248fdf03721aec29d8309129e012c0cb8f83037e0c3432682010ffa030c4074011804201dc07d86dd006616ac001800900923f7c35d853b0612012c0cb8f83037606fc186802b0b4e1044734864d1c7e030459c804f115a004471f80a7193900460088a99087d0086004807701f61b740108e690c9a000c023807300ee03ec36e864d0012014471f80c10006012435d8e69004200cc2d5802b0b4e1b6c69e8eef0046162c07b804f15790146015800300ee012407d86dd0d7619347348009004200cc2d58047079e012c0cb8773089229a454083b10b4e162c03490dd0045011e02888a680670084004807701f61b74734864d0006011c02c803300a229a2019c03300b200843dc403380120164023802b004201dc07d86dd0c9a01240018201006629a4099841915e606ec61e813d115d011e02581970012011c2888f5e808f0084004807701f61b74326804700ee03ec36e80210012193402d8419114d016e060805d0042000c0dc805b0f71017603b80fb0dba1a5c02581971dd600ac2d380210012193437380490006120c762828100da01740608e3f221901b652f80b500cf013c456405d80ee002407d802b00420a04373800300ba02d461e80211171017661788a28057012c0cb800900ee03ec36e864d0db6002c015841900ba019c036848d1ebd019e02e80210502238a02ec00900ee03ec36e864d005639a40018051004216ac02e872b00ee03ec36e86bb0092125c18480090db615cc219405d801610ec23387b88057000c03b804901f61b74010802b00ba229c02cc51100b10176005843b0f4d016614e8076805701ec35d8379061214ec45340218012008403b804901f61b740dc87130612000c0f8809c8043012c241858d004200ac02c80b30a6501662c6800300960084015848303ea016402e836b06d2449c86e807906e236f2015c00300ee1694781802b12d2432423c821b03ea0da479f80de8057000c03b804b04b2065c02484830b1a1394883820480430084025807701f61b6c69e80030906163403380d300563c0c46780b10a2e290422e8441150500ae025819700ee) (ReplayFast.packedGroup 6 0x7e001801f22c2053c07380031b8a00da00fc00322c2138c00f402181c6000a00fc0030a9a43fa00ec149000500562478eba80271364001400d82e6000a004c4e30005001e10c800381aa004c003800d0012000a009c003000e0b5c006c00700061954451803f020200340de84190c9634f4001801f057a3b04088804b001f15f42df844108860262006c007000619540374007800e003c00980c3003a040423380970aca13c42ac84b909920032009c003004a025c00a801301ee047c0254013820214542b290c900260d6407f80b31cfe045c6a9401580060094027811f01ee01bc009c0150fa9003e0078015000e025c0808013028603f2009c01501020af403c400f800e000c01280eb0992025c080852b1cae121428b835917160072003c015000e0344264804b0afa0054299852b048e145c63e8032800f000c01280970026003c051811f024a03dc0038040801f004c02080970202159401080bf0046007c05a800f0a11008e00a8003004a03dc08f88af016a1c1c02a8bb48043004c0108043009609fc04940219b6e000a00fc0150065004e00a80d0800f028c10081010aca001c7a4800f8a22233c00e40078006028c2be8101001e007c0098007003a0d647aa8851037638e200fc0a30afa04042b2844112761784288809c801f000c00785650132047422080ff0bc2144400e40158006427403b401381fe001e00781188007005400182b3004600840098015003e000c14b805f00323b34003802709d2361413881b901be082423180b88047010c01e4015802a0084009802701b9008643d80138026000c003801f0392037c00080210566064401e8461020a2d82010c003153e004c0018007003e072406f800100422d8401e82e7021a1182010c01301b60114082814a803f00fc0018007004e01dc009800101be04e400380471c1200d41238051003e0072005c567074e15f42534003800621ec01980030042002c00c802718263b344b08e1307ba19c413180d900dd008600188a28017000c45180270066000c00c800b057a131a005c00b005600ca005c8d10007008c01f80330006192c3268d3d0ce2014415e90891cda05c4123845d122a14ba001c03300a2000c7668027057a008404b84f701de13e428486711c26167c64e81110016031c02b804880170f440e383a50a6e40740054021857a004c0808263026238fc20c81bd0092142421c8043026e1c1c0c580210a6a03a2024c5c9211239b4125864702e9008628483c108e212aa001c0330046000c795800301aa040403e903b004e006404840038612008401180490005015e02c807b04c60362024c0230042004c080807d007e004c06f8101012e012407d80c702860c5489f4049804e0fea001c87b011e01bc04b802700063e247c382c7020206e44b88ff28043025c76680270082012402e8095004100ae013809700822f540208097004e00aa024c041012e009c02880af0057031c15e80bf050d009e03b80570056009c0808515009201cc02d80f5009d016e0808511003a14542d5810100fa013c6a686951c2601844a089690b160794647805a80c3047c07b4049804e0404288801d0b4a00f478180570056145400388cf017e03dc05880490af6145c131806900c2019c05d81870b79018603e806080d30fc4520846080c3130402440578056009c0808511003a015c46780f7023e028a02bc02702021454034402b804e0404288801d0a2a00ac027805720762a7c044806901fa09fc07f90d912f9015e015802702021454037402b80a2015c050805711a2015c01381010a22007401580d3011d00ae02b8007004e04040248511003a00ac14980f70ce2136c28e80f30135015e00380270202144400e85a5119e00f407b80bf0092015c05388af018e11340b882a280af009c08080230057098c1d383a11c69009e013801d0a2600ac024805700c211442a08abb00da01a419e80f70372033202bc01311a2004c0158027003a144c024806f0142023403a80ab011e026c4518135057a09fc0728057025500ae013801d0a26001c009806e804f004c468802700263964024877f1fe611cc09e80a3005606d41e980ff06121bec19d413d809216ac1d3800302770f3434e81ee804f4124024806100a2024c013802280f7106409d8276804f11cc7698e35036a192c07f8e13073a07940fa86b5022201ec08e8057004d02e651080b91aa1037604b8bd501b9045e29b811682770164063805c813b432400e407b80f6027408e4139812e0fea057c09717a901c611685e2800342740008123002b02bc04940018182339474f800122f21894297400183220acc0a98167180e360c1ca839100e225dc000852b002a0b7c1b98a5302bd04ce00783d8825b224c00888908257044400541258666065a090c34b032d047e19a819680170f5c005411d86c2002a07fc36b001502761b6800a80f70edc00540578772002a021c5a70015010643d809d00f2063c4f080070092010c2d28137012e020415e8f490082002a021c007010201e415e818f13c2012402184f70dfe21ec04e857d062e40f42df4043800e020403c82bd0086145c04b811d0b4e002c43d807b0a5e0274821845d05c60b82021c0070102063c4f081010092047c005887b00f20af4021813701a607a400e80ff063a0794626852900ad)) (q (ReplayFast.packedGroup 6 0xe003801b0006003c00280170032016447c8027002a002c2b48001060e144c4324005803600340028012801f009c007807d003600341f880130022014c72786990872000c00b82830a2223ca00bc02100350046007807d003600341f880270022007400b40118036003400e801b0006002c00880270ad200041b38306803b014400c400f80360034028800e8037000400d800111ee0174009800b00fa016401380011126098402d857f1e52404c05b80250192031437f8053004610e41d484691bbd003e00788d08033003c00c401b801e235200ac00100ed004e00987b500b2003c009801f004e031c21e8001001600540198a292022194c2cf83cd074e2c3200ac3f1001a2ca402c91251461004e005801300b2003c000801f004e1edc44980c700b5004e0068051001e007c0078019001a0fc4001802700fa004c00d87b9018e0054045401b801e01f400c800d07e2009c288808b146e2f22009c00f003235ac01387b90982098402c889480230164038400b808e00040058037004e003c00980030096013c1f8804500760104288843d018e0b1a005c047004e00440268003007600b42338263001603040328b870061002e0078045001609ca008c0370003006c00080270022001c00e805911210076003804700ba080479490130dfe19348088c170f6a00bc062805303820ea401a401b801e000401385690af60174003804710ca016444880671fca404c180820f02e231dc00c805108c10046007801d0003003c000801e801700ac005864a8003009c02e857b0022120c2568059005204b403e801b028635ac42a88950b4a027c3d282930dfe000200dc059003500a602c800900ae2004447401180ba004402b8465004e017c2a68029007a00e41d3802b2026016c24883c101ad00e60c68035008240ec01c403d8926404c2758038805300a41848060805311940948029031a00d403480308053002402e83a9074e012442f8029202500462328027002201f4094803d00ba00ac42f803520260ea4014c05b00a6031c014403d8b06009c1308072806b01748158cf0804f009c009887f007a009c01a857b00ba21bc820817108c221ea013c00f000e015443a887d00fa21dc07a857d004e01ac6a686951a7a14ac28b803f0b79009e007887510f621dc1d3805501ea00f4003887d00fa214c28a8cfd1792047c021843d10fe000c3d1802711010156004887b00aa2002035c00f10ea10e421e8043013e1e8a034c09f0081016e60b864b1a7a0174794403fa0ae00f2011c19b019d003e02c806900b6003c85988dc801f016c85988a3007e0eec03a802300d601e403d8113022a110c0078ce10dfe19340a881ef005e032a03dc44319b101e65c783c280d742cc04c8133022203040354075876a11042be85bf0dfe19340f780c100e9009643f803710ce3dcc01288f080ef28c40108a2880e30084447405d8a2e1bcc02c805d006a14bc330803f00d201c203ac023026501ce03e801108ca03d41d382130b561ae202ec51700b9012601583ab074e0114024813300e60fac1f08cce800b046c002407381e2001202dc1070009016602c8004806b00d4002404d800a042c006402988ca0afc130857f037e06f40dd8569005231fc5d68bd9179a1bfc3268c17015a1912014c465057e013416c82db005214446f0838704990136130857f0ad219c43398eb10bda221c1f487ae80530afc130857f0ad21e9c7108f290dfe19347348def083600a40548c16806700140288a18804b014403f40178a2a04fa002c0050046015c0038c5f002d00160128033025e0012019c02500b600cc02680731a0e00141bf80bd1a2a196c0e68dc919be09d46884073804a001488480bd1a2901c60388d27017a348a038c12f024e3482037c04b00bd000e0b4800280030004108406d9b16000a034c00106b9019e000819c80c700040ae40619fba000a02fcd9b000501766cc800280b7168c00140598536000a02bc40d00050156203800280a3102c001404f87b6000a026c5890005012e2c38002809310040014047800222d2022c0011159010600087a8807f0004165403d800221c201dc001117100e600088b2806f000445b40358b36000a019c179000500c60008858805b000444c401589220052015c001115d009e001821910fa144443b83a7026e214c4378bc9057a1bcc087401b80060eec00c843d22be1e92002c0031f32000c10c8003000a006c20286190392344c10082f701f2040c62f8109007233246628cad19ba072c05280310cee06640384005800608640018ce90036102c0028e88802f0de401d9074800b33a400d8201000a341462f8cad020604246628cdd00c617542f44005800a32b461d80e0800b000c1008ce9003600b4812825904a203e40818109221201346648cc519ba344c00b80a50cee077c2f1800505ee090a00dc00302e6000c0008d19024234740938d13043205e400d865b039a16240428083010e118416881e108a603b468d8cc913220e2c1f28238804b3e740014023880a000a00fc01f11a100861698002803f000c00f840b00024494456401f9116000c61988d0803b000c10c88d28003000c00e8123003200dc1f8801f000223441d3813a803f000c00e8fed003e008401b83f10f5e233444f83d300fa001c46f40018002007c010801d0731) (ReplayFast.packedGroup 1 0xa000c0378001000623c412d800900da0174299824700c631f2002c0070015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26568 : (runProg 6 (evenMask 217) (s26568,get4 s26568 0) p26568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h15 h20 h23 h28 h30 h35 h48 h63 h64 h68 h76 h84 h90 h93 h102 h104 h107 h110 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u99 := (R u35 Z1765 35)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26568 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4972 u48 48) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,Z5438,Z1076,Z1076⟩,⟨Z2282,(R Z6432 u104 104),Z2282,Z2282⟩,Z3427⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R Z5577 u93 93),Z1369,Z1369⟩,⟨(R u121 Z2551 121),Z6884,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z5193 u90 90),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u65 Z1695 65),Z5774,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2744 u61 61),Z7683,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3883⟩,⟨⟨(R u76 Z790 76),(R Z5314 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u7 Z1986 7),Z6176,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3032 57),(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4995 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R Z5479 u107 107),Z1113,Z1113⟩,⟨(R Z2316 u61 61),Z6488,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3475⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1458,(R Z5617 u107 107),Z1458,Z1458⟩,⟨Z2589,Z6968,Z2589,Z2589⟩,Z3733⟩,⟨⟨Z629,Z5218,Z629,Z629⟩,⟨(R u102 Z1749 102),(R Z5821 u48 48),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2855 120),(R Z7771 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z5340 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),Z6226,(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,(R Z3120 u128 128),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5031,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R Z5515 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,(R Z6560 u28 28),Z2401,Z2401⟩,Z3545⟩,⟨⟨Z440,(R (R Z5130 u20 20) u84 84),Z440,Z440⟩,⟨(R u63 Z1566 63),Z5664,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2662 u99 99),(R Z7072 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3783⟩,⟨⟨(R Z676 u30 30),Z5241,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u35 Z1819 35),Z6046,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R (R u57 Z2948 57) u61 61),(R Z4191 u90 90)⟩,⟨⟨(R Z887 u20 20),(R (R Z5375 u48 48) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2143,Z6292,Z2143,Z2143⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4923 u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z5065 u20 20) u84 84),Z247,Z247⟩,⟨(R u57 Z1239 57),(R Z5549 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6666,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3591⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1638,(R Z5691 u48 48),Z1638,Z1638⟩,⟨Z2706,Z7458,Z2706,Z2706⟩,Z3861⟩,⟨⟨(R u71 Z740 71),(R Z5279 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1894 u38 38),Z6116,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z2964 121),(R Z4371 u93 93)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5406 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u35 Z2191 35),(R Z6362 u28 28),(R u35 Z2191 35),(R u35 Z2191 35)⟩,Z3341,(R (R Z4945 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4977 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,(R Z5447 u48 48),Z1082,Z1082⟩,⟨(R u76 Z2286 76),Z6446,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3445⟩,⟨⟨(R u71 Z324 71),(R (R Z5090 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z5590,Z1384,Z1384⟩,⟨Z2564,Z6908,Z2564,Z2564⟩,Z3665⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z5199 u90 90) u107 107),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1712,(R Z5790 u107 107),Z1712,Z1712⟩,⟨(R Z2766 u118 118),Z7727,(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u76 Z796 76),(R Z5319 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1993 7),Z6188,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3048 121),(R (R Z4595 u48 48) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5012 u107 107),Z35,Z35⟩,⟨(R Z1124 u118 118),(R Z5488 u48 48),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2321 u61 61),Z6518,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3501⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5625 u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2611 u118 118),(R Z6992 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3741⟩,⟨⟨Z647,(R Z5225 u93 93),Z647,Z647⟩,⟨(R u102 Z1755 102),(R Z5838 u48 48),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2911 120),Z7791,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5345 u48 48) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),Z6240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3189 62),(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z5038 u48 48),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z5523 u93 93) u107 107),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2431,(R Z6568 u28 28),Z2431,Z2431⟩,Z3550⟩,⟨⟨Z460,(R (R Z5134 u20 20) u84 84),Z460,Z460⟩,⟨(R Z1600 u93 93),Z5670,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2666,(R (R Z7252 u28 28) u104 104),Z2666,Z2666⟩,Z3809⟩,⟨⟨Z686,Z5248,Z686,Z686⟩,⟨(R u35 Z1824 35),(R Z6062 u28 28),(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R u121 Z2952 121),(R Z4219 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5382 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2154,Z6308,Z2154,Z2154⟩,Z3319,(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z5069 u20 20) u84 84),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 Z1254 57),(R (R Z5555 u93 93) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2515 57),(R Z6680 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3596⟩,⟨⟨(R u76 Z522 76),(R (R Z5166 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1646,Z5703,Z1646,Z1646⟩,⟨Z2722,(R (R Z7526 u28 28) u104 104),Z2722,Z2722⟩,Z3866⟩,⟨⟨(R u71 Z748 71),Z5287,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1903 102),(R Z6130 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4391 u93 93)⟩,⟨⟨Z1041,(R Z5423 u93 93),Z1041,Z1041⟩,⟨Z2202,Z6386,Z2202,Z2202⟩,Z3378,Z4953⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4983,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1098 u30 30),Z5465,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2295,(R Z6456 u28 28),Z2295,Z2295⟩,Z3454⟩,⟨⟨(R u71 Z331 71),(R (R Z5096 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,Z5596,Z1391,Z1391⟩,⟨Z2573,Z6923,Z2573,Z2573⟩,Z3691⟩,⟨⟨Z599,(R Z5203 u90 90),Z599,Z599⟩,⟨Z1726,(R (R Z5800 u48 48) u107 107),Z1726,Z1726⟩,⟨(R u62 Z2777 62),(R Z7737 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4087 u107 107)⟩,⟨⟨Z800,(R (R Z5327 u90 90) u93 93),Z800,Z800⟩,⟨(R u71 Z2018 71),Z6200,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3092 u64 64),Z4632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5021 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1128 u118 118),Z5494,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2342 u110 110),(R Z6534 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3521⟩,⟨⟨(R u65 Z415 65),(R (R Z5119 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),(R Z5632 u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u35 Z2623 35),Z7006,(R u35 Z2623 35),(R u35 Z2623 35)⟩,Z3754⟩,⟨⟨Z652,(R Z5230 u93 93),Z652,Z652⟩,⟨Z1762,Z5858,Z1762,Z1762⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7844 u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z5353 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2115 121),(R Z6254 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3206 126),(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5047,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5528 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2451 u127 127),Z6588,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3568⟩,⟨⟨Z473,(R (R (R Z5150 u20 20) u48 48) u84 84),Z473,Z473⟩,⟨(R Z1604 u127 127),(R Z5678 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2680,(R Z7297 u28 28),Z2680,Z2680⟩,Z3835⟩,⟨⟨(R Z700 u110 110),Z5256,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u68 Z1859 68),(R Z6084 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2956 121),(R Z4263 u90 90)⟩,⟨⟨Z932,(R (R Z5388 u90 90) u107 107),Z932,Z932⟩,⟨Z2161,Z6334,Z2161,Z2161⟩,Z3324,Z4933⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5561 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),Z6692,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5173 u20 20) u48 48) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1656 u128 128),(R Z5756 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2729,Z7563,Z2729,Z2729⟩,Z3875⟩,⟨⟨Z758,(R Z5294 u48 48),Z758,Z758⟩,⟨(R u102 Z1957 102),(R Z6150 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3018,(R Z4407 u93 93)⟩,⟨⟨Z1050,(R Z5427 u93 93),Z1050,Z1050⟩,⟨Z2242,Z6398,Z2242,Z2242⟩,Z3385,(R Z4959 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4987,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1104,Z5469,Z1104,Z1104⟩,⟨Z2306,Z6478,Z2306,Z2306⟩,Z3469⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,Z5611,Z1427,Z1427⟩,⟨Z2582,(R Z6936 u28 28),Z2582,Z2582⟩,Z3710⟩,⟨⟨(R Z621 u15 15),Z5212,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1740,(R Z5812 u107 107),Z1740,Z1740⟩,⟨(R u63 Z2836 63),(R (R Z7759 u28 28) u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4107⟩,⟨⟨Z811,(R (R Z5332 u90 90) u93 93),Z811,Z811⟩,⟨(R (R (R Z2051 u38 38) u48 48) u56 56),Z6218,(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z2051 u38 38) u48 48) u56 56)⟩,Z3107,(R Z4667 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5025 u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1165 71),(R Z5511 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2354 62),(R (R Z6550 u28 28) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3528⟩,⟨⟨(R u65 Z424 65),(R (R Z5123 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z5639,Z1553,Z1553⟩,⟨Z2652,Z7032,Z2652,Z2652⟩,Z3775⟩,⟨⟨Z657,Z5237,Z657,Z657⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5950,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,(R u57 Z2941 57),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z864,(R Z5357 u90 90),Z864,Z864⟩,⟨(R u121 Z2128 121),(R Z6276 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 Z3231 63),(R (R Z4917 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5060 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),(R (R Z5544 u48 48) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6614,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3574⟩,⟨⟨Z484,(R (R Z5155 u20 20) u84 84),Z484,Z484⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5685,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2697 120),Z7367,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3854⟩,⟨⟨(R Z704 u110 110),Z5272,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,(R u121 Z2960 121),(R Z4307 u90 90)⟩,⟨⟨Z958,(R Z5395 u90 90),Z958,Z958⟩,⟨(R Z2185 u110 110),Z6348,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3331,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1341,(R (R Z5568 u48 48) u93 93),Z1341,Z1341⟩,⟨(R u121 Z2544 121),Z6702,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z5179 u20 20) u84 84),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u1 Z1666 1),Z5762,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2738,(R Z7593 u28 28),Z2738,Z2738⟩,Z3879⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),Z5301,(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6162,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R u57 Z3022 57),(R Z4443 u48 48)⟩,⟨⟨Z1072,(R Z5434 u107 107),Z1072,Z1072⟩,⟨Z2256,(R Z6410 u28 28),Z2256,Z2256⟩,Z3413,(R Z4966 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4973 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,Z5439,Z1077,Z1077⟩,⟨(R u76 Z2283 76),Z6434,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3428⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,(R Z5579 u93 93),Z1372,Z1372⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩,Z3649⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5194 u90 90) u93 93),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u65 Z1703 65),Z5775,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2745 u61 61),(R Z7688 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3884⟩,⟨⟨(R u76 Z791 76),(R Z5315 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u7 Z1987 7),Z6178,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3033 57),Z4567⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4996,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z5481 u48 48),Z1114,Z1114⟩,⟨(R Z2318 u61 61),Z6492,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3491⟩,⟨⟨Z387,(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),Z387,Z387⟩,⟨Z1459,(R (R Z5618 u48 48) u107 107),Z1459,Z1459⟩,⟨Z2602,Z6976,Z2602,Z2602⟩,Z3735⟩,⟨⟨Z632,Z5220,Z632,Z632⟩,⟨(R u102 Z1750 102),Z5824,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 Z2857 120),Z7772,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u1 Z828 1),(R Z5342 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),Z6228,(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56)⟩,(R Z3123 u128 128),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5032,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R Z5516 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u63 Z2413 63),(R Z6562 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3546⟩,⟨⟨Z446,(R (R (R Z5131 u20 20) u48 48) u84 84),Z446,Z446⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5665 u48 48),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R Z2663 u99 99),(R Z7097 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3803⟩,⟨⟨(R Z677 u30 30),Z5242,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u35 Z1820 35),Z6052,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u121 Z2949 121),Z4195⟩,⟨⟨Z897,(R Z5376 u90 90),Z897,Z897⟩,⟨Z2145,Z6294,Z2145,Z2145⟩,(R u63 (R Z3237 u61 61) 63),Z4924⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z5066 u20 20) u48 48) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u57 Z1242 57),(R (R Z5551 u93 93) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2507,Z6668,Z2507,Z2507⟩,Z3593⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z5161 u20 20) u84 84) u107 107),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1640,Z5696,Z1640,Z1640⟩,⟨(R u120 Z2709 120),Z7508,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3862⟩,⟨⟨(R u71 Z742 71),(R Z5283 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1899 102),Z6118,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4375 u93 93)⟩,⟨⟨(R Z969 u67 67),(R Z5419 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u35 Z2194 35),Z6368,(R u35 Z2194 35),(R u35 Z2194 35)⟩,Z3372,(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4979,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1083,Z5449,Z1083,Z1083⟩,⟨(R u76 Z2287 76),Z6448,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3446⟩,⟨⟨(R u71 Z325 71),(R (R Z5092 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R Z5591 u48 48),Z1388,Z1388⟩,⟨Z2566,Z6911,Z2566,Z2566⟩,Z3668⟩,⟨⟨(R u76 Z591 76),(R Z5200 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1714,(R Z5792 u107 107),Z1714,Z1714⟩,⟨(R Z2767 u118 118),Z7728,(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u76 Z797 76),(R (R Z5320 u48 48) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6192,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,(R u121 Z3059 121),(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5015,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1125 u118 118),(R Z5489 u48 48),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2332,Z6520,Z2332,Z2332⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R (R Z5115 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5626,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2612 u118 118),(R Z6995 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3742⟩,⟨⟨(R Z649 u93 93),(R Z5227 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1756 102),(R Z5839 u48 48),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7808 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5346 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3191 62),(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R Z5040 u48 48),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R Z5524 u93 93),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6580,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3563⟩,⟨⟨(R Z462 u12 12),(R (R Z5136 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5673 u48 48) u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2668,Z7261,Z2668,Z2668⟩,Z3823⟩,⟨⟨Z689,Z5250,Z689,Z689⟩,⟨(R u35 Z1826 35),Z6068,(R u35 Z1826 35),(R u35 Z1826 35)⟩,(R u121 Z2953 121),(R Z4227 u48 48)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5383 u48 48) u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2157,(R Z6310 u28 28),Z2157,Z2157⟩,Z3321,Z4929⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z5071 u20 20) u84 84),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u121 Z1276 121),(R (R Z5557 u93 93) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2518 57),(R Z6682 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R u76 Z525 76),(R (R Z5168 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1649,(R Z5753 u107 107),Z1649,Z1649⟩,⟨Z2723,Z7536,Z2723,Z2723⟩,Z3868⟩,⟨⟨(R u71 Z749 71),Z5288,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1905 102),Z6136,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4392 u93 93)⟩,⟨⟨(R Z1044 u23 23),(R (R Z5424 u48 48) u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u35 Z2204 35),Z6390,(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3380,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4984 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u30 30),(R Z5466 u48 48),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2297,Z6460,Z2297,Z2297⟩,Z3455⟩,⟨⟨(R u71 Z332 71),(R (R Z5097 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R Z5608 u107 107),Z1392,Z1392⟩,⟨Z2576,Z6926,Z2576,Z2576⟩,Z3696⟩,⟨⟨Z609,(R Z5206 u90 90),Z609,Z609⟩,⟨Z1732,(R Z5802 u107 107),Z1732,Z1732⟩,⟨(R u62 Z2781 62),(R (R Z7743 u28 28) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u76 Z802 76),(R (R Z5328 u90 90) u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u71 Z2019 71),Z6212,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3093 u28 28) u64 64),Z4643⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5022 u48 48) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),Z5495,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2344 u110 110),(R Z6536 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3522⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5120 u20 20) u48 48) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),(R Z5633 u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2626,Z7024,Z2626,Z2626⟩,Z3756⟩,⟨⟨Z653,(R Z5231 u93 93),Z653,Z653⟩,⟨(R u35 Z1770 35),Z5890,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z4159 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5354 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2117 121),(R Z6256 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R (R Z4914 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5530 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6592,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3569⟩,⟨⟨(R u76 Z477 76),(R (R Z5151 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5680 u48 48),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u120 Z2693 120),(R Z7322 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3837⟩,⟨⟨(R Z701 u110 110),Z5269,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u68 Z1860 68),Z6086,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2957 121),(R Z4275 u90 90)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5390 u48 48) u90 90),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z2162,Z6336,Z2162,Z2162⟩,Z3325,Z4935⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5562 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2538 121),Z6694,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R (R Z5174 u20 20) u48 48) u84 84),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1657 u128 128),(R Z5757 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2731,(R Z7589 u28 28),Z2731,Z2731⟩,Z3876⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5296 u48 48),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z6152 u104 104),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4408 u93 93)⟩,⟨⟨Z1053,(R Z5429 u93 93),Z1053,Z1053⟩,⟨Z2244,Z6400,Z2244,Z2244⟩,Z3386,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4992,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z5473 u107 107),Z1105,Z1105⟩,⟨Z2308,Z6480,Z2308,Z2308⟩,Z3470⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1430 76),Z5612,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2584,(R Z6949 u28 28),Z2584,Z2584⟩,Z3713⟩,⟨⟨(R Z623 u15 15),(R Z5213 u107 107),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u102 Z1743 102),(R Z5817 u48 48),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u63 Z2842 63),(R (R Z7760 u28 28) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4115⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),Z6220,(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,Z3117,(R Z4668 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5027 u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1167 71),(R (R Z5512 u93 93) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2358 62),(R (R Z6552 u28 28) u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3530⟩,⟨⟨(R u65 Z430 65),(R (R Z5125 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,Z5641,Z1554,Z1554⟩,⟨Z2657,Z7033,Z2657,Z2657⟩,Z3776⟩,⟨⟨Z659,(R Z5238 u107 107),Z659,Z659⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6034,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,(R u57 Z2945 57),(R (R Z4175 u20 20) u84 84)⟩,⟨⟨Z873,(R Z5361 u90 90),Z873,Z873⟩,⟨Z2136,Z6278,Z2136,Z2136⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5061 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5545 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6656 u104 104),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3575⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5687 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2698 120),(R Z7413 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3858⟩,⟨⟨(R u71 Z733 71),Z5273,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1885,Z6108,Z1885,Z1885⟩,(R u121 Z2961 121),(R Z4308 u90 90)⟩,⟨⟨Z961,(R (R Z5397 u48 48) u90 90),Z961,Z961⟩,⟨Z2186,Z6350,Z2186,Z2186⟩,Z3333,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1358,(R (R Z5570 u48 48) u93 93),Z1358,Z1358⟩,⟨(R u121 Z2547 121),Z6704,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩,⟨⟨(R u76 Z582 76),(R (R Z5181 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5768 u48 48),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R Z2740 u61 61),(R Z7594 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3880⟩,⟨⟨(R u76 Z785 76),Z5303,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1977,Z6164,Z1977,Z1977⟩,(R u63 (R u57 Z3029 57) 63),Z4448⟩,⟨⟨(R Z1073 u93 93),Z5435,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2279,(R Z6412 u28 28),Z2279,Z2279⟩,Z3422,(R Z4967 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4974 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z5444,Z1079,Z1079⟩,⟨(R u76 Z2284 76),Z6436,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3430⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,Z5588,Z1373,Z1373⟩,⟨Z2561,(R Z6896 u104 104),Z2561,Z2561⟩,Z3651⟩,⟨⟨(R u76 Z588 76),(R Z5195 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1704 65),Z5784,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,(R (R Z7692 u28 28) u104 104),Z2761,Z2761⟩,Z3885⟩,⟨⟨Z794,(R Z5317 u90 90),Z794,Z794⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6182,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,(R u57 Z3034 57),Z4583⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4998,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,Z5482,Z1116,Z1116⟩,⟨(R Z2319 u61 61),Z6500,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3495⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5619 u107 107),Z1461,Z1461⟩,⟨(R Z2607 u118 118),Z6978,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3737⟩,⟨⟨Z638,(R Z5222 u93 93),Z638,Z638⟩,⟨(R u102 Z1751 102),Z5826,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 Z2858 120),Z7773,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5343 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,Z6232,Z2083,Z2083⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5036 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R Z5517 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6564 u28 28),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3547⟩,⟨⟨Z450,(R (R Z5132 u20 20) u84 84),Z450,Z450⟩,⟨Z1584,Z5666,Z1584,Z1584⟩,⟨(R Z2664 u99 99),(R (R Z7132 u28 28) u104 104),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3805⟩,⟨⟨Z680,Z5243,Z680,Z680⟩,⟨(R u35 Z1821 35),Z6056,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u121 Z2950 121),(R Z4199 u93 93)⟩,⟨⟨Z909,(R Z5377 u90 90),Z909,Z909⟩,⟨Z2147,Z6300,Z2147,Z2147⟩,Z3317,Z4925⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z5067 u20 20) u84 84),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 Z1245 57),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2509 57),Z6672,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1643,Z5698,Z1643,Z1643⟩,⟨(R Z2716 u84 84),Z7518,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3863⟩,⟨⟨(R u71 Z745 71),(R Z5285 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1900 102),Z6124,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4383 u93 93)⟩,⟨⟨Z1023,(R Z5421 u93 93),Z1023,Z1023⟩,⟨Z2196,(R Z6382 u104 104),Z2196,Z2196⟩,Z3373,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4981,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,Z5452,Z1088,Z1088⟩,⟨(R u76 Z2288 76),Z6452,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3451⟩,⟨⟨(R u71 Z326 71),(R (R Z5094 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,Z5592,Z1389,Z1389⟩,⟨Z2567,Z6916,Z2567,Z2567⟩,Z3689⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z5201 u48 48) u90 90),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1715,(R (R Z5796 u48 48) u107 107),Z1715,Z1715⟩,⟨(R Z2769 u118 118),Z7729,(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R Z4067 u93 93)⟩,⟨⟨Z798,(R Z5321 u90 90),Z798,Z798⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z6194 u28 28),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,Z3071,(R Z4623 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u118 118),(R Z5490 u48 48),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2336,Z6524,Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u1 Z402 1),(R (R Z5117 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5627,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2613,(R (R Z6996 u28 28) u104 104),Z2613,Z2613⟩,Z3749⟩,⟨⟨(R Z650 u93 93),(R (R Z5228 u48 48) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u102 Z1757 102),(R Z5841 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7810 u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R (R Z4143 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5347 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2097 57),Z6248,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z5043,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R Z5525 u48 48) u93 93),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R Z2449 u107 107),(R Z6584 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3564⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5674 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2669,Z7262,Z2669,Z2669⟩,Z3830⟩,⟨⟨Z692,(R Z5251 u48 48),Z692,Z692⟩,⟨Z1830,Z6080,Z1830,Z1830⟩,(R u121 Z2954 121),Z4232⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5384 u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2159,Z6316,Z2159,Z2159⟩,Z3322,(R Z4930 u48 48)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u121 Z1277 121),(R (R Z5559 u48 48) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2521 57),(R Z6688 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3613⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5170 u20 20) u84 84),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1654 u128 128),(R (R Z5754 u48 48) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2725,Z7561,Z2725,Z2725⟩,Z3873⟩,⟨⟨(R u71 Z751 71),(R Z5292 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1914,Z6138,Z1914,Z1914⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4395 u48 48) u93 93)⟩,⟨⟨(R Z1046 u23 23),(R Z5425 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u35 Z2207 35),Z6392,(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3382,(R Z4957 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4985,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),Z5467,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2299,Z6472,Z2299,Z2299⟩,Z3456⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5098 u20 20) u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1393,Z5609,Z1393,Z1393⟩,⟨Z2579,Z6929,Z2579,Z2579⟩,Z3707⟩,⟨⟨Z618,(R Z5208 u93 93),Z618,Z618⟩,⟨(R Z1734 u38 38),(R Z5803 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u62 Z2790 62),(R Z7744 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4091⟩,⟨⟨(R u76 Z803 76),(R (R Z5330 u90 90) u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u71 Z2023 71),(R Z6214 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3094 u28 28) u64 64),(R Z4651 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5023 u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1161 71),Z5499,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2345 u110 110),(R Z6538 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R (R Z5121 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),(R Z5634 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u35 Z2632 35),Z7026,(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3757⟩,⟨⟨Z654,(R Z5233 u93 93),Z654,Z654⟩,⟨(R u35 Z1773 35),Z5906,(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u57 Z2939 57),(R (R (R Z4163 u20 20) u48 48) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5355 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2119 121),Z6260,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 Z3229 63),(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5058 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z5542 u93 93) u107 107),Z1222,Z1222⟩,⟨(R (R Z2453 u107 107) u127 127),Z6596,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3570⟩,⟨⟨(R u76 Z479 76),(R (R Z5152 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1606,Z5681,Z1606,Z1606⟩,⟨Z2694,(R Z7356 u28 28),Z2694,Z2694⟩,Z3840⟩,⟨⟨(R Z702 u110 110),(R Z5270 u48 48),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u68 Z1864 68),Z6092,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2958 121),(R Z4283 u90 90)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5391 u90 90),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2177,Z6340,Z2177,Z2177⟩,Z3326,(R Z4937 u90 90)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5078 u20 20) u84 84) u90 90),Z290,Z290⟩,⟨(R Z1312 u28 28),(R (R Z5566 u48 48) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2541 121),Z6698,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5176 u20 20) u48 48) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1658 u128 128),(R Z5759 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2732,(R Z7591 u28 28),Z2732,Z2732⟩,Z3877⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),Z5298,(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6154,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R u57 Z3020 57),(R Z4415 u93 93)⟩,⟨⟨Z1056,Z5431,Z1056,Z1056⟩,⟨Z2245,Z6404,Z2245,Z2245⟩,Z3388,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4993 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z5474 u48 48) u107 107),Z1108,Z1108⟩,⟨Z2310,Z6484,Z2310,Z2310⟩,Z3471⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u76 Z1439 76),Z5613,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2585,Z6955,Z2585,Z2585⟩,Z3715⟩,⟨⟨(R Z625 u15 15),(R Z5215 u48 48),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u102 Z1744 102),(R Z5818 u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 Z2852 120),(R (R Z7761 u28 28) u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4116⟩,⟨⟨(R u1 Z817 1),(R (R Z5334 u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),Z6222,(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,(R Z3118 u128 128),Z4687⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5029 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),(R Z5513 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2367 62),(R Z6554 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3531⟩,⟨⟨(R u65 Z431 65),(R (R Z5128 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1557 63),Z5643,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2660 u99 99),Z7035,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3778⟩,⟨⟨Z663,Z5239,Z663,Z663⟩,⟨(R u35 (R Z1791 u3 3) 35),Z6040,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,(R u57 Z2946 57),(R (R Z4176 u20 20) u84 84)⟩,⟨⟨Z882,(R (R Z5373 u90 90) u107 107),Z882,Z882⟩,⟨Z2140,Z6284,Z2140,Z2140⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5063 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5546 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6660,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3579⟩,⟨⟨Z493,(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5688 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2703 120),(R (R Z7448 u28 28) u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3859⟩,⟨⟨(R u71 Z736 71),Z5275,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1888,Z6112,Z1888,Z1888⟩,(R u121 Z2962 121),(R Z4315 u93 93)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5398 u48 48) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z2187 u110 110),Z6354,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3337,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨Z294,(R (R (R Z5082 u20 20) u84 84) u90 90),Z294,Z294⟩,⟨(R Z1363 u28 28),(R Z5573 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z5185 u20 20) u84 84),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u65 Z1692 65),(R Z5769 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2741 u61 61),Z7639,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3881⟩,⟨⟨Z787,Z5308,Z787,Z787⟩,⟨(R u7 Z1981 7),Z6168,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 (R u57 Z3030 57) 63),Z4452⟩,⟨⟨(R Z1074 u93 93),(R Z5436 u48 48),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2280,Z6416,Z2280,Z2280⟩,Z3424,(R Z4969 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4975 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1080,(R Z5445 u107 107),Z1080,Z1080⟩,⟨Z2285,Z6440,Z2285,Z2285⟩,Z3443⟩,⟨⟨(R u71 Z322 71),(R (R Z5089 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,(R Z5589 u107 107),Z1375,Z1375⟩,⟨Z2563,Z6897,Z2563,Z2563⟩,Z3663⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z5198 u90 90),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R Z1706 u99 99),(R (R Z5789 u48 48) u107 107),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2764,(R Z7693 u28 28),Z2764,Z2764⟩,Z3886⟩,⟨⟨(R u76 Z795 76),(R (R Z5318 u90 90) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u7 Z1992 7),Z6184,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121),Z4584⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5000,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1119,Z5483,Z1119,Z1119⟩,⟨(R Z2320 u61 61),Z6512,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3500⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,(R Z5621 u107 107),Z1464,Z1464⟩,⟨(R Z2608 u118 118),Z6988,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3739⟩,⟨⟨(R Z646 u93 93),(R Z5223 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1752,Z5828,Z1752,Z1752⟩,⟨(R Z2877 u127 127),(R Z7787 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5344 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2086 57),Z6236,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5037 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z5522 u93 93),Z1182,Z1182⟩,⟨Z2429,(R Z6566 u28 28),Z2429,Z2429⟩,Z3548⟩,⟨⟨Z459,(R (R Z5133 u20 20) u84 84),Z459,Z459⟩,⟨Z1585,Z5668,Z1585,Z1585⟩,⟨(R Z2665 u99 99),(R Z7217 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3806⟩,⟨⟨Z683,Z5245,Z683,Z683⟩,⟨(R u35 Z1823 35),Z6060,(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R u121 Z2951 121),Z4203⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5380 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2151,Z6304,Z2151,Z2151⟩,Z3318,Z4927⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z5068 u20 20) u84 84),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 Z1248 57),(R (R Z5553 u93 93) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2512 57),(R Z6674 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3595⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5165 u20 20) u48 48) u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1644,Z5700,Z1644,Z1644⟩,⟨Z2719,(R Z7522 u28 28),Z2719,Z2719⟩,Z3864⟩,⟨⟨(R u71 Z746 71),Z5286,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1902 102),Z6126,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z1032,(R (R Z5422 u93 93) u107 107),Z1032,Z1032⟩,⟨(R u35 Z2198 35),(R Z6384 u104 104),(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z3376,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4982 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1089,(R Z5464 u107 107),Z1089,Z1089⟩,⟨(R Z2289 u107 107),(R Z6454 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3452⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5095 u20 20) u48 48) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,Z5594,Z1390,Z1390⟩,⟨Z2572,(R Z6922 u28 28),Z2572,Z2572⟩,Z3690⟩,⟨⟨(R u76 Z595 76),(R Z5202 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1720,(R (R Z5798 u48 48) u107 107),Z1720,Z1720⟩,⟨(R Z2770 u118 118),(R (R Z7736 u28 28) u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z4071⟩,⟨⟨Z799,(R Z5322 u90 90),Z799,Z799⟩,⟨(R u7 Z1997 7),(R Z6196 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3079,(R Z4624 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5019,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1127 u118 118),(R Z5492 u48 48),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2339,Z6532,Z2339,Z2339⟩,Z3519⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5628,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u35 Z2619 35),Z7003,(R u35 Z2619 35),(R u35 Z2619 35)⟩,Z3753⟩,⟨⟨(R Z651 u93 93),(R Z5229 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1758,(R Z5848 u48 48),Z1758,Z1758⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7813,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5350 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2099 57),Z6252,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3199 126),(R (R (R Z4912 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z194,Z5045,Z194,Z194⟩,⟨Z1210,(R Z5526 u93 93),Z1210,Z1210⟩,⟨(R (R Z2450 u107 107) u127 127),Z6586,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3566⟩,⟨⟨(R u76 Z470 76),(R (R Z5149 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5676 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2674,Z7288,Z2674,Z2674⟩,Z3833⟩,⟨⟨Z695,Z5252,Z695,Z695⟩,⟨Z1858,(R Z6082 u104 104),Z1858,Z1858⟩,(R u121 Z2955 121),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z917,(R (R Z5385 u90 90) u107 107),Z917,Z917⟩,⟨Z2160,Z6328,Z2160,Z2160⟩,Z3323,Z4931⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z287,Z287⟩,⟨Z1296,(R Z5560 u93 93),Z1296,Z1296⟩,⟨(R u57 Z2522 57),Z6690,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3614⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R (R Z5172 u20 20) u48 48) u84 84),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R Z1655 u128 128),(R Z5755 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2726,Z7562,Z2726,Z2726⟩,Z3874⟩,⟨⟨Z754,(R Z5293 u48 48),Z754,Z754⟩,⟨Z1923,Z6148,Z1923,Z1923⟩,(R u126 (R u121 Z2997 121) 126),(R Z4399 u93 93)⟩,⟨⟨(R Z1049 u23 23),(R Z5426 u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2212,Z6394,Z2212,Z2212⟩,Z3384,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4986,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,Z5468,Z1103,Z1103⟩,⟨Z2304,(R Z6476 u104 104),Z2304,Z2304⟩,Z3458⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5100 u20 20) u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u76 Z1426 76),(R Z5610 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2581,Z6931,Z2581,Z2581⟩,Z3708⟩,⟨⟨(R Z620 u15 15),Z5210,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u102 Z1739 102),(R Z5805 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2825,(R Z7746 u28 28),Z2825,Z2825⟩,Z4099⟩,⟨⟨Z804,(R (R (R Z5331 u90 90) u93 93) u107 107),Z804,Z804⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6216 u104 104),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R (R Z3097 u28 28) u64 64),(R Z4659 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5024 u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1163 71),(R Z5509 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2346 u110 110),(R Z6548 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3525⟩,⟨⟨(R u65 Z422 65),(R (R Z5122 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5636 u48 48),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2646,Z7031,Z2646,Z2646⟩,Z3763⟩,⟨⟨Z656,Z5235,Z656,Z656⟩,⟨(R u35 (R Z1787 u3 3) 35),Z5918,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,(R u57 Z2940 57),(R (R Z4167 u20 20) u84 84)⟩,⟨⟨Z859,(R (R Z5356 u48 48) u90 90),Z859,Z859⟩,⟨(R u121 Z2126 121),Z6272,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 Z3230 63),(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5543 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2487,Z6600,Z2487,Z2487⟩,Z3572⟩,⟨⟨(R u76 Z481 76),(R (R Z5153 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1614,Z5683,Z1614,Z1614⟩,⟨Z2695,Z7364,Z2695,Z2695⟩,Z3841⟩,⟨⟨(R Z703 u110 110),Z5271,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1865 u99 99) u104 104),Z6100,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,(R u121 Z2959 121),(R Z4291 u90 90)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5392 u90 90),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z2183 u110 110),Z6344,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3327,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5567 u48 48) u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),Z6700,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z5178 u20 20) u84 84),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5761 u48 48),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2735,(R (R Z7592 u28 28) u104 104),Z2735,Z2735⟩,Z3878⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),Z5299,(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6160,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u57 Z3021 57),(R Z4435 u107 107)⟩,⟨⟨(R Z1070 u93 93),Z5433,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2250,Z6408,Z2250,Z2250⟩,Z3390,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4994,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,(R Z5475 u107 107),Z1110,Z1110⟩,⟨Z2313,Z6486,Z2313,Z2313⟩,Z3472⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5615,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2586,(R Z6961 u28 28),Z2586,Z2586⟩,Z3716⟩,⟨⟨Z626,Z5216,Z626,Z626⟩,⟨Z1746,(R Z5819 u48 48),Z1746,Z1746⟩,⟨(R u120 Z2854 120),(R Z7764 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5338 u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),Z6224,(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56)⟩,(R Z3119 u128 128),Z4715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5030,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),(R (R Z5514 u48 48) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6558 u28 28),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3534⟩,⟨⟨Z436,(R (R (R Z5129 u20 20) u84 84) u107 107),Z436,Z436⟩,⟨(R u63 Z1560 63),Z5645,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2661,(R Z7058 u28 28),Z2661,Z2661⟩,Z3780⟩,⟨⟨(R Z673 u30 30),(R Z5240 u48 48),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1818,Z6044,Z1818,Z1818⟩,(R u57 Z2947 57),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z884,(R Z5374 u90 90),Z884,Z884⟩,⟨Z2141,Z6288,Z2141,Z2141⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4922⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R Z5547 u93 93),Z1235,Z1235⟩,⟨(R (R Z2505 u104 104) u128 128),Z6664,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3589⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1637,(R Z5689 u48 48),Z1637,Z1637⟩,⟨(R u120 Z2704 120),(R Z7449 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3860⟩,⟨⟨(R u71 Z739 71),(R (R Z5278 u48 48) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1893 u38 38),Z6114,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2963 121),Z4319⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5401 u48 48) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2188 u110 110),Z6356,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3339,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨(R Z1364 u28 28),(R Z5575 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2550 121),Z6712,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨(R u76 Z585 76),(R (R Z5188 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1694 65),(R Z5772 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2743 u61 61),(R Z7648 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3882⟩,⟨⟨Z788,(R (R Z5313 u90 90) u93 93),Z788,Z788⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6172,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,(R u63 (R u57 Z3031 57) 63),Z4507⟩,⟨⟨(R Z1075 u93 93),Z5437,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u76 Z2281 76),Z6428,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3425,(R Z4971 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26568 ok26568)
