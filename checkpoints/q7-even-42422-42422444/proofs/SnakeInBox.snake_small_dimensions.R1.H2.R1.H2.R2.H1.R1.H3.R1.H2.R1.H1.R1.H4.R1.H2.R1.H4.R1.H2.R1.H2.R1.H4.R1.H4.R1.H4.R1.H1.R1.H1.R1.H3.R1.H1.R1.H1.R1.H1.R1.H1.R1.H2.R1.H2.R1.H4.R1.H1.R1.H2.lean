import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s32799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050654123114616) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 1144019866924679232) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 765686710423339016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 64877763379250) (lf 882806692101259286) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 614411) (lf 1035944469373550620) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1080989262411497544) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 828744804203675660) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260687) (lf 7674611234566125731872) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 8486421102795223040044) (lf 1204243) (lf 1204243)) (node (lf 34088820293674) (lf 9150666044325327929434) (lf 34088820293674) (lf 34088820293674)) (node (lf 140202699612367) (lf 5903633724897170210836) (lf 140202699612367) (lf 140202699612367)) (node (lf 3342703) (lf 891813892429758502) (lf 3342703) (lf 3342703))) (node (node (lf 17594132414476) (lf 116555346772022) (lf 17594132414476) (lf 17594132414476)) (node (lf 13624729795) (lf 6272568599774962565128) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 936849887495585812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 981886982677020730) (lf 114361558171728) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 1335431) (lf 4832280604) (lf 1335431) (lf 1335431)) (node (lf 11879637129) (lf 9150566950839874437184) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 101164197412872) (lf 112713566560397) (lf 112713566560397)) (node (lf 974951) (lf 7674737329858134196246) (lf 974951) (lf 974951))) (node (node (lf 918813498284261508) (lf 1117015860944044060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226791) (lf 8855392030659290234956) (lf 12819226791) (lf 12819226791)) (node (lf 5704810516) (lf 6272613637970259607564) (lf 5704810516) (lf 5704810516)) (node (lf 3227941) (lf 101165808025632) (lf 3227941) (lf 3227941))) (node (node (lf 237589) (lf 8486511174787770613804) (lf 237589) (lf 237589)) (node (lf 1581229) (lf 1080989262411546724) (lf 1581229) (lf 1581229)) (node (lf 123710025113761) (lf 6272586620770541846548) (lf 123710025113761) (lf 123710025113761)) (node (lf 119852807454731) (lf 936839988938145830) (lf 119852807454731) (lf 119852807454731))) (node (node (lf 12819112095) (lf 125351439925302) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 828747002958528520) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320979018) (lf 891794097059708948) (lf 60480320979018) (lf 60480320979018)) (node (lf 1026926277217255488) (lf 7453376426261984362564) (lf 1026926277217255488) (lf 1026926277217255488)))) (node (node (node (lf 4630618117) (lf 1144016568389681180) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 1080969471202246720) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 8191246156226359771144) (lf 7449731143) (lf 7449731143)) (node (lf 69826908110942) (lf 7674566195271317061658) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1695889) (lf 837764092583657516) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 981901274113589332) (lf 11879686289) (lf 11879686289)) (node (lf 2031828) (lf 7453232280287582666764) (lf 2031828) (lf 2031828)) (node (lf 3326257) (lf 909815092638990368) (lf 3326257) (lf 3326257))) (node (node (lf 3691175955) (lf 1008908577555300406) (lf 3691175955) (lf 3691175955)) (node (lf 140200551866543) (lf 5903588682303826657288) (lf 140200551866543) (lf 140200551866543)) (node (lf 55531981545509) (lf 7305631310497920057364) (lf 55531981545509) (lf 55531981545509)) (node (lf 954857688331354156) (lf 8781541985277836836906) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 87046201075363972919820304) (lf 8265006138411358617658) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 7674566185375712411656) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192058031) (lf 6493974572352735019030) (lf 132507192058031) (lf 132507192058031)) (node (lf 981896878281670732) (lf 999907975907491910) (lf 981896878281670732) (lf 981896878281670732)))) (node (node (node (lf 188423) (lf 7114129436) (lf 188423) (lf 188423)) (node (lf 26391299309604) (lf 1117009263874179144) (lf 26391299309604) (lf 26391299309604)) (node (lf 62128917192777) (lf 6493920523659648335884) (lf 62128917192777) (lf 62128917192777)) (node (lf 3318163) (lf 7231862355198526914592) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 9150422824656682041388) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 9371981933915436531796) (lf 12550824099) (lf 12550824099)) (node (lf 999919527894007962) (lf 7453340366678639755276) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178833) (lf 792723701350400036) (lf 3178833) (lf 3178833))) (node (node (lf 85232590957989897477251082) (lf 119852807815222) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 5903624711100845686792) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365607) (lf 7674593213570546450452) (lf 61029808365607) (lf 61029808365607)) (node (lf 119852807667723) (lf 882809992917844030) (lf 119852807667723) (lf 119852807667723))) (node (node (lf 15235063971) (lf 9371900854828492554298) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 7010510420318724866056) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129789796432) (lf 8781388851895389683734) (lf 62129789796432) (lf 62129789796432)) (lf 1117015861950873696)))) (node (node (node (node (lf 548869) (lf 918828887084204060) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 8043735284817523802176) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 7305703361494888349704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 999900282413105174) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 1144030862041055260) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1080990361923141704) (lf 4228243499) (lf 4228243499)) (node (lf 745555) (lf 8781325796003048243212) (lf 745555) (lf 745555)) (node (lf 3195163) (lf 7231916398394055458848) (lf 3195163) (lf 3195163))) (node (node (lf 10134659219) (lf 8043735273822407524396) (lf 10134659219) (lf 10134659219)) (node (lf 12819325107) (lf 9150612004428334268512) (lf 12819325107) (lf 12819325107)) (node (lf 1144037465621479582) (lf 6493929535256949604372) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 136348770959367) (lf 101166210678822) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 2214846491) (lf 1008926169741606966) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 7231799291609604079624) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 7305766418486741418004) (lf 66528037642343) (lf 66528037642343)) (node (lf 1035930175722176523) (lf 7305793463174249873470) (lf 1035930175722176523) (lf 1035930175722176523)))) (node (node (node (lf 1597579) (lf 123151745204252) (lf 1597579) (lf 1597579)) (node (lf 12416491657) (lf 1008911876761583680) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260748) (lf 7453340364479616499720) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130791) (lf 8191264178321450680342) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 1080989262411497500) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 9150566957436944203852) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112082825364) (lf 7305631306099873546252) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309863) (lf 855771897110446112) (lf 3309863) (lf 3309863))) (node (node (lf 5704491029) (lf 9371954890327439704108) (lf 5704491029) (lf 5704491029)) (node (lf 35738356244527) (lf 9372026978707803340900) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 7231817312605183361044) (lf 6913040483) (lf 6913040483)) (node (lf 125351036682251) (lf 828759099868315690) (lf 125351036682251) (lf 125351036682251))) (node (node (lf 14966579355) (lf 126450951569462) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 7453178234893030866952) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 8191291198819703324692) (lf 1957999) (lf 1957999)) (node (lf 105560230330379) (lf 7674755369545411149892) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 10000343173) (lf 1008911876090232860) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 954875276826345544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 8191264170624869285896) (lf 14966989007) (lf 14966989007)) (node (lf 140204310388927) (lf 7010555466210603302938) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302663) (lf 954857684640120876) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 8412724220483030745172) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 999887085186564128) (lf 3195205) (lf 3195205))) (node (node (lf 10604437638) (lf 918839882200645686) (lf 10604437638) (lf 10604437638)) (node (lf 1144019871287689374) (lf 6493884492663606050824) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 55531914428452) (lf 720657311219318804) (lf 55531914428452) (lf 55531914428452)) (node (lf 1116987274916986924) (lf 7453340386469849055280) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 123156108132496) (lf 954865381221662778) (lf 123156108132496) (lf 123156108132496)) (node (lf 127007486173379) (lf 6125057697579801018376) (lf 127007486173379) (lf 127007486173379)) (node (lf 140203773452463) (lf 7305631311597431685142) (lf 140203773452463) (lf 140203773452463)) (node (lf 981901273039798283) (lf 936859780147445834) (lf 981901273039798283) (lf 981901273039798283)))) (node (node (node (lf 1237127) (lf 954875276826345500) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 119853881704520) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 7305577262904345001996) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 738678306798600224) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 7822284272944942678060) (lf 5436088337) (lf 5436088337)) (node (lf 409620) (lf 9150666041026793046100) (lf 409620) (lf 409620)) (node (lf 8523620447) (lf 7453367388276404027404) (lf 8523620447) (lf 8523620447)) (node (lf 3342673) (lf 7674728330355460833316) (lf 3342673) (lf 3342673))) (node (node (lf 120409073901723) (lf 7114129462) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526433) (lf 7010429355525432049672) (lf 12953526433) (lf 12953526433)) (node (lf 4353900032388126785574) (lf 7674611227969055965204) (lf 4353900032388126785574) (lf 4353900032388126785574)) (node (lf 123154631229494) (lf 891820490707484740) (lf 123154631229494) (lf 123154631229494))) (node (node (lf 12013887651) (lf 9150611983537613340730) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 7674593206973476683784) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 747680008495218710) (lf 132507191877809) (lf 132507191877809)) (lf 1117018061242564708)))) (node (node (node (node (lf 548899) (lf 1026915279751708700) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 954868681233039424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 792708308187611144) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 7305766419586253045782) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 119853881704476) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 136347495776328) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 828747003226963980) (lf 14698569923) (lf 14698569923)) (node (lf 3326235) (lf 792721502327144480) (lf 3326235) (lf 3326235))) (node (node (lf 10403111059) (lf 954857686116761644) (lf 10403111059) (lf 10403111059)) (node (lf 12550758555) (lf 9371981940512506298464) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 7453160227091591118868) (lf 1843297) (lf 1843297)) (node (lf 9328574492) (lf 8781505954281794551846) (lf 9328574492) (lf 9328574492))) (node (node (lf 2080595991) (lf 1117012562409111606) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 8191029983444245594120) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 8781505944386189901844) (lf 62129454227529) (lf 62129454227529)) (node (lf 1080966172666970123) (lf 8191246185913173721150) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 7158066364012550996100) (lf 131948911968284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96768164659336) (lf 8486529200181396406336) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 8781505937789120135176) (lf 5436465227) (lf 5436465227)) (node (lf 8121139304) (lf 6051252716781923729434) (lf 8121139304) (lf 8121139304))) (node (node (lf 385055) (lf 1080990361923141660) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 8855464088253328293964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 64877494943814) (lf 720652913172807692) (lf 64877494943814) (lf 64877494943814)) (node (lf 3244331) (lf 8191237162221244547104) (lf 3244331) (lf 3244331))) (node (node (lf 116558232961156) (lf 1116987273641803820) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956079) (lf 9372026979807314968678) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 693635713455046676) (lf 15504023779) (lf 15504023779)) (node (lf 7113768971) (lf 891813892698193962) (lf 7113768971) (lf 7113768971))) (node (node (lf 1318945) (lf 131948912394294) (lf 1318945) (lf 1318945)) (node (lf 954875284410613892) (lf 6125039683181291503624) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574823) (lf 1071938082557460500) (lf 69826572574823) (lf 69826572574823)) (node (lf 112159514787912) (lf 999906876395864132) (lf 112159514787912) (lf 112159514787912)))) (node (node (node (lf 11074117765) (lf 1080969471201902620) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654346) (lf 112157300195400) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714443) (lf 999873891047030792) (lf 16040714443) (lf 16040714443)) (node (lf 140204243271870) (lf 999900282681540634) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1695903) (lf 94565113970732) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 9371954912317672259668) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066955) (lf 7453277316283856453644) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211591) (lf 828755800930730020) (lf 3211591) (lf 3211591))) (node (node (lf 2214764553) (lf 1026926274868150326) (lf 2214764553) (lf 2214764553)) (node (lf 1581121) (lf 7305541231908302716936) (lf 1581121) (lf 1581121)) (node (lf 15369781412) (lf 828752501322055700) (lf 15369781412) (lf 15369781412)) (node (lf 105562444922934) (lf 7674728336952530599984) (lf 105562444922934) (lf 105562444922934))) (node (node (lf 123158188531856) (lf 102261695512634) (lf 123158188531856) (lf 123158188531856)) (node (lf 126457663250566) (lf 7305649318299359805448) (lf 126457663250566) (lf 126457663250566)) (node (lf 1144046262788145326) (lf 720658410730946582) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 1117009265149542484) (lf 1071971067906293840) (lf 1117009265149542484) (lf 1117009265149542484)))) (node (node (node (lf 4899020805) (lf 1035940071326973980) (lf 4899020805) (lf 4899020805)) (node (lf 11611234445) (lf 1026943867054456904) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556881) (lf 666609717644263436) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 7305658338692754096160) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 9371810775139363586092) (lf 11879456909) (lf 11879456909)) (node (lf 531458844581576742) (lf 9150593986731289870426) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 8523604059) (lf 7674737324360576057356) (lf 8523604059) (lf 8523604059)) (node (lf 3342687) (lf 8191246171619522560036) (lf 3342687) (lf 3342687))) (node (node (lf 981886983952621706) (lf 954875276826345526) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1597507) (lf 7674512142180183867400) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 7305703368091958116372) (lf 135805726941383) (lf 135805726941383)) (node (lf 9329000502) (lf 936857586492899398) (lf 9329000502) (lf 9329000502))) (node (node (lf 6778298403) (lf 9372062984415078187066) (lf 6778298403) (lf 6778298403)) (node (lf 58829979639883) (lf 6494019600652427411464) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124760752) (lf 7453250300183650320406) (lf 132507124760752) (lf 132507124760752)) (lf 1117019159478976523)))) (node (node (node (node (lf 1204357) (lf 1116987273641295900) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 8265123235300205346880) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 891813890416492552) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121147447) (lf 7674728322658879438870) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017453136398098442) (lf 1026943867054456860) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 1144050653250650184) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 7674539165976971395084) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277089) (lf 891813892027105312) (lf 3277089) (lf 3277089))) (node (node (lf 14161240211) (lf 8486484153190006341676) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 9372026976508780085344) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332622835744) (lf 8781325800401094754324) (lf 53332622835744) (lf 53332622835744)) (node (lf 9060286492) (lf 8191246172719034187814) (lf 9060286492) (lf 9060286492))) (node (node (lf 6375596055) (lf 123152416636982) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128261) (lf 6051225685288554807304) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960349040712) (lf 882786897804951572) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1144016569262653498) (lf 8191291221909447508030) (lf 1144016569262653498) (lf 1144016569262653498)))) (node (node (node (lf 2483101701) (lf 102259413696540) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 9371972915721065496640) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8191237149027105013768) (lf 5302214727) (lf 5302214727)) (node (lf 16712130745) (lf 828750302701420570) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187979) (lf 139646433312796) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 9372026965513663807564) (lf 11879702701) (lf 11879702701)) (node (lf 16711950549) (lf 7674584201973245181964) (lf 16711950549) (lf 16711950549)) (node (lf 3211569) (lf 8191246169420499304480) (lf 3211569) (lf 3211569))) (node (node (lf 188435) (lf 102259413696566) (lf 188435) (lf 188435)) (node (lf 96114251527134608588390430) (lf 9372063014101892137072) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007331) (lf 6493974571253223391252) (lf 15504007331) (lf 15504007331)) (node (lf 94567328563244) (lf 8781505956480817807402) (lf 94567328563244) (lf 94567328563244))) (node (node (lf 6509830173) (lf 1144050653250650166) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276964839556) (lf 7010483398720960593928) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 110621361578709332567638062) (lf 7010456384819777716246) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 123154362794056) (lf 8781560015069509140550) (lf 123154362794056) (lf 123154362794056)))) (node (node (node (lf 13221798021) (lf 119852807815196) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1026937269984591944) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 5903624713299868942348) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 7674728324857902694426) (lf 3195139) (lf 3195139))) (node (node (lf 1140957193) (lf 7084387488397454164012) (lf 1140957193) (lf 1140957193)) (node (lf 417827) (lf 9150611997831264501844) (lf 417827) (lf 417827)) (node (lf 122060489244874) (lf 891813890684928012) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195211) (lf 765702103586127908) (lf 3195211) (lf 3195211))) (node (node (lf 50031738724379) (lf 1116998268757737526) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362469408) (lf 630578721601978376) (lf 4362469408) (lf 4362469408)) (node (lf 1892455) (lf 8781388850795878055956) (lf 1892455) (lf 1892455)) (node (lf 9328721974) (lf 891809490222497840) (lf 9328721974) (lf 9328721974))) (node (node (lf 2886000675) (lf 9150503897146556252218) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 8781388844198808289288) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913489) (lf 828752501456273430) (lf 62129856913489) (lf 62129856913489)) (lf 1117012563684425818))) (node (node (node (lf 1138699) (lf 1144026463994478620) (lf 1138699) (lf 1138699)) (node (lf 11611185293) (lf 1117015860944044104) (lf 11611185293) (lf 11611185293)) (node (lf 1008921229322190992) (lf 6051207673089068548108) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326221) (lf 747685506053357600) (lf 3326221) (lf 3326221))) (node (node (lf 14026940553) (lf 1116987273641525292) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 9371972930014716657754) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862875) (lf 909804097522712588) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162479) (lf 828755801064947750) (lf 3162479) (lf 3162479))) (node (node (lf 18143888236557) (lf 981901273039798326) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 5682272789415183171592) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 855785094202769428) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 864793387331960843) (lf 936859785516154954) (lf 864793387331960843) (lf 864793387331960843))) (node (node (lf 10773348923200854310916) (lf 1026926274868215872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 7305676339897124077576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 7305703369191469744150) (lf 974899) (lf 974899)) (lf 136348770959466))))) (node (node (node (node (node (lf 90117) (lf 94561624227868) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 7822338327135587500096) (lf 15369347237) (lf 15369347237)) (node (lf 927853687049044106) (lf 8781415865796572561416) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 891813891356016662) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 116555346771996) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1117018059967332424) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 7305586270103599759372) (lf 1728595) (lf 1728595)) (node (lf 3293455) (lf 8191120068630932701216) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 8855355984270085161004) (lf 1543675923) (lf 1543675923)) (node (lf 34088820293658) (lf 9372063002007264231514) (lf 34088820293658) (lf 34088820293658)) (node (lf 140202699612319) (lf 6051207677487115059220) (lf 140202699612319) (lf 140202699612319)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619))) (node (node (lf 15944663597068) (lf 1080980466318344246) (lf 15944663597068) (lf 15944663597068)) (node (lf 14161600707) (lf 6493929528659879837704) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 999900282278887444) (lf 62129454243941) (lf 62129454243941)) (node (lf 1008908580441292858) (lf 122058139566174) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 1597575) (lf 112155286749212) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 9371927879724791709760) (lf 12416508041) (lf 12416508041)) (node (lf 114912724033677) (lf 1071957875511640072) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 8191246163922941165590) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046280383705464964) (lf 1144037459110920220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 9150539935839179931724) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 828750301761896460) (lf 14295916741) (lf 14295916741)) (node (lf 3162407) (lf 1071957877122252832) (lf 3162407) (lf 3162407))) (node (node (lf 5704491029) (lf 1008900881645305900) (lf 5704491029) (lf 5704491029)) (node (lf 12886425772) (lf 1117018059967381604) (lf 12886425772) (lf 12886425772)) (node (lf 15101206689) (lf 6493947549655459119124) (lf 15101206689) (lf 15101206689)) (node (lf 119856096296988) (lf 8781587019075087368230) (lf 119856096296988) (lf 119856096296988))) (node (node (lf 14966595743) (lf 1080989262411497526) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 7010456377123196321800) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320978986) (lf 8781541973183208931348) (lf 60480320978986) (lf 60480320978986)) (node (lf 1035933476472012864) (lf 7674737355146901635140) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 2483200005) (lf 105557948629020) (lf 2483200005) (lf 2483200005)) (node (lf 58827831861283) (lf 1116998268758081600) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 891787499989942280) (lf 7449862223) (lf 7449862223)) (node (lf 69826908110910) (lf 720660609754202138) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1302667) (lf 864785690750533676) (lf 1302667) (lf 1302667)) (node (lf 16174686381) (lf 8855419056655101018196) (lf 16174686381) (lf 16174686381)) (node (lf 2031840) (lf 828755799320117260) (lf 2031840) (lf 2031840)) (node (lf 3309887) (lf 8191291205416773091360) (lf 3309887) (lf 3309887))) (node (node (lf 86871553228934) (lf 1035930175722176566) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551866527) (lf 6051162634893771505672) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 7453205263087864905748) (lf 57731139018789) (lf 57731139018789)) (node (lf 981879286095626284) (lf 909820590197129258) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 123708011454623) (lf 8486367067296275890234) (lf 123708011454623) (lf 123708011454623)) (node (lf 6912811079) (lf 8191075019440519381000) (lf 6912811079) (lf 6912811079)) (node (lf 140203907735759) (lf 828750302432985110) (lf 140203907735759) (lf 140203907735759)) (node (lf 112159515033676) (lf 8781650087062056714310) (lf 112159515033676) (lf 112159515033676)))) (node (node (node (lf 319495) (lf 131948912115740) (lf 319495) (lf 319495)) (node (lf 26391299309580) (lf 1144030862041055304) (lf 26391299309580) (lf 26391299309580)) (node (lf 101553310987325458780586000) (lf 828743704692031500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326211) (lf 7305649331493499338784) (lf 3326211) (lf 3326211))) (node (node (lf 3288473609) (lf 9371783753541599313964) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 1080980466318524500) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 8191210129628363997196) (lf 1826911) (lf 1826911)) (node (lf 3211601) (lf 101166076461092) (lf 3211601) (lf 3211601))) (node (node (lf 85232590957989897410068490) (lf 123151745351734) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 6124985639985762959368) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 8781397857995132813332) (lf 61029808136231) (lf 61029808136231)) (node (lf 119856096297014) (lf 891817192172601406) (lf 119856096297014) (lf 119856096297014))) (node (node (lf 11476983971) (lf 8855419042361449857082) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 7231871349203642138632) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129789796400) (lf 6494001593950499291158) (lf 62129789796400) (lf 62129789796400)) (lf 1117015862219309152)))) (node (node (node (node (lf 286731) (lf 954857684640038940) (lf 286731) (lf 286731)) (node (lf 10846928735012479320070) (lf 8265096213702441074752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 7453277314084833198088) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 101165136936982) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 1008926169741606940) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1117019159478976584) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 5903651734897633214476) (lf 14698586323) (lf 14698586323)) (node (lf 3244315) (lf 7305703374689027883040) (lf 3244315) (lf 3244315))) (node (node (lf 10403094675) (lf 8265096202707324796972) (lf 10403094675) (lf 10403094675)) (node (lf 12819325099) (lf 9371972933313251541088) (lf 12819325099) (lf 12819325099)) (node (lf 9371954918371161129118) (lf 828744804740546580) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 94560953008139) (lf 1071957877524906022) (lf 94560953008139) (lf 94560953008139))) (node (node (lf 2214846487) (lf 1026940568519524406) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 7305586267904576503816) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 7674701299961603538964) (lf 62129454243913) (lf 62129454243913)) (node (lf 1035930178205564986) (lf 7674728344649111994430) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1335443) (lf 125351036895260) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 8855446067257749012544) (lf 12416589961) (lf 12416589961)) (node (lf 112713499443340) (lf 7674701293364533772296) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114783975) (lf 8191291199919214952470) (lf 17114783975) (lf 17114783975))) (node (node (lf 647185) (lf 1117018059967332380) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 1008918473831350348) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376022039) (lf 7453205258689818394636) (lf 6376022039) (lf 6376022039)) (node (lf 3326247) (lf 7305793446681575456800) (lf 3326247) (lf 3326247))) (node (node (lf 10000416900) (lf 1026915280154820652) (lf 10000416900) (lf 10000416900)) (node (lf 35738356244511) (lf 9372063007504822370404) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181475939) (lf 7305604288900155785236) (lf 7181475939) (lf 7181475939)) (node (lf 126450682527755) (lf 7010555475006696325162) (lf 126450682527755) (lf 126450682527755))) (node (node (lf 12819095703) (lf 1080990361923141686) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 7674539163777948139528) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929895) (lf 936830093333495828) (lf 62129856929895) (lf 62129856929895)) (node (lf 1080969472745799744) (lf 909834883848290372) (lf 1080969472745799744) (lf 1080969472745799744)))) (node (node (node (lf 11074084997) (lf 1026926274868150300) (lf 11074084997) (lf 11074084997)) (node (lf 102816082649251) (lf 981896874993221704) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 909801898499457032) (lf 16040730831) (lf 16040730831)) (node (lf 140204310257855) (lf 891813891624452122) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1433735) (lf 981879282806997036) (lf 1433735) (lf 1433735)) (node (lf 16174817457) (lf 1008922871877861460) (lf 16174817457) (lf 16174817457)) (node (lf 51683154083914) (lf 765688909446594572) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227973) (lf 1071944679627227168) (lf 3227973) (lf 3227973))) (node (node (lf 2214780949) (lf 954868679756480566) (lf 2214780949) (lf 2214780949)) (node (lf 9371810785588751483038) (lf 828739306377019400) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57181383196708) (lf 8781370836397368541204) (lf 57181383196708) (lf 57181383196708)) (node (lf 102258474139659) (lf 8191210149419573297200) (lf 102258474139659) (lf 102258474139659))) (node (node (lf 123158188531870) (lf 981886979388538938) (lf 123158188531870) (lf 123158188531870)) (node (lf 113263053914246) (lf 6272631650169745866760) (lf 113263053914246) (lf 113263053914246)) (node (lf 1144046262788341966) (lf 7453205264187376533526) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 1035944471588290644) (lf 999910174930747466) (lf 1035944471588290644) (lf 1035944471588290644)))) (node (node (node (lf 1368199) (lf 981896874993221660) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 1080983764853276744) (lf 11879686315) (lf 11879686315)) (node (lf 132505178595533) (lf 7453151215494289850380) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293449) (lf 6272640670563140157472) (lf 3293449) (lf 3293449))) (node (node (lf 5436219409) (lf 8265006130714777223212) (lf 5436219409) (lf 5436219409)) (node (lf 3355738132) (lf 9372026969911710318676) (lf 3355738132) (lf 3355738132)) (node (lf 6510338079) (lf 7674728317161321299980) (lf 6510338079) (lf 6510338079)) (node (lf 3162463) (lf 8191237164420267802660) (lf 3162463) (lf 3162463))) (node (node (lf 120409073868947) (lf 131948912115766) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953460897) (lf 7231790284410349322248) (lf 12953460897) (lf 12953460897)) (node (lf 131407143526599) (lf 765693307493105684) (lf 131407143526599) (lf 131407143526599)) (node (lf 125353654517814) (lf 936856486981271620) (lf 125353654517814) (lf 125353654517814))) (node (node (lf 15235113123) (lf 9371981919621785370682) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 8191102041038283653128) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175186128) (lf 8781397859094644441110) (lf 16175186128) (lf 16175186128)) (lf 126450951569419)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8855392024062220468288) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 8781442887394336833544) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 8191210135125922136086) (lf 8523817079) (lf 8523817079))) (node (node (lf 80999653353768227677749252) (lf 1080983764853276700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 139646433312840) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 7010456379322219577356) (lf 14698569875) (lf 14698569875)) (node (lf 3178785) (lf 8781442900588476366880) (lf 3178785) (lf 3178785))) (node (node (lf 12013723795) (lf 8855392013067104190508) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 1080987063388291168) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 7674521155976508391444) (lf 53332689952801) (lf 53332689952801)) (node (lf 102258473926667) (lf 882796793409601574) (lf 102258473926667) (lf 102258473926667))) (node (node (lf 4228112411) (lf 1144034160575987766) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 675614717875765256) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 7305793440084505690132) (lf 66527500738633) (lf 66527500738633)) (node (lf 1080966174479351866) (lf 891817186803892286) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 1089541) (lf 136347495350300) (lf 1089541) (lf 1089541)) (node (lf 101166211170440) (lf 1026926275271098432) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 7305793433487435923464) (lf 5436465223) (lf 5436465223)) (node (lf 8121139304) (lf 6125039693076896153626) (lf 8121139304) (lf 8121139304))) (node (node (lf 647199) (lf 1117019159478976540) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 9150611993433217990732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 64877494943766) (lf 7010501415318493364236) (lf 64877494943766) (lf 64877494943766)) (node (lf 3260715) (lf 882793494874718240) (lf 3260715) (lf 3260715))) (node (node (lf 116558232961156) (lf 1144008871808679980) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 9372063008604333998182) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 8781343814799604269076) (lf 15369789635) (lf 15369789635)) (node (lf 9329000476) (lf 936849888971980842) (lf 9329000476) (lf 9329000476))) (node (node (lf 2214846493) (lf 136347495776310) (lf 2214846493) (lf 2214846493)) (node (lf 1026932878448541828) (lf 6272613635771236352008) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324327) (lf 5903651740395191353366) (lf 69826438324327) (lf 69826438324327)) (node (lf 116557292929096) (lf 7674755370644922777670) (lf 116557292929096) (lf 116557292929096)))) (node (node (node (lf 13221601413) (lf 1116998268757737500) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 1080976068271767624) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 1071931485487693832) (lf 14966972615) (lf 14966972615)) (node (lf 140204243140798) (lf 101165405372442) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1695919) (lf 1080958476085542956) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 8486529211176512684116) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 7674638245168773726220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227975) (lf 7010528450110397169700) (lf 3227975) (lf 3227975))) (node (node (lf 2147663892) (lf 1035933474257109046) (lf 2147663892) (lf 2147663892)) (node (lf 35738356162593) (lf 7453115184498247565320) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909249589412) (lf 7231862348601457147924) (lf 125909249589412) (lf 125909249589412)) (node (lf 4832280583) (lf 882802290967740464) (lf 4832280583) (lf 4832280583))) (node (node (lf 1335331) (lf 1080966172667084858) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 7453223270889304653832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762097385646) (lf 8781370837496880168982) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 1008926172627337306) (lf 1071978764487688286) (lf 1008926172627337306) (lf 1008926172627337306)))) (node (node (node (lf 9740205138888510980100) (lf 112157300195356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686309) (lf 1035951066443415624) (lf 11879686309) (lf 11879686309)) (node (lf 132505178579089) (lf 8781316788803793485836) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 7453232291282698944544) (lf 3244301) (lf 3244301))) (node (node (lf 14026940557) (lf 918828887084433452) (lf 14026940557) (lf 14026940557)) (node (lf 531458844581576726) (lf 9371954915616207143002) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 8523603999) (lf 8191246158425383026700) (lf 8523603999) (lf 8523603999)) (node (lf 3228009) (lf 891802893152731172) (lf 3228009) (lf 3228009))) (node (node (lf 981886983751221386) (lf 981896874993221686) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 8191020976244990836744) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 7674638249566820237332) (lf 135805726941351) (lf 135805726941351)) (node (lf 131948911968267) (lf 999907981276201030) (lf 131948911968267) (lf 131948911968267))) (node (node (lf 3020201989) (lf 954868679756546112) (lf 3020201989) (lf 3020201989)) (node (lf 58829979607107) (lf 828755799051681800) (lf 58829979607107) (lf 58829979607107)) (node (lf 16174940336) (lf 8191120063133374562326) (lf 16174940336) (lf 16174940336)) (lf 1117019160754192486)))) (node (node (node (node (lf 1335429) (lf 1144008871808172060) (lf 1335429) (lf 1335429)) (node (lf 12416508069) (lf 8486484164185122619456) (lf 12416508069) (lf 12416508069)) (node (lf 43985633050636) (lf 909828288926007304) (lf 43985633050636) (lf 43985633050636)) (node (lf 8523800679) (lf 8191237156723686408214) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552868493) (lf 1035951066443415580) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 8043735291414593568844) (lf 11745452199) (lf 11745452199)) (node (lf 5704925252) (lf 693631315408535564) (lf 5704925252) (lf 5704925252)) (node (lf 3293473) (lf 909828290536620064) (lf 3293473) (lf 3293473))) (node (node (lf 7748434236364146507923) (lf 981879283881033772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 9372063005305799114848) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510215200) (lf 5903651739295679725588) (lf 6510215200) (lf 6510215200)) (node (lf 116557292929052) (lf 891803992664358950) (lf 116557292929052) (lf 116557292929052))) (node (node (lf 6375858207) (lf 1117015860944044086) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 6125012661583527231496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605860044872) (lf 7453376399873705295892) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 105562176553024) (lf 936853183077679166) (lf 105562176553024) (lf 105562176553024)))) (node (node (node (lf 4630585349) (lf 981886979388424220) (lf 4630585349) (lf 4630585349)) (node (lf 25841543503907) (lf 8855473088855513284672) (lf 25841543503907) (lf 25841543503907)) (node (lf 6375989323) (lf 882780300735184904) (lf 6375989323) (lf 6375989323)) (node (lf 16712122552) (lf 7010483408616565243930) (lf 16712122552) (lf 16712122552))) (node (node (lf 1187975) (lf 1117024657037197340) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 9372062994310682837068) (lf 132503030849709) (lf 132503030849709)) (node (lf 16644833492) (lf 738667311682322444) (lf 16644833492) (lf 16644833492)) (node (lf 3244337) (lf 891800694129475616) (lf 3244337) (lf 3244337))) (node (node (lf 3691241495) (lf 918836583665713206) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117051) (lf 5460866824533992112136) (lf 140200686117051) (lf 140200686117051)) (node (lf 1035953273856082082) (lf 828750302298767380) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 837764098019508268) (lf 7305793452179133595690) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 35736342732817) (lf 864793387868880954) (lf 35736342732817) (lf 35736342732817)) (node (lf 1630279) (lf 7231844327605877866504) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332299202606) (lf 8191048005539336503318) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 126452897726536) (lf 8191291226307494019142) (lf 126452897726536) (lf 126452897726536)))) (node (node (node (lf 7231862348606289805445) (lf 123151745351708) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1035944469373550664) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 6051198665889813790732) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 882790196339834906) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 837764093523214380) (lf 2214731789) (lf 2214731789)) (node (lf 417811) (lf 9371972926716181774420) (lf 417811) (lf 417811)) (node (lf 122060489244826) (lf 936849886958714892) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260747) (lf 7010555471708161441828) (lf 3260747) (lf 3260747))) (node (node (lf 50031738740763) (lf 1144019866924613686) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575609) (lf 8781280757807751200776) (lf 12953575609) (lf 12953575609)) (node (lf 61029942616135) (lf 6494001592850987663380) (lf 61029942616135) (lf 61029942616135)) (node (lf 112159514787894) (lf 8781541988576371720240) (lf 112159514787894) (lf 112159514787894))) (node (node (lf 11208532131) (lf 9371864826031473524794) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 6272640657369000624136) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856913457) (lf 7305649325995941199894) (lf 62129856913457) (lf 62129856913457)) (lf 1144034161448697946))) (node (node (node (lf 106507) (lf 981901273039798300) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 1144037459110920264) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823360118928) (lf 6124994649384040972300) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3162383) (lf 828755800662294560) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 1144008871808401452) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 1035947768177016922) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 936825695286984716) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244399) (lf 828759099599880230) (lf 3244399) (lf 3244399))) (node (node (lf 15944730714125) (lf 1008922871206674486) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 5903633718300100444168) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 882806691967041556) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 864793392365174842) (lf 999910180299456586) (lf 864793392365174842) (lf 864793392365174842))) (node (node (lf 11611185315) (lf 105560230395968) (lf 11611185315) (lf 11611185315)) (node (lf 113813212455107) (lf 7453250292487068925960) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 7674638250666331865110) (lf 811091) (lf 811091)) (lf 139647305891946))))) (node (node (node (node (node (lf 155653) (lf 864785690750451740) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 9150503900445091135552) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 828759097586614280) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 909828289865531414) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 1080980466318344220) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1144039658134208584) (lf 7449485359) (lf 7449485359)) (node (lf 696403) (lf 7674521151578461880332) (lf 696403) (lf 696403)) (node (lf 3326223) (lf 765699904562872352) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 9150503889449974857772) (lf 1812111379) (lf 1812111379)) (node (lf 34088820228122) (lf 8486529217773582450784) (lf 34088820228122) (lf 34088820228122)) (node (lf 1144037465621479630) (lf 6124994653782087483412) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3187075) (lf 936849888703545382) (lf 3187075) (lf 3187075))) (node (node (lf 17594132365324) (lf 1117009263874179126) (lf 17594132365324) (lf 17594132365324)) (node (lf 15235342531) (lf 828744803935240200) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 101165002719252) (lf 66527500755045) (lf 66527500755045)) (node (lf 1026922976333217803) (lf 1071978769453793374) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 1204363) (lf 116553870131228) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 8412724209487914467392) (lf 12416589989) (lf 12416589989)) (node (lf 114362968260804) (lf 7231979435594699227144) (lf 114362968260804) (lf 114362968260804)) (node (lf 974903) (lf 891795196571336726) (lf 974903) (lf 974903))) (node (node (lf 918828891648401546) (lf 1035953265466703900) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583343) (lf 9371900864724097204300) (lf 16040583343) (lf 16040583343)) (node (lf 14295916693) (lf 7010483400919983849484) (lf 14295916693) (lf 14295916693)) (node (lf 3211559) (lf 7305766425083811184672) (lf 3211559) (lf 3211559))) (node (node (lf 696341) (lf 8855446056262632734764) (lf 696341) (lf 696341)) (node (lf 1564735) (lf 1144039658134257764) (lf 1564735) (lf 1564735)) (node (lf 123709957996704) (lf 828747003763834900) (lf 123709957996704) (lf 123709957996704)) (node (lf 123151744991243) (lf 999890383721447462) (lf 123151744991243) (lf 123151744991243))) (node (node (lf 10671579287) (lf 1117018059967332406) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 7231817306008113594376) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320782378) (lf 7674755343157132083220) (lf 60480320782378) (lf 60480320782378)) (node (lf 1035933474257109003) (lf 8191246189211708604484) (lf 1035933474257109003) (lf 1035933474257109003)))) (node (node (node (lf 4630814725) (lf 954868679756480540) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 9150666030031676768320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 8781541966586139164680) (lf 14027448523) (lf 14027448523)) (node (lf 69826907979838) (lf 828753601236353050) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1433739) (lf 94562832269356) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 9150566961834990714964) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 7010528436916257636364) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 936836690403262496) (lf 3350935) (lf 3350935))) (node (node (lf 86871553228934) (lf 1116994970222805046) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144299262110) (lf 6124949611188743929864) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383442500) (lf 7674566191972782178324) (lf 57181383442500) (lf 57181383442500)) (node (lf 1035922481624170540) (lf 891813893100847152) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 123708011454609) (lf 9150449853951027707962) (lf 123708011454609) (lf 123708011454609)) (node (lf 6912860231) (lf 720650714149552136) (lf 6912860231) (lf 6912860231)) (node (lf 140203907735727) (lf 7010483406417541988374) (lf 140203907735727) (lf 140203907735727)) (node (lf 1117004865827602439) (lf 1071965570348154950) (lf 1117004865827602439) (lf 1117004865827602439)))) (node (node (node (lf 581639) (lf 136347495497756) (lf 581639) (lf 581639)) (node (lf 24741830492172) (lf 1008926169741606984) (lf 24741830492172) (lf 24741830492172)) (node (lf 101553901283135817486237712) (lf 7010429357724455305228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 7674584212968361459744) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 864785691287486508) (lf 5435957257) (lf 5435957257)) (node (lf 102266595197074) (lf 1117009263874359380) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510338139) (lf 855760901994168332) (lf 6510338139) (lf 6510338139)) (node (lf 3244369) (lf 855774096133701668) (lf 3244369) (lf 3244369))) (node (node (lf 102815008776339) (lf 125351037042742) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691323553) (lf 6493920521460625080328) (lf 106115691323553) (lf 106115691323553)) (node (lf 4353927054535982596166) (lf 6494019607249497178132) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 123154362794038) (lf 936853188446388286) (lf 123154362794038) (lf 123154362794038))) (node (node (lf 12013854883) (lf 9150566947541339553850) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 7305658325498614562824) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129789599792) (lf 828753600967917590) (lf 62129789599792) (lf 62129789599792)) (lf 1144037459983581280)))) (node (node (node (node (lf 548875) (lf 981879282806915100) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 8412670166292385923136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 7674638242969750470664) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 1071957876451164182) (lf 1728691) (lf 1728691))) (node (node (lf 24740957921293) (lf 1026940568519524380) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 1144040757645852744) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 6125012663782550487052) (lf 14295916739) (lf 14295916739)) (node (lf 3277083) (lf 7674638256163890004000) (lf 3277083) (lf 3277083))) (node (node (lf 12013707411) (lf 8412670155297269645356) (lf 12013707411) (lf 12013707411)) (node (lf 12819325083) (lf 8855473106447699329120) (lf 12819325083) (lf 12819325083)) (node (lf 1144037465621381278) (lf 7010438369321756573716) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 94567328481308) (lf 7305766428382346068006) (lf 94567328481308) (lf 94567328481308))) (node (node (lf 4228128799) (lf 1035947767908483126) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128323) (lf 7453160220494521352200) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500755017) (lf 8191210134026410508308) (lf 66527500755017) (lf 66527500755017)) (node (lf 102261695397899) (lf 882809987549134910) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 1597587) (lf 126450682740764) (lf 1597587) (lf 1597587)) (node (lf 828759099600830600) (lf 9150593972437638709312) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362968211596) (lf 8191210127429340741640) (lf 114362968211596) (lf 114362968211596)) (node (lf 139654621749478) (lf 936831192845123606) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 385035) (lf 1144039658134208540) (lf 385035) (lf 385035)) (node (lf 62125695672337) (lf 9150593979034708475980) (lf 62125695672337) (lf 62125695672337)) (node (lf 7986733127) (lf 7674566187574735667212) (lf 7986733127) (lf 7986733127)) (node (lf 3162411) (lf 7453367399271520305184) (lf 3162411) (lf 3162411))) (node (node (lf 116558232961156) (lf 9150611975841031946284) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 1117019159479009382) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 7674539170375017906196) (lf 6778806339) (lf 6778806339)) (node (lf 126453166161948) (lf 7305703380186586021930) (lf 126453166161948) (lf 126453166161948))) (node (node (lf 14966579351) (lf 1117019159478976566) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 8191047997842755108872) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574827) (lf 8781587009179482718228) (lf 69826572574827) (lf 69826572574827)) (node (lf 1116998268757737483) (lf 8191291225207982391364) (lf 1116998268757737483) (lf 1116998268757737483)))) (node (node (node (lf 13221568645) (lf 1035933474257109020) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 1026932871938015304) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 8191291192222633558024) (lf 13893198023) (lf 13893198023)) (node (lf 140203773386943) (lf 909828290133966874) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695879) (lf 1026915279751790636) (lf 1695879) (lf 1695879)) (node (lf 16174686353) (lf 8855446078252865290324) (lf 16174686353) (lf 16174686353)) (node (lf 51683154083866) (lf 7010555458514021908492) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342661) (lf 828753601907441700) (lf 3342661) (lf 3342661))) (node (node (lf 1543675913) (lf 981890277923356726) (lf 1543675913) (lf 1543675913)) (node (lf 1144019871287591070) (lf 7010393326728413020168) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 125909316706469) (lf 6272631656766815633428) (lf 125909316706469) (lf 125909316706469)) (node (lf 102263909990454) (lf 855780693203468336) (lf 102263909990454) (lf 102263909990454))) (node (node (lf 1008911880453079184) (lf 1008908577555415098) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177349128326) (lf 6493992579054663139336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144046262788341934) (lf 7674566193072293806102) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 1035944469373550603) (lf 1071967769371410506) (lf 1035944469373550603) (lf 1035944469373550603)))) (node (node (node (lf 1630343) (lf 1008918473160097820) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1117012562409111624) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 7674512144379207122956) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326217) (lf 828753601639006240) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 8855301941074556616748) (lf 9731940489) (lf 9731940489)) (node (lf 294932) (lf 8486511200076538052698) (lf 294932) (lf 294932)) (node (lf 69825498701855) (lf 882782499758440460) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277151) (lf 882795693897973796) (lf 3277151) (lf 3277151))) (node (node (lf 837756402512576650) (lf 136347495497782) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288670369) (lf 7305577260705321746440) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 828759098391920660) (lf 131407143526567) (lf 131407143526567)) (node (lf 126452897726518) (lf 999906881764573252) (lf 126452897726518) (lf 126452897726518))) (node (node (lf 8338730055520019054755) (lf 1116994970223198266) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829174317131) (lf 747672311913824264) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175186096) (lf 6494019608349008805910) (lf 16175186096) (lf 16175186096)) (lf 126453166194790)))) (node (node (node (node (lf 1106053) (lf 94565113888796) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 9150539929242110165056) (lf 15503581351) (lf 15503581351)) (node (lf 43985633099844) (lf 855785093397463048) (lf 43985633099844) (lf 43985633099844)) (node (lf 8121147495) (lf 855766399552307222) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000833945388945089052676) (lf 1117012562409111580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1117024657037197384) (lf 11879702695) (lf 11879702695)) (node (lf 981901281160872082) (lf 7231817308207136849932) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211553) (lf 855785095008075808) (lf 3211553) (lf 3211553))) (node (node (lf 14161207443) (lf 9150539918246993887276) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 1117015860944126048) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510329936) (lf 8191029990041315360788) (lf 6510329936) (lf 6510329936)) (node (lf 102263909990428) (lf 7453376409769309945894) (lf 102263909990428) (lf 102263909990428))) (node (node (lf 6375596059) (lf 1026943867054456886) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 8781325793804024987656) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 7453367392674450538516) (lf 66528037642313) (lf 66528037642313)) (node (lf 1116994971498381370) (lf 8781541996272953114686) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 872488965) (lf 139646432886812) (lf 872488965) (lf 872488965)) (node (lf 101166882275464) (lf 8855464081656258527296) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 7453367386077380771848) (lf 6376005711) (lf 6376005711)) (node (lf 991350) (lf 6272613645666841002010) (lf 991350) (lf 991350))) (node (node (lf 647215) (lf 1144040757645852700) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 1117004865827848268) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 64876689539094) (lf 7305649320498383061004) (lf 64876689539094) (lf 64876689539094)) (node (lf 3309867) (lf 7453376406470775062560) (lf 3309867) (lf 3309867))) (node (node (lf 14228299908) (lf 9150666019036560490540) (lf 14228299908) (lf 14228299908)) (node (lf 69823216705591) (lf 1117024657037197418) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 6125039689778361270292) (lf 15369789603) (lf 15369789603)) (node (lf 136347495137291) (lf 101166479114282) (lf 136347495137291) (lf 136347495137291))) (node (node (lf 4362346527) (lf 1117024657037197366) (lf 4362346527) (lf 4362346527)) (node (lf 1026937276495052932) (lf 6493974564656153624584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110621361578709332567834670) (lf 6272586621870053474326) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 116557561364552) (lf 8191264204709729747014) (lf 116557561364552) (lf 116557561364552)))) (node (node (node (lf 11074183301) (lf 1144019866924613660) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 1117004865827602504) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 5534689831825006821388) (lf 16040714439) (lf 16040714439)) (node (lf 140203706269886) (lf 8191210137324945391642) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7600842271574581133446) (lf 1116987273641377836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 450611) (lf 1026937270387376212) (lf 450611) (lf 450611)) (node (lf 122610245001371) (lf 792710507210866700) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293511) (lf 7305676355290286866468) (lf 3293511) (lf 3293511))) (node (node (lf 2147663880) (lf 105560230330422) (lf 2147663880) (lf 2147663880)) (node (lf 4362584112) (lf 7674476113383164837896) (lf 4362584112) (lf 4362584112)) (node (lf 125909249589412) (lf 7305649324896429572116) (lf 125909249589412) (lf 125909249589412)) (node (lf 9060286518) (lf 7674737344151785357360) (lf 9060286518) (lf 9060286518))) (node (node (lf 2617548835) (lf 1116994970222919738) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 8191093033839028895752) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712428351662) (lf 6272631657866327261206) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1035947767908483083))) (node (node (node (lf 9731907717) (lf 1080976068271767580) (lf 9731907717) (lf 9731907717)) (node (lf 97318390243469) (lf 123152416637000) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 5682272791614206427148) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260685) (lf 7674593220167616217120) (lf 3260685) (lf 3260685))) (node (node (lf 10805715081) (lf 1008900880974020652) (lf 10805715081) (lf 10805715081)) (node (lf 531454995955236886) (lf 8486529214475047567450) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 105785658228184424664121374) (lf 891789699013197836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309929) (lf 936838889426518052) (lf 3309929) (lf 3309929))) (node (node (lf 8043618172539877081226) (lf 1117004865827602486) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 666607518621007880) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 792714905257377812) (lf 131407143297191) (lf 131407143297191)) (node (lf 131950724382774) (lf 108864000032838) (lf 131950724382774) (lf 131950724382774))) (node (node (lf 6778363941) (lf 981890277923422272) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 7010528434717234380808) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 828759098526138390) (lf 974947) (lf 974947)) (lf 1144040757645852683)))) (node (node (node (node (lf 1597573) (lf 102258474139676) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 981890278997311552) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 936849886690279432) (lf 114912724082885) (lf 114912724082885)) (node (lf 1040503) (lf 882787997316579350) (lf 1040503) (lf 1040503))) (node (node (lf 112711552835717) (lf 123152416636956) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 8486457149184428113996) (lf 12819226795) (lf 12819226795)) (node (lf 5704925204) (lf 6051252709085342334988) (lf 5704925204) (lf 5704925204)) (node (lf 3326241) (lf 936849888300892192) (lf 3326241) (lf 3326241))) (node (node (lf 1220629) (lf 9150566939844758159404) (lf 1220629) (lf 1220629)) (node (lf 1581243) (lf 8855473108646722584676) (lf 1581243) (lf 1581243)) (node (lf 15101321425) (lf 6051225691885624573972) (lf 15101321425) (lf 15101321425)) (node (lf 116553869918219) (lf 909818391173873702) (lf 116553869918219) (lf 116553869918219))) (node (node (lf 10805829787) (lf 1144037459110920246) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 6272586614173472079880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860028488) (lf 7674737328758622568468) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 105562444988480) (lf 999903577860980798) (lf 105562444988480) (lf 105562444988480)))) (node (node (node (lf 1409392645) (lf 1008908577555300380) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 9150620994035402981440) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 7453376393276635529224) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 7231844337501482516506) (lf 2089087) (lf 2089087))) (node (node (lf 1302673) (lf 1144046255204073500) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 8412697198885266473044) (lf 16174686383) (lf 16174686383)) (node (lf 1835220) (lf 6494001588452941152268) (lf 1835220) (lf 1835220)) (node (lf 3260721) (lf 8781541979780278698016) (lf 3260721) (lf 3260721))) (node (node (lf 253975) (lf 954865381221548086) (lf 253975) (lf 253975)) (node (lf 140200686117039) (lf 5534653800828964536328) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 7010483405318030360596) (lf 1876069) (lf 1876069)) (node (lf 864785695783780396) (lf 8191246174918057443370) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 53330676293661) (lf 7527136375461634375738) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899528771) (lf 7305631303900850290696) (lf 4899528771) (lf 4899528771)) (node (lf 140203907735783) (lf 6125039690877872898070) (lf 140203907735783) (lf 140203907735783)) (node (lf 131950724382792) (lf 936857581124190278) (lf 131950724382792) (lf 131950724382792)))) (node (node (node (lf 1105927) (lf 125351037042716) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 116555346772040) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 6124985642184786214924) (lf 62127843418185) (lf 62127843418185)) (node (lf 3252619) (lf 936833391868379162) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 7527109346167288709164) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1035944469642133588) (lf 3959873587) (lf 3959873587)) (node (lf 122060489179290) (lf 999900281742016524) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293515) (lf 7305703376888051138596) (lf 3293515) (lf 3293515))) (node (node (lf 85231410240267290920763402) (lf 112155286896694) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575601) (lf 5534689829625983565832) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616103) (lf 828753600833699860) (lf 61029942616103) (lf 61029942616103)) (node (lf 116557292929078) (lf 909823888732012592) (lf 116557292929078) (lf 116557292929078))) (node (node (lf 11476967587) (lf 8265096210403906191418) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 6494001586253917896712) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 7674584207470803320854) (lf 62129856716849) (lf 62129856716849)) (lf 1035951068658057312))) (node (node (node (lf 221195) (lf 1008922871206674460) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1035953265466703944) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 6272568601973985820684) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3211535) (lf 7231889376796291186720) (lf 3211535) (lf 3211535))) (node (node (lf 14027071633) (lf 7822338316140471222316) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 9371981937213971415130) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 8781587004781436207116) (lf 140202833862863) (lf 140202833862863)) (node (lf 3285391) (lf 855785095410728998) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 1026937269984591926) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 6051207670890045292552) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 891813891221798932) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 102263910105146) (lf 111063023288394) (lf 102263910105146) (lf 102263910105146))) (node (node (lf 15369281699) (lf 1080969471201968192) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 7674611221371986198536) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 792716004769005590) (lf 811059) (lf 811059)) (lf 1117024658312331376))))) (node (node (node (node (node (lf 286725) (lf 94562832187420) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 9371864829330008408128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 7010555456314998652936) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 936849887629803542) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 1117009263874179100) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 126450951569480) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 675616916899020812) (lf 6107603027) (lf 6107603027)) (node (lf 3162395) (lf 7010555469509138186272) (lf 3162395) (lf 3162395))) (node (node (lf 1812127763) (lf 9371864818334892130348) (lf 1812127763) (lf 1812127763)) (node (lf 32438948806682) (lf 1026943867457142880) (lf 32438948806682) (lf 32438948806682)) (node (lf 1008928926708908190) (lf 6272568606372032331796) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3219847) (lf 999900283486847014) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1144030862041055286) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 7010438362724686807048) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 1071957876316946452) (lf 57731273498697) (lf 57731273498697)) (node (lf 1026922978950807610) (lf 130854232637544) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 1335435) (lf 119852807667740) (lf 1335435) (lf 1335435)) (node (lf 11879620745) (lf 8486511185782886891584) (lf 11879620745) (lf 11879620745)) (node (lf 936861435992506508) (lf 7305766411889671651336) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114800375) (lf 8781541974282720559126) (lf 17114800375) (lf 17114800375))) (node (node (lf 918828891447050372) (lf 125351439925276) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 8486484170782192386124) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 7231844329804901122060) (lf 14295802005) (lf 14295802005)) (node (lf 3227943) (lf 8191210140623480274976) (lf 3227943) (lf 3227943))) (node (node (lf 1946329093) (lf 9150593961442522431532) (lf 1946329093) (lf 1946329093)) (node (lf 35738356244535) (lf 9150666049822886068324) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 7010456383720266088468) (lf 1859683) (lf 1859683)) (node (lf 123154631229468) (lf 8781650069469870669862) (lf 123154631229468) (lf 123154631229468))) (node (node (lf 12819095707) (lf 1144039658134208566) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 7305604282303086018568) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830449360938) (lf 909808495569223700) (lf 58830449360938) (lf 58830449360938)) (node (lf 1035933476740448320) (lf 891820485338775620) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 9463472261) (lf 981890277923356700) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 9372062987713613070400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 7674755336560062316552) (lf 14027448519) (lf 14027448519)) (node (lf 140204310388959) (lf 828755800259641370) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695883) (lf 918828887084285996) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 9371927890719907987540) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909905995) (lf 7305676342096147333132) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178821) (lf 8781587015776552484896) (lf 3178821) (lf 3178821))) (node (node (lf 10134634630) (lf 105557948629046) (lf 10134634630) (lf 10134634630)) (node (lf 1144019871287689390) (lf 6272523563778688778248) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 57181383442468) (lf 8191075026037589147668) (lf 57181383442468) (lf 57181383442468)) (node (lf 94567328989228) (lf 101166881767472) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 105563922088080) (lf 918836583665827898) (lf 105563922088080) (lf 105563922088080)) (node (lf 98531217785703672605851654) (lf 8781370829800298774536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452495) (lf 7231844335302459260950) (lf 140203773452495) (lf 140203773452495)) (node (lf 1117004867103031372) (lf 8191291228506517274698) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 1122439) (lf 139646433034268) (lf 1122439) (lf 1122439)) (node (lf 26391299260428) (lf 1026940568519524424) (lf 26391299260428) (lf 26391299260428)) (node (lf 101553901350691461298454544) (lf 7231790286609372577804) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211529) (lf 8191093047033168429088) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 7527136367765052981292) (lf 3288604689) (lf 3288604689)) (node (lf 409636) (lf 1144030862041235540) (lf 409636) (lf 409636)) (node (lf 69825498701915) (lf 7305793435686459179020) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260753) (lf 7305793448880598712356) (lf 3260753) (lf 3260753))) (node (node (lf 120407194820755) (lf 126450682888246) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526449) (lf 828743704423596040) (lf 12953526449) (lf 12953526449)) (node (lf 4353927054535982596134) (lf 828755799856988180) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 123151745204235) (lf 999903583229689918) (lf 123151745204235) (lf 123151745204235))) (node (node (lf 15235080355) (lf 9371954898024021098554) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 7453232278088559411208) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129386946608) (lf 7305658333195195957270) (lf 62129386946608) (lf 62129386946608)) (lf 1035953267949748324)))) (node (node (node (node (lf 286739) (lf 1008900880973791260) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 8486457142587358347328) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 8191147077034557440008) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 7231979443291280621590) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 42333143932933) (lf 1035947767908483100) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 131948912394312) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (node (lf 3293467) (lf 8191147090228696973344) (lf 3293467) (lf 3293467))) (node (node (lf 14161191059) (lf 8486457131592242069548) (lf 14161191059) (lf 14161191059)) (node (lf 12550824091) (lf 9150621011627589025888) (lf 12550824091) (lf 12550824091)) (node (lf 1144036915530023070) (lf 7305586274501646270484) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3624108043) (lf 855775195645329446) (lf 3624108043) (lf 3624108043))) (node (node (lf 6375612447) (lf 1080983764853276726) (lf 6375612447) (lf 6375612447)) (node (lf 55530505150531) (lf 7674521149379438624776) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642341) (lf 855765300040679444) (lf 66528037642341) (lf 66528037642341)) (node (lf 102263910383674) (lf 7674737351848366751806) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 1597603) (lf 7113981980) (lf 1597603) (lf 1597603)) (node (lf 101166882275492) (lf 9371954901322555981888) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 855758702970912776) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 999881587628425238) (lf 2039929) (lf 2039929))) (node (node (lf 385031) (lf 126450951569436) (lf 385031) (lf 385031)) (node (lf 62126769446929) (lf 9371954907919625748556) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375923735) (lf 8191075021639542636556) (lf 6375923735) (lf 6375923735)) (node (lf 3195179) (lf 7674728328156437577760) (lf 3195179) (lf 3195179))) (node (node (lf 14228299922) (lf 1035922479409578028) (lf 14228299922) (lf 14228299922)) (node (lf 69823350956087) (lf 9150666050922397696102) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 8191048004439824875540) (lf 7181492323) (lf 7181492323)) (node (lf 9060565020) (lf 792726999885283370) (lf 9060565020) (lf 9060565020))) (node (node (lf 14966841503) (lf 1144040757645852726) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276964839618) (lf 693629116385280008) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129856929871) (lf 999880488116797460) (lf 62129856929871) (lf 62129856929871)) (node (lf 1116998270033264704) (lf 936856481612562500) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 10000375941) (lf 105560230330396) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 1035940071326974024) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 936823496263729160) (lf 14966972619) (lf 14966972619)) (node (lf 140204243271902) (lf 936849887898239002) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1433759) (lf 1035922479140749356) (lf 1433759) (lf 1433759)) (node (lf 132504104607889) (lf 9150593983432754987092) (lf 132504104607889) (lf 132504104607889)) (node (lf 50033282596890) (lf 7305703363693911605260) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162439) (lf 7674593222366639472676) (lf 3162439) (lf 3162439))) (node (node (lf 2214780937) (lf 1008911876090232886) (lf 2214780937) (lf 2214780937)) (node (lf 1144019321196232862) (lf 7231754255613330292744) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369781444) (lf 6493992585651732906004) (lf 15369781444) (lf 15369781444)) (node (lf 105562176487478) (lf 7305793455477668479024) (lf 105562176487478) (lf 105562176487478))) (node (node (lf 1008911880453079184) (lf 1026922976333332538) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 126457193447558) (lf 7010501413119470108680) (lf 126457193447558) (lf 126457193447558)) (node (lf 1080995317645164718) (lf 8191075027137100775446) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 116557293109332) (lf 999913473465630800) (lf 116557293109332) (lf 116557293109332)))) (node (node (node (lf 1122313) (lf 1026932871938015260) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 1144034160575987784) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353741) (lf 8191020978444014092300) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178765) (lf 7231871362397781671968) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 9150449846254446313516) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 8855446081551400173658) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087631) (lf 7453376395475658784780) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 7674737337554715590692) (lf 3318163) (lf 3318163))) (node (node (lf 981871590588432522) (lf 139646433034294) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 869299194036617376) (lf 7453151213295266594824) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 127008828350631) (lf 7010555462912068419604) (lf 127008828350631) (lf 127008828350631)) (node (lf 126453166161974) (lf 107764488405060) (lf 126453166161974) (lf 126453166161974))) (node (node (lf 1351717) (lf 9150666026733141884986) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 8781397851398063046664) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507124760752) (lf 828755799991205910) (lf 132507124760752) (lf 132507124760752)) (lf 1080990363735162982)))) (node (node (node (node (lf 1138821) (lf 1080958476085461020) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 9371900858127027437632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43985633099788) (lf 882806691161735176) (lf 43985633099788) (lf 43985633099788)) (node (lf 991351) (lf 7305793441184017317910) (lf 991351) (lf 991351))) (node (node (lf 81000834017446539126980612) (lf 1144034160575987740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1144046255204073544) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (node (lf 3244321) (lf 882806692772347936) (lf 3244321) (lf 3244321))) (node (node (lf 12013756563) (lf 9371900847131911159852) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 9150666047623862812768) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510329888) (lf 675621314945531924) (lf 6510329888) (lf 6510329888)) (node (lf 105557411463179) (lf 7674737338654227218470) (lf 105557411463179) (lf 105557411463179))) (node (node (lf 4228112407) (lf 1035951066443415606) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 5903651732698609958920) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044900) (lf 7674728321559367811092) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 1144016568389681163) (lf 909831585313407038) (lf 1144016568389681163) (lf 1144016568389681163)))) (node (node (node (lf 1409359877) (lf 864793387331960860) (lf 1409359877) (lf 1409359877)) (node (lf 101166882259080) (lf 9150611986836148224064) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 7674728314962298044424) (lf 7449747535) (lf 7449747535)) (node (lf 991336) (lf 6493974574551758274586) (lf 991336) (lf 991336))) (node (node (lf 81605370723245044590002182) (lf 136347495776284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333661712) (lf 9150666036628746534988) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 531476438579724310) (lf 7453223273088327909388) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3178801) (lf 7674737335355692335136) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 9372062976718496792620) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 1144050653250650218) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 6272613642368306118676) (lf 15504007363) (lf 15504007363)) (node (lf 136348770959388) (lf 855777394668585002) (lf 136348770959388) (lf 136348770959388))) (node (node (lf 4362346525) (lf 1144046255204073526) (lf 4362346525) (lf 4362346525)) (node (lf 8412670172895966150788) (lf 828750301493461000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110620845065368920025317422) (lf 828747003898052630) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 119856096297032) (lf 909835983359918150) (lf 119856096297032) (lf 119856096297032)))) (node (node (node (lf 13221666949) (lf 116553870278684) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 981901273039798344) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 855768598575562778) (lf 3187075) (lf 3187075))) (node (node (lf 1187857) (lf 1144008871808253996) (lf 1187857) (lf 1187857)) (node (lf 483379) (lf 8855464092651374805076) (lf 483379) (lf 483379)) (node (lf 120410684874907) (lf 8781442889593360089100) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162443) (lf 7453250307880231714852) (lf 3162443) (lf 3162443))) (node (node (lf 1269787) (lf 1080969471201902646) (lf 1269787) (lf 1269787)) (node (lf 4362584096) (lf 8190984947447971807240) (lf 4362584096) (lf 4362584096)) (node (lf 15369535652) (lf 7674584206371291693076) (lf 15369535652) (lf 15369535652)) (node (lf 4832280587) (lf 8191246178216592326704) (lf 4832280587) (lf 4832280587))) (node (node (lf 2885984291) (lf 1144016568389795898) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 738665112659066888) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 6493992586751244533782) (lf 1974385) (lf 1974385)) (lf 119856096428122))) (node (node (node (lf 79174032212100) (lf 1117004865827602460) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879686285) (lf 1080987063388209224) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898670284) (lf 5903633720499123699724) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293453) (lf 8191102054232423186464) (lf 3293453) (lf 3293453))) (node (node (lf 11879456905) (lf 1035922479140896812) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 9150612001129799385178) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 8191264172823892541452) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342697) (lf 999889284209819684) (lf 3342697) (lf 3342697))) (node (node (lf 18143888236565) (lf 1144026463994478646) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 8781316786604770230280) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 8781442893991406600212) (lf 135805189808295) (lf 135805189808295)) (node (lf 136348770959414) (lf 1071965575314260038) (lf 136348770959414) (lf 136348770959414))) (node (node (lf 6778298373) (lf 1008911876090298432) (lf 6778298373) (lf 6778298373)) (node (lf 99740291233317385855918090) (lf 7231889363602151653384) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 7010555464011580047382) (lf 974931) (lf 974931)) (lf 1144040758518464614)))) (node (node (node (node (lf 1204359) (lf 105557411676188) (lf 1204359) (lf 1204359)) (node (lf 12416589991) (lf 8855419045659984740416) (lf 12416589991) (lf 12416589991)) (node (lf 114912724082829) (lf 999900281473581064) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800631) (lf 7453376400973216923670) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 1080987063388209180) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 954875278302806092) (lf 16040452267) (lf 16040452267)) (node (lf 46734747664404) (lf 6125039685380314759180) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195173) (lf 999900283084193824) (lf 3195173) (lf 3195173))) (node (node (lf 1946329107) (lf 8412724198492798189612) (lf 1946329107) (lf 1946329107)) (node (lf 1532077) (lf 9150621013826612281444) (lf 1532077) (lf 1532077)) (node (lf 15101321377) (lf 6125012668180596998164) (lf 15101321377) (lf 15101321377)) (node (lf 116557561364508) (lf 8781559997477323096102) (lf 116557561364508) (lf 116557561364508))) (node (node (lf 10805829783) (lf 1035953265466703926) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943860034904068) (lf 6493947543058389352456) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61030076604459) (lf 8191246162823429537812) (lf 61030076604459) (lf 61030076604459)) (node (lf 954868679756480523) (lf 1071961172301643838) (lf 954868679756480523) (lf 954868679756480523)))) (node (node (node (lf 2483134469) (lf 1116994970222805020) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 9371981922920320254016) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 7674737322161552801800) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 7305631313796454940698) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433745) (lf 1144050653250650140) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 8486484175180238897236) (lf 132504104607919) (lf 132504104607919)) (node (lf 16644833492) (lf 828753600296828940) (lf 16644833492) (lf 16644833492)) (node (lf 3309873) (lf 8191264183819008819232) (lf 3309873) (lf 3309873))) (node (node (lf 450583) (lf 981886979388424246) (lf 450583) (lf 450583)) (node (lf 140200686117023) (lf 5682227753418909384712) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731139264581) (lf 7231844334202947633172) (lf 57731139264581) (lf 57731139264581)) (node (lf 94562832187399) (lf 891806191687614506) (lf 94562832187399) (lf 94562832187399))) (node (node (lf 6510092321) (lf 7822284280641524072506) (lf 6510092321) (lf 6510092321)) (node (lf 5302198343) (lf 7453205256490795139080) (lf 5302198343) (lf 5302198343)) (node (lf 132507192058063) (lf 6272613643467817746454) (lf 132507192058063) (lf 132507192058063)) (node (lf 136348770959432) (lf 8781587036667273412678) (lf 136348770959432) (lf 136348770959432)))) (node (node (node (lf 73735) (lf 126450682888220) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1080980466318344264) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 6272559594774731063308) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 6125057710773940551712) (lf 3293443) (lf 3293443))) (node (node (lf 5435957261) (lf 8855274919476792344620) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 8855473099850629562452) (lf 3691405347) (lf 3691405347)) (node (lf 120410617757850) (lf 101164465848332) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342667) (lf 7453277329477995986980) (lf 3342667) (lf 3342667))) (node (node (lf 85232590831888008332066826) (lf 116553870278710) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575585) (lf 5682263782215928414216) (lf 12953575585) (lf 12953575585)) (node (lf 57731273252903) (lf 7305658332095684329492) (lf 57731273252903) (lf 57731273252903)) (node (lf 116557561364534) (lf 936845486496284720) (lf 116557561364534) (lf 116557561364534))) (node (node (lf 12013838499) (lf 9150539925943575281722) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 828753600028393480) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454063665) (lf 738672809240461334) (lf 62129454063665) (lf 62129454063665)) (lf 1035951066443415563))) (node (node (node (lf 352267) (lf 1026937269984591900) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 125351439925320) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 6493929530858903093260) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3244303) (lf 7305676353091263610912) (lf 3244303) (lf 3244303))) (node (node (lf 14027202705) (lf 8265060173910305767468) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 1117012562409242714) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862815) (lf 5682272796012252938260) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309935) (lf 882806693175001126) (lf 3309935) (lf 3309935))) (node (node (lf 17594132414484) (lf 1035944469373550646) (lf 17594132414484) (lf 17594132414484)) (node (lf 15235326147) (lf 6124994647185017716744) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 909828289731313684) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 954865384912748602) (lf 999913478834339920) (lf 954865384912748602) (lf 954865384912748602))) (node (node (lf 125905692565667) (lf 1116998268757803072) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 8191120055436793167880) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 8781442895090918227990) (lf 679987) (lf 679987)) (lf 1144050653250650119))))))
set_option maxRecDepth 524288 in
private def p32799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29a051c08301453fa60358fe88807022420144078112101a10bc06b042d09560438254849b021c126424f810e093a128c08704a1094e04382528143020c050409f8106027a052c0830149051603481449fcb02147f2416f810a05ba0b6c08502d905ce0428172879f01b41e743d180da0f42805c381201544c602686ea9fb701ac7ed512f854a42ba356c6ad048d44b63118600a2572dbc0bd8b52a0db01a4836512980fa04140bb815c8d5f04240a3c069028d050e0348142841b018c358820d0d5d449e893817902ee31aa893ccab02f6350a892c28301ce0d4c158414980d2067c0a4468d80fe064c17e868d02b9420684086aea2470c840e351218a46072a88fc52308fd43160d1851f03910f4e03683d28d1b1a3412450618a3e068c28650138a3e072a346d0c50d191b0e37786c28dbf1b1436f46878e0a1a1a354d061047e404a353c07b01ba097c01f8092841b1c0c38386a10d4e1ae40fc820d0b060aca32fc0130cbe1aa20a1c19f028544760cf80d49fdf021c7f74ff5809a3fd288dc61f0c01416e14f85d4816f02dc2ee905aa233097c06e905ea22f018c10646818d0202da88ac0ff088e0352889c4891fe1444607f910f88920352409c813012d443640e832f106d442e15e80d4a213177423251078d9e199233ec0b70db219f21fcc37707f141f683e80b6a20b0a1c830510381fe440236cc7070db14406043829301a9101604484048cf7017c05b867b0e0a1994039800720c90b1e16380d4a1ff03ec0e444098112102287ec06b052a035287dc353108543e622b850ea1ef189430050f581e210b2879c035012d43c607184390cb943b6218805f06ee43b2877c05f21db0f741e350eb81c610fc2af865ca1d31b8423250e781e217ca342c685016d439605b867b0e0a199403943f98b3e0fe2871c5131ff5438633486e48cbb0f7c02f865c85ff0bfc30048f18cf602da46cc8d911e20cd4461505ba0b60ad2832d0650419437e02a812aa1bb0d4c15a50db8a26119a83ed07d041d41c600980b720e2196235ac6ef0d69436608490d2a1af0a642ea50d581a611fa869c069035a0512365c7030d95204e40980b6a1a319f405b507385fa02dc839815c9ff702dc2338ffb0cf5433e14c85eaa19b19a4339424585fa0912865c48909ca1332864c1a7052e0d2a863c07f0489431637e86b2a1871ba43628678a1831ad43778676a12b020c0788275212942fe09081251105197e377865ea17b184c31946838d0602da808c2d705d11ab63569011056142ee23785eea17318742748644a16f069c1a750b585ba0cd418150b381de4162858c4f1123942be22580d48d4703b435150ad80d206ac0a150ab86c603d40e350a985ae0b9a853c247016e41c435750a58e0a1ab2851c351056942860ec85630421427e38186a68cd31c0c334509d81fa426e29181cea1331abc84082b2a12f012437546718e0e19c282ed05d05654256028809ea1271c1c357507da0fa1a9a846c063211941ee0c48179016e0254409c67b0e0a19ba369c0dd04be0aca351c083008e027a330c81303ea229232bc6a30d52195c33086650daa41ea33fc67f016d197605b867b0cfe195c32e86650da641ee83d8072a1231c0c369508f8d521bbc36a508d83b20832845c1ab211301a40a4508781aa00940a2508581260ac4841c67121031c1c35c507f8112111406a507d8e0619fa35fc6610d7d41ee00483c6a0b3020c82c50798dfa1a32809d013056141de150834ea0d741ac35150758e0a1a8a344c7070d111b3e38286cea0e71a24838c7070cf941be34686fd0db505c60428170a0db04240a1506b8e0a1992831c08720c540260449008a0d3198435450678a561682832c6a9016e19843415063853a09420bac08502e941860ec820a82eb04440ba505f8562417605b905b8d6e1c1433d5059809e027a82bc0bd017e0d3a82ac4a70261414e30d8642a0a311642124349810a05d21a3c349019e0d1a827c5bd0ca141360f281e70c1d389e7138de70aba3892825c62720930bdc31d50478372145a822c6130c89410e07e81cca083121424e503f8c420f0c258503d83be00c281dc61f0c8940e60df8356a06f12242665035837a0d5a819c4590bd540c609f82f2a05f189c328502da056183a15fc2cf057e0352815c02b005a14ea814c1eb053e093a813c625027e12ca812c29d0499408e14d824e89030e9c212447788ee030424042f18c3e0cbc1785021890a126a80fc019005a0ec2137c1dd04de093280ec10d0255406e044844d0702102280cc1090255405e00380010502083480ac2b320271a8c808c7050d6d403e05e80c10a0d403606080d103910f2e03683ca83c3031c066803083bf077c0f0860ea01701b422683caa013113c20450078c4e1412802c5eb0be60a64801c45701a940060d185068dd703d403bc06700ed074638286ea8397074405e81ca9fff14847fec44908fd3fee38286e09ff30a642e94ff381120dec7f94509888e0f3603683790799141628480d10a093fde033844707993fd603380f900ed3fce20e844508013fc61f784ca9fdf0a7c1284fed87de16927f5c3ef099d3fa62ba8fda9fcf185c31a4fe5823205ba7f1c6190c693f86246848f00613f7e31a85f905cd3f7615585e69fb7078c14d82169fb313947ebc48909953f5622e84611559) (ReplayFast.packedGroup 6 0x5dc0bc8c64a49b014c051524b8b66414a924c23f0601491e0f481eb0c1d491603f827f0d05490e28f850ca483020421d86f8a47f0a340cd867ea47b03740738b40a47703ec91cc1a101a948de26d8ff2a46b03ec919c1a301a948c622a83d0a45f0a4c134922d83ba0932915c04b00ed48a62c9858f15112a062c4858d0b0a2a02913c52b0a91489602c9164a447103c2068c66a4430aac1aa40138dbe004a90fc0fd01de31b290ec281050a358a90dc259218d48662cf9098a42f13241fa521384b6484a90ac0550261484e04990c1218d48462ba8216a41f1764544520da0f219d404a520b8322041c0ae51ff807e47fa870d0e108c916e62cf85b8a413021c14e80d4a40f2e542cf8b8ca40b0164018520383ae0974863508184fe0ac484090c6848f09fc0eb8259048d4806220855b078d47fe207825f012e47f684182b2a3f7177415a51f9834a47de0888144877311341dc51f5834e0c5c14e83449e730c5c81247f181e2028a3efc23f0b5a3ce23e6c5290a8d04d6085816c825f04d400c812e8f1316b4321472b80f61cac03e818103061e240dc87de8f131cac3c487f10972048c3e651f38c12153a1dcc38107a50ebe1d7801d077147c607980a2a3df180c2a847f585aa0b9a3c4c78923b21fd28f6c5fb093547ae24584a8860b0cb418251e9874e12a28f3c2cb0bd9479616a832f05e5478e30485510a9e01641be83b0a3c307f401851df874e15528eec5ad0b49476e29a8030a3b3184c31a51d5893a17dc31a51c18a6a14cc01851bb89161362163c60509b10aee15d82c68fd711d429247d58b8a0352131c2ab04c51e268e587890fa91e9609481828f131e943ef84f90fd61e2426d47eb8f4a1f7c27c86052376193a3c4c7a50fbe13e43f5808100fe16942d385a90bfa19548e0830d0f11472e03e80810912133a8e2c32506ad1e963f591cb010201fc2d285a90ca247548e287a4a3af185c2c78632a3ab01f403f8325060a0cec3c451d385ae0c1a8e8c29f239f077412751cd810201fc8de51cb8c4e1fc48e4c6110c69471e03e807b2385471603e807b0e56470e0de8180a38301f403f8306a37f112423a80d4a377020403f85a9237546f629585a6a37716943f551b9890e133a85bc29d062e42da8dbc0630daa4244834867f0016445a8dac081087a1be28d9c08301de035272ac053014136ee202840906f610b26dccdb9032246ca6dccdbb1b72066472a4dbb832e064c0cd8dbaa2e303f48b851b3832a064c70951b181ca03640718cd2a35f0ddc1ef9107878e441c039519d833a46728d6c1a301fa443a8d5cdfd07be37e28d4c17d0125469e01d80e3234b0f9403951a385060d4c34186c3066d32ae8d18bbf01b232aa8d1c0e101b62d4a023c0470141468614c85e90896173a8cfc111028546762698fe4a337030405f85d0a33317642ad85b6a32f183c0ef80310a66081a8cac10b232706740b6519182da05c408c84d8a13309640eb9098a31f034c23d518d8032051a8c5c1a1039d46262628506a30f11242864fc79f8e10d421f8fb29f8f3f1c2198fb48ad715ac2b8860ea2d706548b55185870a0e0c307518384ee42ca839c07f051241ca8c0d06b222d45fe1bf83b0a2fb111c1e9517b8b86193a8bcc4350df145de0d08344a23b01a488e5175819e071a8b9c0d308f145c629081cca2df06bc1a2516d8342071a888c297035e4442801c1af200545ae21f9064a25f06ac034912ea2d305148b3c02d079545961bf83b4a2c7114c1e95161850215742ed85b6a0070a94801515f88a60f428aec37922b7114c1e55159888e453a8abc4130129455605f80bd0689454e22383caa2a3111c23c514f86f20f2a8a6c02f0765452e02380ed00ed4056140855d0bb6405488b50e98df243a28a4c02b040d451e3269145869e0c741a6513ba2760d128a1c13f04154506326850ea27f077c103513d8cd201ca89dc2a50c9d44e60698344a26f0a9489ac45501a9426613f9099048d446602880ef04f2027a88ac64d054a0d32879c0f30846028a240c04f026a04ac04f80a7005603cc24082068d5b01fc12c81d70d5943c6062834486ff0dfc1be860ea1df065437c50eb8502421606e803f04be421286ec20f211e0f1a354c0630d511ab613f86aca10b01ec84250db80f64462409c07b102541960319064a0fb018c83e507b81b641ea850c08121e123c614090ea8caf019432b468d85121a32122c07f04891c1e21a90da8e0b0a0c86e43f981020fe2381c06521411c0603691148dff10cc87746fd80f643ca039c05f00e5057603e815c8417018c105409780f6025a123c07f048d057e03e815e82c701f40b143c780ca0f1a049c07b0125058603e81608423018c108420f80c6083a1fac08107e90fde04083f6812b01ec04a409980f60262124c07f0491196e381865a8de71c0c37946a18e061a8237cc70511e11bde38286f88daf1c1436b46c58d8a1c0237ac6c50ded1bc636286f08dd31b1437446cd8d8a1b32377c6ef0dfd1bb637786f48d931bf437646998dfa1a6232cc7070cb11a7e38386c88cc71c1c34f40138cc6004a32dc65b0025196632c8012a2670bf40c98289066d44160319104a253062489450ab834242aa814c0872051408e0439022a04b021c812501d80aa4072137c08704dd3ffe07e8ffe8803022420040a78106)) (q (ReplayFast.packedGroup 6 0x32405d86272092073c066806d00d24a5c23f9299253638443ee87a30eda06fc09f8dd107be3722708d29b019a02ec23c847f00da01a4708929d0786389294ed29b019202ec0e7814f00da0f0c75d4e11819202ec0e7806d07be0f94708814f1d56129c8d5c14d1a8138461f283df0b0e01b403580691c4637247138e170bd219341d391ab1c220d4c3d0529b819202ec0e7806d00d601a43dc879b0eaa1eec0df813f1b7a37442af8dc8a53301b403585bd0b014a5e06480bb039e01a494c92970f721e6c3aa81bf027e373294cc0691c5a053c7625297819202ec0e7806d00d20f7c7109295829e3ada949c3c317154a46036806b251f14c42bf528d824a4102945c28120c94a2632b9116a50f182430681eca50b0754941c28f222d4a06231927fa27a1b9293ec45507a549ee06880c1039d49e606080bf0c9a175293bc37b08011a3e082817b02bd001617e825b0d1e0574002800f24251a3e34790790d6a19d41228007012549d62648162a42709fc909527380c2066434152718712183a108c287042149be08a8144a4b70eb402a8554a4b307142388524a4af11441c48402a35f36ec214518187d21682843c121024a21fa803c121024a1c6a719c069210d36d60ac84cc998716f43fdc62b0c9d18c630a86308bf70e5424f85fb0a911f7e1ca87d38a5615123e1c1a124111e663af85fb0b4112662fd84990a911e3e298854e8f03161c29485448eff024420d47698b5a419a3afc4e709951d0e2d587418a5e1682399c053014d1c561908300860f4604039430186020c1c3ca8fe30e9911f679a8cdf04b63d1a183c30118ea0c1c31d80c7018a18a43138769200e1e2c3cc87d30f1e17542d98f84860f1d349288089004a005c042871509721dfc0968485024604fc8138cff1a22138c26484dd0f010c06928875f060e11f4180870d0112009400b8085097204b43a08485024604fc8138cff1a22138c26484dd0e850c0663a925106021ccc11f8087027e37ba180cc7524a20c040ac8085010632440488025002e021c25c812d24ae148c3b887c3047e04fc6da47718112020c214430198ea49443b88301047e022404292590fad1dc692d83250ff646bc31387710a3e194a180c2dd06011f6e091904088fb0c1c3af8fe718ea031c06280c3010e1d2439b847d24c21ff43ed87d91a6e0d3c40085d10fbe1fe23edc7490e6e0b740ac8e350ff111f63e380911c66020c0438cc2860f1d7c16e8fe70fb611f43fc8749047e347c3ec830702b21cda3f1c6230a5e180223ecfe70fb611f43f187d0a09f18ac827526d8c223d9e19286508fc71f8c044808309360e2c21547e381120214241848709be1f6223ecfe70fb61d243f180c7017211f43fc87c71ece08fc13280910e6d3d9e7f387f91fce1d2463a823f23ce020c04385e91ece490e12f8cc29ecf021c79447e398ea3f9c3ed87490fc63d9c93487fc9ecf1f1c043845f0ff208fc7994e518c46391e29486008fb731d43ed84e31be632343e94df38112021426e47db98ea1d7c3ed8c8d8c4e18ea3edcc7524a2031c06280c3069e14343ed47fb818a009c10b87e58c5218ea3edc087010a39447b382fd027e37ca3e9c7e50fa613a43ed47e589ca13c43f24771804a005c0958c8c8ed3031c0618089010a1814313850d09c11d7e63a8089010a1dc43b487fb0ec6347c3af8e4709c61372723c4850a2e06c424e811d0e2205dc92b47fb8e22056486587688ee31ce463a87fb0e2205643b887388ff71c4406380c30112009400b80850ec6347c69b84dd248604b43fd4771810e02143b88e468fbf0cd43ef526b872e1512934c2cb0be549962838654991f34ec692817918c531d69288c7524ca0c8439c82dd191e1d04933c12505d1323e68f8743010a1c34718812102b204fc67f4c8d991e324c17e8c8ca4cb31d4190873aa4c7080c13d4edb85aa347271bc2d505d138c60128017025531d663a874d05aa1c5468ec12105d1329621e8c8b8b761bbc3414c7586d231d23b8c23f0ee131d69288c750e22322c11f87329917009400b812b010e322c09f8d06991702e400b8087191604fc6df4c8b8296054403b8b8098eb009400b812b24a2020c0428c8f194a34747188c750296322a652c025002e04ac647823f194a022404284df09ba120c27190270ee1329601280170256323c11f8ca49c63096c12e817d1c6e08947184d1d8106021462b825b04ba348c1128d1c991b020c0428c8d1925333612e8259199932ce659825b1db54986044808308de10a292fc52b0a8d1fee647823f0ff534de044808509f213723fdc0c50186022404287d709ba13e41a787fb1925323e0438c8f24be05e40bd8d36a4bf323c041808718be05dc6504ca5994a1cca92ec3ef0b41347e04480851a3d1c7e09081250e3d40c616e86252061496e044808524b3137426f84e30906409a927c025002e04b2719c23f0ff1347e24584de991b32341778cff1b6605f463a4c8d810602147198d1f02fa323271ac23f060d323e0418087010a323c71a817d1a411fee3b883350ff546be3ed83350ec538ee01a8d3d887246ba652c1590fad324e04180851926493c69e817b1949324e6498e3aa4af020c0428e39192205f4692525588fe10a2929c32706ad494601280c3028932660be81771931349e243849c9927349c0be8c92a49f) (ReplayFast.packedGroup 6 0x136c2044e1189864b940338bc10a3a12bc70847cb804600541da87cb252218e426047cb80d6019c97687cb0abe2fa49708bb08f9704943e552ed80ce313c9708bc4a5d712e432bc4af0cad4ba60a58580a54b16040a592a4a5cf1a9488b52a5a5ce4acc1ee8fd325494b9e95983dd00ce4a9428f84af25554b961b482f8a5bf14748c4524589aa05ba137c30b04dd30460738c109e4f01f403d807f0192019c00f8f27167e2d1c188816c9e4f01f404080bb00ce005494a80a1083e2ea2704d0c70d6a49125c2c4af1f611d962c0811d1c12019c95980690eca2e141ee92e11e4d1d960338581029a047470492e10eca3072963c0bb002a108c05052b38b024b1c95992e1029a01b403492dea5c70aac1ac52e18a463f4a7d2cfa507c60f947de52dd844a1542959c58125ba047495992c6a5bf38841f38e24a52b032405d801f002a4a5404f52dda58e05442c052d982fa4b6296dc07f03b2196296cc0db01294b1e033806d0b0201a45c58c1902962ef406480bb06d2071a962c609095147ce1d391f309514a7670d8c3b07aa313a2c0d29d00da019c2c092c716d94ad614092d89c370f6c96245818b02386c94e84af25694b661438bf0a56b01a40338b8925470f5c5c9529da56a0f9496c92db253a148c951529da56a0f9496c806d253a3f4c75d529da56a0f9496c929ca5b74ad41f283e325b201b47de52bd84be025a95ad2d91c3601b495a8fa59f4a3e8a95ac06d1c364b640348e17256a053c95e52b580da386c96c80691c2e148c95a52d987be0f642c08e1b00d24b362578e1c9c37386c96652d780d2019c0c7819916f54b3603392cd0b0201a425792d596ba0f7c68b52d387b62dd2966c06d00ce4b3470d87dd9b3a1f745b652cda59a386c03680670a4601a4968cb6d2596343a967c0c9003e05ba966ce1b00da01a4687806716da3f4c965c14f1a814b265b38d7d07ba3602963c01f002a04aa95cc1d920c94ab61439202a11b0a1c84652a380da3aec94ec06900da053c7125295863e05b261bc25f20b90f0614081d504be204c04b83c10ce6427c88b47e1868a309a2c0d2ad0b0201b403387e1186e14746208c5107ae386c61c4c378b021f8494a8c37253a0f540338e1b18754a762c087e1252a30dc0338c4e986f019c1ed83d71c3630da94ac7e10b0201b40338c3f252a0f8470d8c32a52b1f84033806d18851f8695687e107b20f941f1806d252a14747e0529580da01a47dd8e210a3e4a523f0c5810fc24ab27d2c3e71f4d386e25392a28fc3007c00a905500da01a43f083dd1f4a385c28f92b48fc31f847d68e190a3e053c75747e18a3a148c70d814f1d611d3e2fc82e88b0301b4033874f16da16046ce87dd87ce36822c0c74f258e01b46cf80cd019202ec6d0851d0cae1f8423f858d0b021f723a7d2c7019a02ec3a783dd07be36ac6d7851d08fe4ae494e87dc8e9f019c5b992ad00ce14743a78b70a58f144495652c587ae30da961c5310aa14b0603e907aa57f1b6435252bd9fa63aaa95dc14f1c2d4a7694e8fd31a914ae606680c90b034a64286457d8b02180c2be4f459c02053c74b4f319e62096c7a24c97992e38fc0bd8ca8992f05f40bb8c96a56f17fc2fc84b0a56b053c75552b380da01a48d5d1ab1b914ac60ea928aa55b195c26152998c564a6294dc67d07e94a4e1bb83f49ba71e845b08b3b02f22d7a3d0c7a1168205ec5cb47a182fa05dc59f454b83ea152a3b2c06d00ce30641ed8c208e9f01b40338b7507b62db232bc74f25264ab43a780c90f4202ec0e787652536039406680c900da01ac0348dcf1ba237246de850d0866157c32b91071ba6445a883c011000e441a6e9c28f051a374c3268dc4a55b1d3c06487a10176073c0348067255a4a6c5bd52ad827e1d543a7c0c90f4202ec0e78765255a4a94957813f0e9d4abe036806900ce2e4c1ed8b8aa55b01b403483e707ba38940a78ebaa54b01b40338bc507b62ef281fc2d50fc53c66242903e9c1301a403392a48f43382417b876500ce18ec78c87a125570f741ed8c509c131d5409f806920920bdc7048f19819a032478c52a98c3616c43204f198c4e14323b2c0cd01921d942868f18a54b4a849528b6700d2019c953c14b17094a9603492a100ce2eda951c01f002a04c2950d2a1029e054468552a19a7605346e1529f971e052c5b84f27829a381a78ccf27003e00547e98f190256384278cd29f05ee3c6294fc06d029e3b2475c83df252704fc3aa4f2780d23f4c7938e09029e3a7a7e9c0c901760722793c067183d3c6603680691c5e388c6e783df2535384603480670f732e445e1814b16e51eae60f8e09029a360a3d1c7a31e4a3c642ad8f268f471e8c7e0855d1f851e8e2af85631fa51e860368f728f370cbc81d4765a53e384431390490e9e1d940df8627019a02ec036806900ce1ee409f8b8f171611fc1e192990fb91d963139049253e1d3c70887650f4601b403480670f3604fc94947658c4e412494f874f25224a643d087ab019a02ec034879b08fe04fc2c88e2c8e9f1d940df874ea53f384406480bb0c4e41240e780cd00da01ac0338bb1178a2f045de855f253e1db494c847ea53f189c06480bb2092073c708806700d204fc5bd529d80da01ac034814f02a23414687855f1a2d4a6e3dc81bf0f35384670884bca52f053c0a88d129c23))) (q (q (ReplayFast.packedGroup 6 0x4a761cb91bd0832097494e5271870e49c29d8d2c30afa08642f853afa67a17ac9d6c38927094eae0fa82eca7534d249c753a78a5e16cc2d053a5872e4e8e83385a9206610529d0c6290afa18ec10f85eca73f055c8e15327854e4c9a9c1c2a727054e7630284daa6134c24127535b888a4d6a132c09104c94e6e02880a0a73316a49cbc2a70bd94e5619783568c631614318539383de155a24fc2e90bfe127a31bc6350bee184c31b8fdf0936150c4565391871214ea9c7c403271b11149c5c4510bd54cc69988402a7134d242014d339a66352c0bc8c72a66311149985387892605ac26d5385888a100a9c1c4590be54e06242839709354dfe2748516a6fb0e042268402a6f711442ea537990960e54421537792f20cbc5634a239fb2288a9bac44508fd4dce03b8230a69706f49a553718c3a13c4322536f88121114216536d8372146a598c089166200c29b5c1b910954da6068834ca6cf05bc0688408a6cb163c2c88a90a6c70074598c37b16614d8600e837b26bf12a49aec10b02554d6e0e38524878303741e04b31825612a2594ca971662161c59440cd823a0ba2011c02301994d6630f832f0c854d5e016801d026103360668408a6ab0e24204535388de17aa9a8c12920214d261c49348a6130a4c984532383d64c8a9a7c1a5022205ba9a6c0fd08fd4d2e2728516a6930dec2a7534788a217429a2c52901954d0e298933c899713c42655341837a061299fc4870a5244b616a912c95c71d7c5344add95ba2b8a99ec6290af12b762d88adca67716b42d98a88961b16b42d98b0c95bf16b42d98ade8ebf121c3af5339825238da99bc49b09620f5428a53358c4e45ea874c0eb21d14cce2378dbaa66311442f7532f8b562b82996c3c30ac915560ee8554a6570cb485c5329872a40828d4d1a9151d4c9e22c85eea3ab04a48ea532588de17ca991c1dd0aa14c862fe82e8a63f16c4829531d8a4a4c6e0ce81c6a633067406a531783de0bb298ac5270b4d4c4e09482eca623080c2ab47b3802a1eca987c5910fbd4c360de84610a354c2e0de817ea6130a7c2f6530783c60a6c12a5305817e02f412a802b02d94c0e3138652a603042c09951efa3de194a97fc1b902fd4bf60ce81cca5f70b0c2f95281837a146a3e6c5830f99484e0729280800b0a0c0025073832641ca666c0dd242532ce6668cb28f030e4c3c051fb81d647ea91fc063247d46662209198a55f182c957528388b24a0a95ec03f25794b6e03192da9c370f7c70d47998b5a1e6293ac19524e948a62c29228a2af037c8ab523b852e48ea122c28904891c1e07487068e0b039c38243f988720fe2381c28b0e052e162188b848a1706a428552458352491296cc03d25b141de0d59076a47b038c91e52118546484288ac1af22294be607980a0a2e3068c8b846fd81b21bf2137c29d04dd4bde127829f052617c297ac4050806122c1bd84a8a5e708ac2f852f18ac6441a976d2ed014d4bbe03e807f23a54bb600e804f23d6101a975c457053e0352974c52f0b4d4b860178216a5af07d413246178c2e18ca967c63b0af615e4229914f0436154a963c61d0c814ace3149048a55f0c6c18f9028a54b03bc04f52a38c1615fa944c0f30149449612c9124a20f441c944421183b2084294ec397244d4a562c8858b0b2a2c7a941c3dd1f492a368d48a8d0b562a4a8d4c5b10b5a2a1a83dc5310af141be52c812910b92a2e2c185910b1e2a2a540ca83150229f2811c1d5051a082a023c0ed008d401e4048811072e202a7fdc48b09b53f4e0d481349e4f183c1bf8d518a7200c25c2c375081a0fd23e5c1e320450e760cf80ef038d011602283e10a860e72285c44f09aa142a3b2c1112159195e0d5834c8b9b076c10b45cb8b96034c2e645819ada2d9c1138d5085bf0a0c07585df1ff509c6029809e82bb01f4083819120e1032e16a860080bb158c94140158cae4acc0348067002a0f649514015802a3f4c03480670cae4acc2c080cd019602ec035805d00420b7c5bf8b7b04e22e243b28b8f08f24b1c205841d167a2e3401e817d08720ddc96c866f0d0e1b5c1fa84c5259e2de4082818920f6057414382fb04aa2e023b2c657255d0b7e03483dd07be38b41ef806925c20b7a00ac657256616043e5801507be148c03482df82a2374200ac7cb0a3a148c03480670cae4acc2c08b7b17224b5c00a8f2705be2cf200ac43f00d2019c05d8015258e028494a8b890816107c5bc8373171a04140bb84c907ea41bc0af42df80d2019c32b87cb2566148c28e8b9125ae2dec28885810192007c01e80db02fa2e4c1eb8b8905be095c18f91a9200e05b433784a316f21a1c91b868f095b13245c642df80ce195c034806b16fe4acc2af843f0eca032c05d82df16fa0754958906517060a3c1b382d10bd22e5216fc0670cae01a40358b7f2566157c21f876500ba08945c18281251612b4340907d05be1a640e0835305e51f2e03480670cae1f2c9578b8e8d4319cc35081f884e3032c0348067004201fc03d807d17022cf45bc8271062209323e5d2b30cae01a41ee83df1c59195e959929d07b20f741ef87cb1f5e4acc32b929d25660f7c1ec87cb0a3a2e1294ed2b3253a195e32b84c2a53b1f2c9598067253a14742578c3907ae3142708c48709351f2e952876525661604974814d0f964bac08e8e10a523) (ReplayFast.packedGroup 6 0x24cc9c68409080a00bc016801d06f6081c099933308de2a7c99381f51aa60e545718a74a66704a41f48b25153e4eac993c91b1fb2248a592d38d26661012499cb25275624ca57ac13f11ad0bae2fd8a3123aa126418f85fb05d64c9c57a53338a4a4e3420493b726652bd609483e915ea419c2d485b32756406c1f49383271a10241c4933d12421d7c48c4af5a0360fa49de938d08120e249d38af50b524c842d04af5a67a2bd43af8b04a77b2c243af8af685d7126418f85fb05d64f0c993d38d27790bae094932703ea489c175839505aa25ba9e2c1f524bd4f0e1f48af995f23f6458553bd88de102499993b70a494dee867937aa76f007495253378c0e182c2bc529da71a1012518d349271a1022437d29d15b1105e133841710de16823e7c4af18dd1ece37686d48c6f04a425045fb89320ffc1fe93870bf623a42e28a31275a1f3c31b80890f6628443aec1ef0fe918de044875d0c6d1f3e24c85fb275a28c447485c507fa022499b87cf0c6d4cde47485a919860fa499b53ad82d20d0c26d93a58c0a194a99bd0670e822b4a885c98512fa18c44bf4a318bf6126447485c5270e0ff41ff80891462442c99b872f105e3f8c9d288b6a66f4cdc09491d51c6e26ca9d2d303191a28441a180d508e64e8611285f2a66f04a4981830d09b618242a7838b0941442e47485a907d216842938860946317ec18f8a312216476e40a88a7276620ba885c8e90b520fa4661906715931d044524a318bf60c7c1f4831d14622b2409493ab025238dc4684ac982522a7e71b89a0946323a42d48cc315924c0c184830d09b6120c54f9067146240fc4a84a9f8252419c8858a9e9593419c44148e98caa193c302830d09b5220e09491d50e3738dc4d2463781aa11cc309c2cd0be517ee24c9387063e17ec31b861311121c6c8ec88868e371c6c1fe83ff011228445648a110bd617cc86790950baa10b42988629075600c40ed914f0afd184e31b85fb0c262224441887f07d214ac80593a70b4222042d493a08c2717ec31b888910fe221c30986330b26215a31bc8e90bf6022418f8499270e1ecc1ff8a110c6e2b2620e854f0c12182c3018205232d18de3d98a110be6425431b842c9423155c2a883ab23b523a62fd849907d223a42378a03274a42fc71b89809407048471b897c91d317ec18f83e9063a22bc5088a0d11d2282c0fa90670b524e942f68459054e099c28d817d05d922be4578a02921b07d499b48af915e24340fa87f5274a1164940897a921b2b240de851b08b24eb2457c90d121606f483385a9115d4cde3fa8980a63b1bcc33f45fb893217ec18e931d266d433e86785f2a66f1f6c18e93b71092215499b8842a76f17ec3ed93bd276d4f0620e90d78bd6435c2f953bf837e146a9ded3bd113a20a424282d509361f8c1c5878f11354ef69de93378c3a4cda9ded3b510414ede810883527270e2c9c987f490c321842a75337890a13a499b531d88de14949bc84c1263a17cc26d86050c124ec696e863aa6f303ec2f951e183de1542430c38b204118de1d591e08bf71f6c24c831f0bf618da415c3e9274917ee1f4882b26f220540fa8861217e17ea9bcc46f274920ae84382e905aa20aa31bc7db063e4edc9d8863727624ef40fa831d26f2489a9dec31d100918de40a81f50c6e0e5443053b78fb60c7c9db93b9a77207d49ddc12505d94ee69948806a76f2264456882b276b0cbc85c53b1863a212a9d7c2cd01a94eb61ac82a70be54e96295890f0bd54e8e18e8a38a64f04a471b932711894e5e2378524a70723e4993c3950941442e09482ed05d217f42d3823904ba09643d283552067055c192831a954b183418d4a9d859a442a457d0330a35126618f93a9115e12644058825276621fa43cc6270c9d126618f8499275222bc43c8a03922226049d98ad490f30c741f48a9d141a23a443c8a02953b0fa45528a9d253b419c2d4864f0c4e26149d98914953b330c1f48ad3153a2b62552ccc3154a419c2d48655064a4e5c1aa4aa595a62a944be45858c46161431948af863e126466187db253a21cc40a88af114e0e5c0fa85290a914a761f48cc3253a330c99393a5276a2022993c8a5153a22aa94ed29d274a4edc404529d914a20ac552c6230c692a7e71b88cc953b14bc313864f121f16a42d044998932243c444888326fa0fa49d38881153a21fc9a48403088a11449d84a9d87d2220c9d3888126fa419c2d4857d0412479c42290071049243e9d4831f0932243c4888a9f01220fa456a81f504ce4e0c20b490fa752126418f83e9253a2a9418e83e9274e243c9d181f520ce16a454e8091082e4c9c1334a9da6fa2a749d78aa2a7474df456c8ad3141a4e342018389267a4ee44be490fa6fa0fa44868915121e419c31485a90bd64eb42bc529da3b22a92803c2d505e12a96552891715b621e604881f520ce105c133886f8b524c9a24cc31f0fb61264439881510de4ea4453486f83ea0e5c31bd1ed0a9112669d4831f0fb618dc1f490072746126494e88ad11564e9c95988a4893321bc43c9041104614ac0fa849922370b5488d53a3a6fa0fa49d1929d115a212c45593a7271a22942018629071215e441593b98b524d629d1d37d07d221dc4378879271a419c9d384030b5221c41c4933ca00f0fa44048811200e4e8a9dbc86f276b208c9d9c1f50fe9)) (q (ReplayFast.packedGroup 6 0x141a555c3a7153f0dec2014a8f85c214d4307479987de1e62531c21b0c7528f67bd8f6d08223372501c4830bfe280a518c4f1258d288e08e9316941f15fc2bd8a0d88aa0f2a501c0cd0951132e24484ca93330e9c3c749298c1215ea491c2ab1171245e2988552917306f41ac48a780620b84793472f82420bb22d3c4e9208d165612f82ec82670dec2034127824e163c2ca8a7e824f2c842c98a8e804704cc0938022861f06f428b4127863a04cc093848b09b605a49c38a0f1419049e099831f061e049c1f493a90916136c0ab89171252476a187c4c30266122c26d830d26060c3c093831d063e169c9c3808912461cbc44e88b9114e205442781f51332072c08e84e9037e12a47338e9f075218e48cb4999909e22740e584e9037e351c73385fb0255248e24584db063e055c491892982424bfa491cb07124607d43fa8998922f2aac44e891712452446222938891d30e9c2a748af851e41923a7c5d50be1049e099812709721d3c099802380464e34204802f005a00741c38b308e9f049c099848b09b61d3c441c62712211d3e099848b09b61d3c9b0938e8ebf0b4c174474f8266122c26d8127061e0ff40b4808907d21d3c314860f2016149c2d085a90afa17ac2f6847321f91d3e09981270916136c2d383fd02d21d7c3a793c107d2419c2d4848b07fa02249af84a90bf6013c0248639085a17b423990fd04651d3e1f4874f2782055c9af84a9009e047421684590a2a13a49d1930b11591d7e187860f2722006c9e0935e8e9f2c2c9d38b048e8317042be82950bd9169e24583a70aae17ec9af4127824e1d7c093929d0266169c093874f07d2419c2d48883091a1d04204488387d2419c2d48883083a17aa441c3e9095204744418fd91c6e266a441ce371321206e02780f1013d1d3e2d3812707d228c457b8fd916111d0623585ea8c6b034c06891448b4f0c7431a85a7063e14f440d45a7824e169c203837b070e1d3c09945a7824e169c18f87408b4f04cc31a81270b4e0fa483385a91105169e18f91d907d224a451183e920ce16a429585a7047206f481a8359064a0a9c457874f083a17ba457c60d091a123c9b3831a8c6b049c18f83e9115e23a42d485a10bea18d2474d1c90c9d22be3a083e91462476457c474185d6149454f80d11405049e18e8126882f0dec02b83b2824f049c9d48133082e049c18f83a70f1e0fa44578741116614bc9d385a114c622fa457c3a70f1e28f429788af121e23a2457d3a7148d1d061d3848b09521d0408e84db02ae0fa4985878f161e14bc2d088af14c716a44744a378a6a07f42a84417824e105c099848b074e1d3e254811d0e9e18d2488c30d0ca51d062378525216610b220bd3a9024d07fe29a81ff0aa1049e099831f1fce1d0420b8127103207d43fa8832824f0fa424584db02d2283c0938a2d11de27fc0fa9067278a16a491388e907c2291c486c4e90a29049e1f4848b09b605a4507840b02ae0bec093892703ea122c4884127a0ce46f414591c32616047409384a907164a0491380df03ea480c20cd0c1012d105e3a0852b02660c7c245938709b605a47f383e9141a106443b88a110a620640fa8417244e104c9df44198266122c9c384db02d228343a0831f1fce0fa44868a05145a23bc04881f508320e2c97684a9039604ac0dc8a36921b04cc245938709b605a45068741063e3f9c1f4890d124e2ab40fa809108320e2c97684a9039604ac0db8a378bf63272486c48b09b6055c486474182660c7c245938709b605a47f3815707d222ac4968a630e8211bc29281b1024205fa3a0ca3711562c240de851709d22cac66188e9163e16a43a04a63946e22ac0ab8a0d1566298c5844a0f88de283c2924a638122470a488d22712220bb2507d379038d07b6109853903d9206e31891d91fbe07d43308cc31035245e0488916925347647ef81f51251283650193630805280e060935a922f10640c1891187160474254490d82424c2a457cb1b274e2c3a43fc0e7256117ee245849980b2015425441338bf628c4099849915aa0c7c486891090570cbc1aa44998bf628c418e831f093220ac09985fb20360fa49c68409071222bc99e85a920ce280c43f48afa71a10241c3838907d222bc2d489170c4e2b249814917a0ce2b6c5068ad312fa0cbc92548afa71a2c941f489170bd611bc9d38a0f115e220248bcadb122e2b8453181f50b0e497a2aac555049d21be303857e905717ec518882b02660c7c1f4886f19863f8c8854883a71a2c92415c5fb14622b8c2fd82eb1056220a571c1330bf60fa45718ac51fb22b3a571cae307d23f648ec8ad095c74764563488382662b6c8ec8ad8826717ec51881330bf6220c3139303266a10241c3838915930c2430748838bf604cc661888315923f9c59689b3267e2bfa564cb2323aa229a441c8830bf628c2441c13319860fa444186270c9e16a48338ac90252168471b852f133d220e2fd813309322b8c66183e9164a16a4833888315912c96204837b0046022432a83410686035423990f50bdd24ce1cb839514a11d7e18f89328aab14d42aa453f8a7e1802099c1330bf60c7c51889330ebd2b8e235938a8ebf0fa49dc8899115a1d7c44642eb888a0baa54fc409276e36ea53ac059076904ce2fd8a31026524ce9c68b2505d711bc202413385d60fa42fd831f0252) (q (ReplayFast.packedGroup 6 0x34446848d071a32103c2ee825b120552160a58c62a90737d46f7948184fe0ad2426c89b037e2132a3dc85f0b2222c2273c86710b6139c42c5479a112051c05e938b803201da973c55d250a1aac37a8598a36f46dc1e3800d0022419296dd2db145e06e442a52db837e06dc45150bd86f6354a81cd2db25cd3ca627c84da896b12d464ecfe71209241e21884649203016410344b5896a23ce47e8fdf118d239e31382f3193a12ca25ac4b5097223fa25ac8c7096a18e417b88e7037e4ed448388dda0720c949c58652896b323448388c7096a23f425c88ff21720cd419788dd063a239a25ac63b0c5224044638611090a23cc09f83c30969212607a81c88b132124190880f28f63ca444f9479114242f42c4858f11364b0c44c5479a5660bdc31d889b0c06154444c81f50b063b8a794c63d28f651fc44c82cb06423ca442d85870b26226c95988a09e53203c85e88a105ee51e411b86a31e5151fe16592c30be617b42ab844b0baa4fb4151823128fb013403b547b83de1fd441445898b1242f2a3cd2b305ee3f6c11741f383e642a2a3bc0eb086a417aa3ac059280d32de11c825d196d51ce2b1855d1ee951c60ce816d003e46caa37c3770872019404081910d0a434436f90930ce20fd48638159013144260759108a1cb017c872546d881a0112887c0f900ce06bc887546b810e0a6c06a5469820a06240af546781f214749f4546582a2053c6844e8f9d1e3a2c2578dc0993b0c9464e5463840e08c2a30c0e300e5517e0f78232a8bb05340a88dcea8b70c9ca2b545983de08c2a2bc2d7060551561ec8faea8a704a41745451895e3c1aa27c14d02962f12a22c2d70c010bae1758dba8cbf075432f9022a3f70a148fd540589c6501295ec0dd25790f0603283c0841b0a041064ca5810232928d1c18d23451aa612086a8a4ab18a492a45958b2a0d62a1bd445286d5136091849c825b407c096544b8c4e193c1529302a893080c9615447809201daa22c4b9251a2602a21c62b0b921942a20d36f209d50fe02b83b0a87b13fc292543b81fa42baa1cc1c5286550de7f389b29a3b0b5c68e47d58b861f52a1ac299246950ce19f833d01a950c627c8524a85f020c044842aa85b021404484dea8570a942f654298c0a181c08d542787562c82a12c533074a153aa11c5570aa214cc1d84e3b81b238eaa10c0b927c5507e0a8814b170550761d68b20a837030c28654198ae6183aa0bc5c104a9505602b8130a7ff4ffc52352a788b62432921c23f04c13ca67718cdf04ba3cd25dbd2a1176e4a9c5b34edf874e10b276bc3a5091a12a265bccb71dbe096c76b4ed19e52490c7684f2ba7da17c2769ccb31e56331412f8ed2a80f0224a0348c1865e0cb446054138c0a283aa08c29304a1503e28684dca4cf02f4933540da7da17b2a05c0590a9d455e0209156a8130774129540786f600c2a02c43b1f8d500e27884e915e14f0605e93c0a8030a942ea53f3a7e624da8f2c61f23c94ffe4f8832713714ff61968356a7f7354c26f53eb8912121456253e38be64fac2f653dda7ba4f8a9fcc32d12714fde16b9248a7eb0454307434b817e02f41a553f3966e08fc4f853f19f824aac7e753ef87b60f9c60c50f380a643ca9f6c0bf018217529f5c44b08f14fa62248478a7cf11242f853e58546085a9f0c1bf27c14f8e4e2833512b14f8622d851aa6474c8c12a53dba6b24f6c32153df82a23a524dfc9bf066a252a9eec32f27b70cb44a24ab9952e116c55c53d9821a043c30753d785ae0b544a053d58922100a1fdc4291b760fec80453d3827e251a9e8c0bf017a0d329e7c379079d4f3611a922b045d4f2e2c38b2ea75f0a5c1a651bf9986413c9d78341237d4ebe66185bd209e13f42f88341275d4ef61cb93bca1ef14ac87b53c989e21e6a996c5ab26594f1e0fa8934a78716b49b353c18182143a9dfc32f263d4ef61ca8a54a76f0e5c9db53b98682171432853b7872a292a9d4c47108d203529d1c5df20b93546304848d141d337629b8d508a7314e466e538f874212a29c6c1f5267d4e2e2718516a67f0bb4173811d0bfa4cfc25453838fea26129bcd0c308c54dbe2de8cc30bda44442f55367a4be178c12c933c9c1309fc704536381d61774142905ca6c30e5c1ca8a529ef70fbc2654aaf89e22aba58cd3032616141a586cb0d1ef62c623e6c1f50f994d6e2718644a67f0e2c2a4533d8a56168a2ffc4cd0bfe0b9a999c9611fbe295a6a3c4610bc216a46a38878a64f11849df530ba05e115c981513580da44d224ac02f09294bfe0df91c58a2e138c8e29302a5db0fbc20a52cfa30a0f4a963c3970fa54a7614f824ea4cf034423c52558a624b3a925c115028d476e3158650a3ab16a4192902ea0a30fa482851c9889e10128e1c2ab0bc9465e0df937ea1eb4b0c87a863aa217138c1929302a04f12242729026a1eb016429883b106f2086c2bf50c18b56411e15585e29fbf0b549334f7b8b562c427b6c0c10a19399e9a48d53889e100a6a3c4e30a293376109857e95a707745694c9d89c6194a598c01b005e0ec2592c04d04612c861028556963f020c04480b9018e4952587c3cb0af92c2e2028b09889e114443c4b078a5e16ac2d14af98afe15e410a85d095c7115c8004ae185c20b8c0184adb87de3f6256ad36f08552b4e149824e9593115c3284ab381a6) (ReplayFast.packedGroup 6 0x3c747db85631f99356e6ad8f150ab63c7a6adc55f0aba3ee264acc9502f605dc6534c95992a05f471e4cb9997231a26aacd2902f234fa65ccd4102f234aa648cca302ee32425b2c17b1c712d7e6a48c7102f234c235ec17d02f6390a350c7e903ea1d2234dc03f04be1a8495e469783821a6435e40b7894e02da34ac02b02551a3e01483b2895b107465c424da7b204aa11ec10702bd08ee923824c816f2d7c06d80b70d36052c5b2823b0a3a2a240d883510a222e3c5db823d031a0d6c5c3423d807a036c0e086950d1219c404a840b081e2e342279277098a13543478b788477128c5af80db016e1a6c01e851106a2052c5b281b100f614948ac823b17222e2c5db818f00ca10fc0e086950d261a2433881d10df2024c11e8b79095a1a5c5c08d55170e0a0c1b388b09aab069c18b91908d2f0a2412d8b8706c222c2256c18f1fe60d9c262941f09ea0a0c12d863d170e42dc5c0423d9722055ca349237095908ee0d8852522b2128c5af80db016e1a6c01e851106a22d9403d91f9246e08ec0c481c10d2a1a4c344867128d244a404a80930d2e3424032823d0df134be2648c1e9a1331042648c3c8d2f0fac624843f187908f612b82fb04fa08f434b8bff09922fea34bc24d0056051a11dc0db016e47e45af8b65007a1a6c03d83510a222eb45d38ba9031e01941bb81c10d2e1a5434986712482024c13e82571ace196c0e9823b173a0c741264b6582a22d7e34d8b5f097234545b281b10a4a45745448d089a4736ac1ee8da096cb036c05b869b03622d7c25c8d150a4a45745b24d159fce21925afc51d16be06240c78d1523f234ba5afc0db016e1a6c6918b5f006a0d4428881c1227a1a5a5afc51d16e6128c8ac8b6d095e2d748fc8b5f1ff648dc6b188589a47036c05b8d2323f214746aa8d591aaa0f7c8fc91591a4b349468b4d55a3f245646ad4d23a2b2036c05b869b06a21444691818903821a4c0e88d5f0a3a3fec6cf84b91fe6366c21d8d549abf0d4406d869b0a2202dc691818903821a543448d6d25aa041c0af84c51fe614746af4d6d86a2036c34d8511016e348c0c481c10d2a1a2428e8ffb1fe6357c0af8d678202051a6afcd5f07be2dcc6b1c4c916dd357e6d784c91b4d3556264889523b213d2691d1591a4534560c7818b1a2934966d784af1b413466262816e91b7096c13f82b08d37346406d80b70d36236c25391591a4a47e40be8d551ab7335c5b64d559aaa35665ae84af16e535561ef8d33829e345a692c17902fa348e5af8d2b07be34c268cc51d0d35344614686f891b7128c25c831d0642236c1d38fe711f24e3454148db82fa236c80889c691b7024480888da99ff02f4068847a9973111454f469b81b602dc25c84a71fce1a6a5b2cb6d25a62dc234dc17d036214948ae817901b601ec18e8cff197206a48fc8171098a13540d9869b1a120d9c1ad8b6d16e22dbc5b28b6900ca10cc1bb840f05064a6a684c14f252e0f746874cff82fa33f680889d499af053c6874cd382da32f600c8d10997334ac69683dd16bd322616e83028d371a6c8fc8d2498f706a40b64a89835a4222458d465283e2d92457ccff029e2d7a34dc1b1176d02dea3c81b128fa03e407684a70a4a457407b83510a221a6c11182291a124bcc2be8a89016e22c4457818b1bfa37ec6fc8de30abe0f6c90748af80f631ec6b98d4f1aea356c6b8843303aa157c4574c7b82fa052c0e08dfd1bf2375c6f186970abe427c94248b19bfe052c6bb40b7916231ec0318281016e32e46448da2997305f40a590eb1bc132266d68d590866436a05bc28100c601ec6448441016e436c6ee814b1aad32261408063191205f40a590eb1bb532266aa8d9d086e436a63dcc7b1912357c0a58de699130a1403d80650882436c05b8ece98f737ac0a58d62816f0a1405b48b18afa02cc0c58cb9191247ec2ee86c111621ba463d846707b637a2458c57d1a1e389c0be88b09913062c0588ddd1912344a65cc18b0162378468c8c8982fa421263dc5630bba06cc4584a898afa32f463d828119a632e40c58c851912321c2ee83db0ac62a2263dcc5d029631ea65cccb90866110467e4cd39906052c6344cb9997231c40a58c869973157c39591b725620f6c65c4cbd98fe333c6698cd719aa32f40c5843307b6156c14791b69a43075c12c90808d5b318462d86ad18bd344601683b29a1306c4a3e80f9009a1a6c05f80c10a4a08a407680f7063a17cc8cd94310c8e240c68483fb0765342696185ce920700bc016921c8d3751f407684a70d365214640469ba8fa03e407680f7036214948ae84a3094e344418e832106de030405e80bf06a214446b3834f2862192c32685ef1a1209341fd92770d3636dc481469b80c2062c0a58d2103821a6c35f8d6d1b0247ec6c34d2180f606c40bc8d331a4634b4690843726c5342628881d3209a491c09f807b1a1236de0be8db70312070434d86bf1bea383470385dd29054876172837e9acf51f407c80ed01ee06c425184a71a22359c18e836f018202f405f94369a13344c6878d0919fe34646828433243a06242b19064a86f36ec794834ea6c7096c9b14d6783620c74190836f0a4a138c05f842909be4f0432685ef04a250dc6b3890302fa209c88988229acf052c6b38d7f0b3e361a688c1b1063a0dbc05e80bf02e250c41a749039a26))))) (q (q (q (ReplayFast.packedGroup 6 0xc8418e83008d431fa43d786a1063e1e540328089010601e404380850eee49441938b4d18522e8c5c38bf508720ddc0838243078e1b4432c8041007e489a350c7af0ffa031405c8017004e0b443a482070d420aac5e64005991a00143a6c31d18e900169818c8d209e156406280c30172020c0128017010e009c04281450e9a0c6c18f860d285a071c09582d1040e303c3f080051966324c3864005a606303c3f08089010a0a240028ba916f2065c3ac4005a606303c3f082890112020c0c9875916a6302c89580048eb34c0c60787e100ca030c03c843906ee19fc84883c707b62df458c851d18191d360618025028a15640448079010e02143a6821f044a1d643b58b9d17f62fd43df8bdb1796064c21c81d5051a41923b5c089010602143b58b4d18522e8c5c38be1179e0ddc083828703b200fc81c476b8112021417e8b9b17522de421c837705de1dac3ba85911b451d663c387930b221df23a6c0c3004a05142ac8085181e1f843ac8c07173e2e0c17e813f0e991d662ac8c0f0fc22df43de877d0eb21e742ef832716b614746154b7d8052005c1ed8b5b097214741da8e1a96b7031c06180b9010602140e7847f18562d545d58bc1032605e400247e180ca02e40448079010e02145ce8bfb17ea2fc421c837703260a0c33f9091078e0f6c5fe851d1ff905760ae8c8d0ff202240438bf318361f842cf8c228fc305740448c1b010a2e84646864d1be634bc3ec415d8eb61f840ae833b18e905765ad863d0ab2019406180b9004a021c0428cab02ba2f4c10d821f028a2df432681c717322e745f88c031bd20a146524b9983ae2e645ec8bcd1bd20a2c652c5db19492df665b81d717aa12bc5be4cb7810e2e042578bfe99572f4c10f8c0f8186020c6078b49247a03ac84e8b54981f037406f80db181a42745da47bf818602e40418087168e037c06d8bfd21362eca0aecb5b06ee10e403280c30106009404380850f7e2e745a38c0f0c9a15f4601821b1796087c01f814517e22e04142815c981f021c3df80c3004a2ffc0a284af17011efe5ad84390f7e2f4e2be85bd018a030c05c8017004e0d1418f82d128c51efe03280c50186020c012808704360d1410f814504f62f4c5a48bcd170609743df4bd381062f4c12d825916852f4e0618025028a0bec05c873d0e7238240da813b038e2dea5adc0c5018602e40448083010e2d4c5fd8b5b181e086c5e992b3043e00fc0eb825d068a09ec60582fb0e7a33340db81c7177d303e043808917f602145d4855900f22f9c2be828703b219348b58c4896b702240418b530186037c6558c4706c642723f0c75b0fd21fe429587e10b5216f43fe85910b421fe43f0864d1be61f642ac808308720ddc1e386d10daa19c48348b5b211a0fbc65b84c916ae2fac10d821f17aa4af46074cb7810602145cd8b3f0436087c5cc92bd173d2d6e0448087010a2e745ff84c925891f8604180870afa086c10f827b0e921f845ad859f18272d1c5e5825f17e12d6e5ad8c1304be2f623f0c0890106021c5a98cb717f51d6e3ad87e1010a2e9c0438bf9018a02e4684914720aa19342de8c270ffa0bf43ca831d063e1ebc1688749055630228a3cd09228e50b496ac0c70186143a956c2fd184d451e06280c30c1a41548a38085174e021c5fc8c2706364ab2684c085174e022468452c589ba1f62956c2fd0f2941560438bf9011230f4622859f0ff11f86314863b256641542ac8085174e021c5fc80c50186005c0138be503b242343529093255a2f441038257063e09143f052ad810e2fe40ec8085174e020c5a880c501860974956824505f61f8282ac0c3004a05145c5808717f2020c10f821b181209ec5e882590f7f04fc39c475b818602e40148025002e4b143df92d50eb64bc417b8145171641545de81cf24c20eca82ac025002e052c82a8b6ca5e3030c01292f3018600942c1814525e21dd23adc08316a2022461e8c33082210ac3ad52f3828a4bc43b5475b818600940a2875b25e304fc5c547bf8fd2161c3df4d0989ba34243ec52d5991a031c06280270baa085c969cc450aba2f92962c0c3004a05145c5813f0edd4a6e0438bf9011230f4622859f0ff24d0c3f65255805e00b41725237874e4b148ef4c7b89be31ec26c476988520fa43b4411f85b6047c174521d81ea48aa907c4d5200147c62fe82e6a29b107c079844508f516262c488a2a27b0754894c281222d43ae2118e54a1bb0774a3a50db80520f4a85bc40f2425423e0928886a10317142f64fd39bfa17aa7e6c5c128753ede2e085ec9ecf50b42834f1f8bd632442f644d196124e221c3c38709a2102278ec4df1fa6136278ac5a91ecd3b3e00d914c814f013c0534e3d840615426ffd25510f137f622b94349bf7162c9964dcf832206240ca8dce9bd7017c6f54df985b20ba26f5c06100ca2e2a6f4c19103122dea6f0c0e30bbe52020e0c5130381324643c9111205d2d9602891f08a5b37845b28c90871f097c00880090d4a19c433192bd03f214b41c78544821f042c08784da9bcf11bc2124de3810e0a7ca1d4de182fa32426eecf630abe3bf26edc28d041d36de2af91b69b47157c14690dc9b3f423c84649c3947e270c19a89529b0f11049784d7781b201ca6bac5cb0b9e115c3294d71853e09526b6c44707a1359ea1986529ac7163c3e94d5f9ab6) (ReplayFast.packedGroup 6 0x1405c80c5048601e43ac8161004e085c0618083004a005c042834d0d66089409581c70e1a1e9c39687a1036e2d82386c083010e02143af87470abe2fe45e8870d16d91d1e0418087010a2f6c5e48b630e1b09743d0870c8d67001403c8161018a009c10b8c8d0fe62f7c2af8c188487001403c8161018e031406183211c7a0b0c30185cf063e0d1432882450fd21e9a0b0c22704560a9c3ac85510c16180c0b0863b018a030c1a28027042e1ddc3d787950fe60c9c6ee4161818a030c043808506360c941a68c8d06aa1eba03cc6db00f1023e7988cd8811b325c65c4079800a1e1c04781610ea2023419d824305f6031401382170186022403c8025010e02140a28c0f0e8e1d143ad86b31812302c5f88b9f17ba2e0c21c828703b2064483246b39bd6001429e808900f2021c04282a904b60aac3598b9d17f62e042cb819108724c723adc089010601e40438085168e2d4c5a88b3f16922d1459e81d908720644945474781061d6c3a3875f96a2157c5a2475b9812157c5ee47479bd6031c062808900f2021c04286b30ab6157c5ed8be717362dfc5f7825b04fe10e40c885cf0bae4172359cdeb0112021c0428c3d17f22e9c5f28b8b050e076412d8191020e1d1c8638e090d660fc483c81628ea30314061877c848703140138161042e023c046833b0ea20b5411881ef05cd0236046808e82c3023c00280c50186058438487870f2645143ba833b0f5e1cf4646821b04851c2606280c3251e18ac8a24161800a14c40478325018a030c1a8834d0c5615e42bf85bd0f0e05841118c8d0ffa48843a44161800a023c06280c306a20d34298862b0af216f43c387e102c1090e04180870483304c1208b4304b22d22120c25b04ba2f320b0c083010e1ddc3fe874905562fc45a4825d0fe9023e0028089010601e404380850eb21b6c0b087090eee1fe43d7875d0eb649443ca87e7064e2e8c5fa8b4d1852301c5c38241047e090c06e843906ee0644083946f0d0241c41f79079011e057a3adc083010e0c7c3ad87492586086c5f98b4b04b630123aec0050f5e1ddc0628087004e02143f982170e4e1e5418d860b0eba1542393c7e7064e157c5f04161800a1b6c3ac80c7018a009c39387e1042e1e9c1229303205e173c2f9875f0ef61f9c2af816117c11d7e28e80c70186021c042831b0c1a3d9a393c0050db61efc3f787e12606138c8178759018e03142e785f308b214743af85150e4d1d7e28e845922e2020c04287a12502021c04287830ebe0c6a3f7c0050db6031c06287e10baa09142f687e8848b031406385d5004e085c12292d28fd3031406385d50fde1fdc3b787ed0b5a0cbc61847bf800a1b6c17d87bf0fce1f84007c00f048a1fb23f3c087010a2fe49568ba6848b157c12247e18a6218a42bf8a6325851efe8179303191a189c17d80c7018a02e4012802705ca1efc10d928f0b9e17cc28e87e10a9a50bc23c47e18c1e153c25184bc8f7f031401387bd84624b0c10b47b1845215423c9c21d25851e1e041808724c5001636d80048efb0d141908775818a030c18083448ed7181c951475b8afa021c042831b255e21ba36ecc5b0a86319a36dc0b9002e01da35ac2c304f50586043808517b60bf45cd4005800a1d6c0b082450abe1f9c3b787ed0d6a0c7c9d987448d6b0314061834f001d1a8606280c70ba9091606280c70baa0314013821701122f9c043824482c3031401382170112021c0b086a117ce09161228bef0ab61fb2350c0c3004a157c3b781450112021c3f6813f240e2e020b0c1610abe1f9c2af876f018a009c10b80c30112009404381450d4204fc5c08b8d08720ddc6cf83c68d430f5c1ed85910fde1fb409f8b8f244e17a4a2c4161804a030c0628027042e05840a28b7e82c30314013821701122f9c21c8083168a02145cd808717b6019406380c300f2041c0c884af17d619345f0828905fa058428384c502c641e434080dd01be2f748d08be882c3147428f8be91762037c0bc9072801f49440628027042e031c04385d5001e0584122855f0ede1fdc19a878a848b2f6c2cf8bee82c32fd42cf8c30801f03140138217011230a45c68be71ab60bbc3b74005800a003c046c0c501864512007c0050eb60194044808300f200a400b8087010a1a8492887750ed636e43c38b79167a2e045c88b8d099210fc1bb800f07ea102c20883b31711003e14484c905fa1b7436d86df0d6a41e4342927502c2023400782448ed749443ba80c701864b5468f877d0f261434043808917f6020c5a38029002e0ed428e876b17ed1e4e96a8d1f0112020c0148017010a0bf459f8ba90e9a0ed428e8ba50ed7109c70d876a8efb4b5406380c30a1a347c0448029002e021c04283b509be14743068e1b06361df23c3d2510eea15640418025010e02142578b57175a2ffc17e82890f0e1b4484986892406482c5ea817b21be2dca3c3c08918920ddc21c8085175a020c5ab8065018602e40148017078e0f5c61c83b3076a102c25c84a716e61d6401e81cf25822f0a3bac775170e12bc6164775811230a40418b4d0052005c3a684b9076a147470d8c25084e1dae20887b08e9b031ca0d46a18d42001440087770e9a1ebc197877724a204fc5c346a1800a20043bb815d0eb21eba0aec32f182900162ac875b02ba413c00287e90ff21ff42c886a10eb3)) (q (ReplayFast.packedGroup 6 0x2e743e746f5a26231cc5f88c6718e231742ae921d18b61b745f5928507c21aac63686f50a46165c31784c297e331c42ed8b8097d7316c36e92e697d30f945f3c3d306f2319a5eec6eb003a28325edc0050abe1574634913718e52e6e2ee90e8918301fc2ba8c6900ca31c406b80c1017a02fc05c88c1167603e407a8bad18da316463084330bbe09fc12c8b9b20b923060eb81ef0aea31a4638855901ae030401c83df00e634f433286670cd631ac46086630d7e318413f825903f20acc36e85df06f631b420e8402918303fc63688c1086610dc634857518e5230607d8c5901ae02f403f88c1051631cc2b6857317a62f660a78c5497a7051408993f49183017c0a786f918aa0624460436186c244525e8c14f0d812f3e25786c0979b10d48714bcb98c6086c62d4bc98eca316a5d6c06701ee03525d4c18d05061be25d1c07f051219fa055c0ab016610cc2188435086e31a46358c6f18e602241dc8dfd0df631825cfc281050e31848818c5e86ff0dfc9024b9d81ea43125cdc1870316062462a91f718ad2e661ed8c70971f0f1c5c6c55f18e12e1e0cc8195118231525c1c0e500e516662cc83c6970331845bec22b18c52de607585df08cd2d6e2af911696af13ac6384b4d853e1144201802f1693095418f824e968f096415947b38ab6319c36e83d7240216663d98598870f113c1c34b45a01631a25a1c07f257116d662f91f518ad0d36075828f07ba361a0c9c00518e102a6054855d211a1aac362834d0b3e31ac0c9901a869b0c942ed855d000a0a048b085b5086e110c31e8c6d18de06bc5a1800703b2317c14e910f167601cc33586bf21460d325a1c5db0aba0a0488b86ab0dea41142cd42518aba278403f807d0016317c62b9015062e0a7412b825093c30a0483292b103b2316c137c26f18bd1e2e2ae83070f15064e0c3819308b22cfc90f8c590312063c4f04b3f889a01b42ae920918be0764846901520ea09643328c5b26fa107463391a716761d961148c62832731b42758c692036064c3b28c648327066c0c989e198de135462b4765830e1d9462b8191211231523b2c4d518de06643b28c54860f000c00583068df7068c229806d18e200144f086fb01a92cf604084310cf51bee63880f5167615d462e855903462cf463286fb18aa45741778c671bb641ac8d34b3d88a6285e326906093c315d462e82810ab20a7c2e08c5f00fe07648328fff18da270e21889c1a01631aa37dc14524de044c2b546c1828a3152275c6c123f6156c1ed82850bba03ac219806509d60f1c36a90910dda1bbc37285990b3646642dd8467239a19fc19984ed208913ae00685dd050a03ac2ad83db086601944e086e50df619fc23385bb09d6187419986449383004400485dd050a03ac36082b304ae156c1ed8669213e01cc88b8b3b18ba087462d82590f96317a360c55b07b60a142ee80eb08661aec35b86c121221bdc37492010b764424233837106ee13a42058c6b1aa631ba483cc61050a03ac1ee8d8718ba241c4a7c21b18c5241e6308c710ab60f742ee80eb18b600e4039866b0dda3f9c2cd48e3886611046368c732006193492b8473233523660c39088918347e462b469786a6063434b48af81aa1f549f3917a8a5b14b4647486f938627ac19389ae9003270c197832d12851ff646c88c111ae0c9c47147f78b9a08da3f9d3dd27fd1fbe4a7833513811fb63f6825d04b231fa3f6cc7904b6375a3f4c121024a202a3f3c57508aa1efe15192e107a51ede7a28c168f4f488c6cb47a18f4236942088c6c8f43104c2068c6a8f3b039493f87928f2b13f48bd4793881a241a3c5c28f0cf51e1e0d3811a8f070dec1da45b9851616e23bec12511011dee1ef815c8edf06dc754475f865a0cbc4a0475d8a3a03f41b481a3039d1d6e08b816c8ea303e4a234747865e4fe23a2c98713c20c9c50b473d837e145a39dc0f728f91ce61ee83d518751cb662683df1f75091629885bd0c5609142bc472788be146a388c1b705f234ea35ac1ef0d6900167f380048e1b139428a4709818e030c0448085281d1ace1f383e51b2d167612e825b1a9d0c0616185ec800b0014122c0c700520f2a121c1591c99057601a859d1aee1bd43364005800a05740378759002e009409580c3028a02e417c81c7176d05763ac815d018600940a280b9002e021409581c700de090c0a681511b65090e4578d1a82c30f7c7d2415d8eb2030c05c81c7018e031406180b902c21c7c7198d1f00f202240a6815128ba372c6e484c902b9058600b802502560224041808504860234893816107be1e740628083004e06dc62c80d9006a34f42ac855f042e34d2121ce370e210586061802505ee0514950415d87be1eda03cc0c70186347c25c8506801f157c6224005800a01e4007815d044e4b0a0aec5311c7a058418e815d2586086438441618a62058471e830082c314c406280c3068a38f40aec0c501720b44961904f044a1f843bb87af02ba2002007c079000a03140418087004e085c0b082430eb21c343ba800f0d660894122875f0e5a1d1412e87390e761c9c39e474597a2157c5e4472d97f2157c5ed42458eea021c3c5876f0f4e1fb43a2823f064e2fd2007c2430e1a1dd4002807902c2031c06285d5048a003c94d470d800a01e43ac8161010e0214386875d0636181c30593b08e1b) (q (ReplayFast.packedGroup 6 0xf1e17d8254816b31b490f80f9016331640a78b3a815b02b40588c73050a2ff2058c0ad04fa00ac10b80b108aa31a42288c6b06ee115c637844b18da02b405a8101005a006400f80250ab231c41ed83c70da21a2436482fb15c249d408a811918ad1b2605885c704fa00ac064825518be0a241a78c64816302b413e801f004a00ac06480d50162095462f827f18c21b244608bca8d930b342e740b1804a09f400f80ad005a00640158ae101620b1610b81158ada5062058c02d004a007c00c8ae1015a09f401580c9022a124c08c8c55042e15d463480af095e450463740af863e1f2c18d40ad98ba0a341438c6518be0c2c62e828118c20324012827d015a0a34632801f01aa0a1c62f802b204a0b141a240ad98ba0a34632827d019202b41a7828f18e61144635845518d20ddc22b8c6f003e1b24636828718be0a3463280b502020bec18b8c5724ea1a2c8488b99171d02b61478c7308a231ac22a8c6906ee115c637801f0d9231b41438c5f050231841468c65016a02c405780ad04fa0404015863d049e095413482fb062e316c62b81d5099249d434586910cb61bc401c84f51676144c3c546c9851e31cc064844b173d1b1e0c78bcc89db157414791170d561ba436284ec804300ac06486c10ab200841098c5c80431b1c013802101921b2403f808118be31ac149844d0dff2eb406a8b3b0deb03ec60146c9851e10dc3e181d320c91b1e01380210332062c0cb8c6f18b23194229923a8d3f15642ba86ff18d101161408bdd18b2039c22a818b00c61a7c2ac83d30772457c1b8837918d631bc633924124461b1c0228c708d3f0a0407381d5222e1a94834869f0d9231bc21a92730dbb02044e046c988aa402c8ae83cb18d6319c1b8946d18e11a0614c90ae85bf317c03f825920b9032636482df019231b43408c6901a20f8c59f42df819231b416f843118d61a045a242df85be1b2659d868118d2034405e83cb0cf7007403b42df8dea316416f807d18ae06945ec42df819231b43e186dd05be31740c386c90cf51bd60648c6d0f861b7416f8c5d030e1bd40ce81a11676315c632807d051a19ea3e1c0e501d2304a3c5cbdd18b11b762ac868118d203441e846c9851a1f0c632468185be317436e8c550356319414680c918da067c62c80e90f162cec1ee8433220e158c63980c918da1b7462a819f18b203a421981a518ae01f40c382df18ba018c0d58c65051a1be437081ad18de144c3c58b3b07ba118c2058bcd0bae1a0436480d1019e15642e9863d09ea13142648c6b21ca49dc01d8c668f171b74a3c8c548dbb0324636843305be317403181870dba316407484af18de06bc0d48c6518ae0a34177807d0cfe427c0a78b3b05be317405e922b0f151b760d187ce81931b7463080c916fa2cea36ec0bd05be31741408c7101922cec0678ff500ee48ac36e801b003a00cc62d81d5180a445c352866303f2095c12c824f18bd30162ac855f1fee31a23c5d02318b50326638878b01c231640718c6101a202f40648c730a462fd62f4847e8f171e2c16f8c5d030e2fd4634855f07be46dc1468c0f18c92fd616f8c5d0f16061c8058c6b0102032463987c318ca2fd462a8a0d005a051a5fac28d05de41f42ac923097b7491c12a478b8f1631bc21f8c69087627023c5c1ad03462f6a16fc18705be31645ee819d0346068459d8c5718de3194064807d18e6318c10f821b18e2318462d80e3050600e462483e70f150b7e6028187029e03240708c5518e6318c0d581a5035a086c10f8c6518ae31bc6388c5b18c20a0c03e803917ea0b7c624cc6d189231a41ef843f21c931262ba8d6c85bf017c1f3843505bd2fd60a78c5518c6087c63081ab18ca0a0c63881ad18de038406880bd0a22144c6368c4917ea1c12624c05f030e1aec35b86692482469c6358c67083a499a61dc0e701c6304e62c8bdd1675303e0d581af0f9e315215ac2850569302e8a78c6897ff0f9c072878b886a4392064cc0d18e2061c06880bd01923174147855d0f1631540a78c59033a068c0d08c5718de319403e863f05de083c83e86ab01ca1b1463685bb0a462fd62eb847e8f170a3c0c3819f18b20384605878a8193017c037818717fe03243e18c5518ca06940cf8c5718b201f407086f918c61adc5fa4c0d888210f44e08c6898170f7c1f283e718d2319c8ac8c6c97ff2ffc0d08c59029e30165ce8b3a97ff2e7459d8bff00fa315c0ce8c03829e31625ffcb3b18ca0a440c3814f18c6316410f821b034631846388c5b18de038c2ed8039088618fc93990e50dde0f7c1f283e70b7631a46338c6d0ab214225fecc6117f7087c6314bf5843e31841a982b58bb60ad23e1c1a117e9032606880bd01922cec145829118be31943e18bf583562f6e5ec8c58967f453c63340a980da001406a920904fa0a8414b8c5f18ba318403f81d917b6445c071928b0d5602a436283e722c231b42cf8b3f18d513b6147842f08a6111c22685bb18de31b463583e701ca2cf4276846697e703948724bf181f644725f5c2a308aa173a3d9cc6706e61eca5abc22116ae31825eec6f5173b088c63146f58dea2e745ee8c68973b2e74637913118ce1bd462e8c71000a03d4033855f07ae0dcc21f83c70daa424483486e5211a317c14f8beb18aa067c88e943b08a231b46358b7d18c203ac2ef879297d7) (ReplayFast.packedGroup 6 0x31b407c80c904a2111c06a8c3b054e2f7462c801f05460a7c1528c5d18be31941a9876518b61ab469086a907f30bbc3604251808a31b407c8c71000a2f7462c8067019231a412883f918e6112c06a82a3053e0a9462e8c5f18ca423484f86bb224a2f221fccc69008a31b463885db0eca3fd43d9425181f231c400280670192157c2ad8c5d18e60a8c8574045973a007c06486c1050230ec6388bdd18b2062c0228c6908660f6c6db404597ba31640c5828100c631c42ef8c3b0dba270c34186bf0e0a31946318251045231cc0228c5a869b0e0c254433998e6115c3818c6e83c731842ef8c3b08aa11346398c6b042e076c0f18c5b2432317a19bc3e700be0204142842f17364394911803306f2078202ed15d167e319c1dc803b18d631c45fd8c610bbe1e72008d0750d9e0174008920085fb2cec15ac0e118b230ec63087c318da0324631829386da4272108c34918ad083e064806b28d6317c33586bf0cca1bdc02f800501aa43f415182a118c231cc6328c3b0bb610f48da82b5066616e208cc19711b23152056c0ff0d01007e01685bb18d20bf462b801f085e10fc21c833918dd007e08c8c5d0f1631bc2dd8c690192007c3e18c3b0af231b463080d30a3a1bbc14c82930a0e31cc62f856304224afc1fc401f8b7631a42bb8c55023231743c58c6f05fa315c00f8025015a062c0cb8c5918ca2f7428f86ff167631cc10791ad18da0d34630923506ca49ea107c51f017e034c830833d25f902b632e811918ba083c63285bb18d22e3408c8c5d05fa315c2bb8c5500c202b40158b4320ca317c0ea83171e7247d462d922f04ae0d4482f8c60841f16ec634857718aa046462e82ef041e1a146398337171a02b408c907d18b91a1608c8c5d0b7631a4056856320fa19763c58c6f05fa315c016808118d60b1622782c4841f1e2c63782fd18ae00b4069820f01020ce663582c589aa1022107c11918ba15dc62a8061015a19fc84f820f18e60a7c8828c5e841f16ec63480ad0ac6083a08cc78b18de046414d8c5f054631cc03f80ad052a318461d857718aa01841508c65032e1a1436f83f90d061b0c06980c9058a31641a981970a1e18f409f833887f30bf462b85bb18d2131426a83f918d50b1608c829b18be01fc056829518c230ec2bb8c5500c20a8463281970d0a1b7c1518c7301a61e2c63782fd18ae16ec634851f0d12400463584c507f1046617e8c570232045c01582c50cba238c59d85bb18d22fec48342c5858a31ca471c5bb16ae31a237fc457142d1a26227920e8cbb1e2c637857718aa007c01280c918da11245e54579803e009406480d70f8603542248c6c866f0bf462b802d005601fc0408c5f066e31aa1e3c4af18d10cde228825502d6102217ec5bb18d215dc62a87cf066e319401286ff003e0f1c2bc857702ae50a42dd8c6905fa10e463588e30afd0bf632e8c73066e319432680250dfe318417e801f019230ec5cf80d50aee31540c8807d00c202b408090d10d120d3c17d8163098a4f0219bc6ff18c215e462e857718aa0bbc19b46ff8cba31cc2bb8c55003e009406482990dfe2e7e32e8c730aee31542dd8b9f18d10f1e32e8c730aee31542dd8c69078e2e7e22b87ce8f1716ec63487038aee12bc62a43c78b7631a42bb8c55019219746398c6105fa0f1c2bc8c5d05de31943e78025003e49e406a43c798c20cdc632865d18e615dc62a85bb18d2007c01284af18de49e4801433785fa30ec015870317fa0cdc1e38c5e8e0716ec634857718aa007c01280c917990bf661d865d18e615e462e857718aa06442dd8c69015a040401680d3054a0a7c6328c5f05de0bf43c58bfd02c610e4262840918d519762bc8c5d0aee31540c885bb18d202b42b184410cba1c0c6308c3b181e0bbc5cf8c648e07197406985bb18d215e462e857718aa064408080c905260a5c62f8c6505fa0bbc2578703181e31bc35287c30d1231b496f81628cbb19742bb8c55027e303e2dd8c69088215dc62a8191015a01f42bc8c5d0ac641f232ec5bb18d215dc62a801f004a032406b87c301aa31b422487ce8af300ac2bc865d18763184602c295042d19762bc8c050aee31540c8807d0b7631a40568c0f18e6318c1118c711676156c32e4c13889214742834c0f8af200ac9f24c058b7631a4015844127ca31ca364c64d278115e62bc8c70866f16ec634857718aa01f40c880ad095e31bc03086830d86468c364833697fb16ec634857718aa01f40c880ad095e31bc03086830d860bf489991a30d930d448098c588af3055c2dd8c690aee315400f8025019215e415186c9179b10bc2198bcb816a0352364c5770b76055c2bc82a30d9215642bb8c55032201f42dd8c69015a318c111865d167515e6a1493370af2182408d4b9f852e0a746308c5f18762d0a5cecb9d18b92e66632920918bd1bbe2bb8c55003e0094064911101fe319487e82ef18b916ee01683cf22ce114c637857718aa10bc0cc844718da1f0c056844d18d6020403086850dd21a0c377845518e6030400c855900ee2cec63883e70bb2119c27485ba971f5184003820a815302a46394b7d860e41f259fc3e718e127065fd8c5c9183034c10b478b8d16427c0ec86f185de082a054c0a918e11b46635855907711b2600f80250192035c3e180d5089631b22bbc0c9211115be2b785770c1d)))) (q (q (ReplayFast.packedGroup 6 0x4406b80030df219940068c67001600cc01c8c5b03b6004405f80bb0172011459d801f042e1564018940706f231ac63490a118e1002e2bb8c5518ca065c0228b3b00be004406b80030df2199400f80c917a23164036921e800731942bb8c55002202ec00f807f0102002c62f8c6b0006316c0ee947518ce003433290750de2253c62e400d8022011459d801f0192056c90f802080070a9c02281ef046200440548c59243e03f40228b3b00fe317c0068003054e035c7ed855918e2177c1f380730cca19ac36786ed0d3e166c2f88fe30ee502a60228b3b0aee2f62036c0451676004406b8b3f00e501ae2bb8c55016a00460628c69002201ac2298b8718dd01ae0628c69008a2cec008857718aa065c63280b30192064462b808500da066463790030151004608c8c6d01660314634801100d631741408045167630ec0c98c6700760f8c872830701021b420c9c0c518d20de40628c69079602cc0628c69002201ac62e8c3b089a31ac04083cf0ab2083c4f08c6482b700ec1f18b82823302cc0628c6900da00440358c5d0502011459d8c3b00be0324223815b18e2001406a829f18be01fc08c867f168619a42ac91a70a12319a08cc15b018a31a40368447019231c400280d5054a0464632415b818a31a410a819318d631cc0628c69088e0324036824703c6482462f859f00d631740ec80b300220a0400f908d0d4a1aac84986d90d8a09242db82fb0bae11ec20583f7098a056c1084247832631ac04080c518d2111c059806d002201ac62e8281187603241238b43041e2e62123c0c518d208562ac8d6c841f02cc008806b18ba0a0461d801f01920fe483e41e398ca111c064819b031a31bc62c915f1ffe1484827850c832703145a240b38aee315421780c518d201b40228b3b0192303463980b318de10d421d8c6d18d641fc1dc814f0b82447c62c40b3981a31cc2bb8c550166031463480111876011405886fb2461031600f80c9032602cc0a280c48277007c064813b0d81064e0228b3b002230ec0358c5d05022e342bc8c70827b007c064813d0d810316008806b18ba0a040228b3b1876315463181930ab231c42bc843f18de02c4062875d18d9064e62a801100d631741408c3b032631cc2b184410e5604fc83e419398aa0314636801100d63174140804516760324638844b0abe0f7c39590a111e231ac63780b10a42064c62f908d20ea19948d38c67083a11e20c9c7bb1bc50316008806b18ba0a040228b3b18760f742198b8d220d01ae00882a7008a2cec0c982a318e60314636806b03c3241c634406b83260a8c6398011018a31b41508c650536317c13e8c3b008a2cec63883e703c2085462d83b900d5078603f805f007209640eb80730cca19ac85286bf048e431c12882b1065616bc37c40c583260a6c62f82a318e6004461d8045167631c42ed894f18b64264128859f0d7631ac33484ad234e319a035c1db0022011459d81930536317c1518c7304fa034c062806b003e31ac2cf820f234e319c02c803106f231a41ef855b042a2a1a0c9c06b01920784636907f18d6064c0f18c6883270784636806b0192111c0c941e383c231b403580c903c631bc2248193832603520f1c1e118da01ac6388011008a2cec064800501aa112c639855b050a2e1c85041e180d6004415380c918e2001406a81e103c631a4275833883c3011459d8c71002230ec00f80c9051e31a42ba8453089a31cc6378c6b042605140f08336851f1564217804516760f9c00885df187603242758c7308ae11446378c6b21da1b5484886bf0dca2de4383851118b2073c1a88de1056e317c12b87ca84a309fc5a341e183323152008c01118c101a620e847a80cf0f745c14011802231c2010cbd118b100464e08011000a03242ae855f18e631a414c91348023011459d802100d201ac0368c55056a317463483df00ce1db41778c6518c6089462d803900e6199400881e118e5019e631802100ce01b4035857d18d201a462a81e186c21f3a033c045167601ac62e806d18d20ad400f80c918ca0a342bc843317a2318c636829318b100860338c73000a011459d80c909da008462e857d051e094488080d518be0bf414b807f211a319484f81e10aee31540cb82ef181a2df20f0c04516760f94633915d181a48fc637402189da019c6398005008a2cec06490fd004231a410c8c5b056a16e2010c42f052a001400f80c90e020f24636865d006600840f0465d808a2cec14a800501921c0463683e70bb21f0c5c1866b0cda1bb4374859b08ce18bc2ddc511098513b627689c08b73011459d8039003e032469e8c6b089e2f3c63744ed80ce31cc0228b3b01920a3c128910118be0bf484690750cca13b463484410af113b60228b3b17d2011459d807300762f9a128c28f000a011459d80c901a610bc128857918d21c04229844d18da31bc63585d907ce2cf427681950336076462b8c6518be0c5c91781d518b515e61ef910684a3011417e4067800a011459d80c9015a0a6463680d50f8610bc22a845108ae31a46358c6f21da020436a909120d234f401c8c5b0432317491f908d04de3192022cb810eca31c42bc8c73000a019c0228c6d01f20324128844701aa316c5ce8c710bb609f461d8bdd18b215740ea9117202a427c12c86bb18be1c1414e8c648af331c40028067008a) (ReplayFast.packedGroup 6 0x241c41a8840881b10342d04b7d804646ea5abc1f521512d1e4628577100d16762ce8002968b19446fe86528cff01fc13f867e8cb303fc23f45f78cb217da5a1c0e101b232a259fc46f167b17cc21480f1165d2cee303860b0af52cbe214827108492cb62928b27818203440e34b1d863e20fc190885310662a8619390309517138c7f84a8785864c92501c38b1405236646c8852950307bc8544a6f824a349a531d2bd21061b4a4ebc74713ad28a6225847e8d7b1af4658817719351a3e00b868e91bb06fc46e4a1782b242d22d7c2030586155c2f681ff0be61c042d74a1183420a4a4f0c08304f5270e023827a911304940908888938306dc442494f803a2b52483c835221908060fd8201006120d641a8855066a207a471c121211d236e08d8cdc91b306fc4504835865a0c9c41a48499a92513c6e84845908a3a342ed8ec6908b177c2ec8e928fef1d6c816816c8fdb06dc9fe47cf872a18da3e1c1bd24a50a2614682891df11eee982827a8d5b1ab451481b711391ece9eb82e88f3b210c0df885a8f17495c26c477d8c0e18345ed4773822642b2258c48909e212c23b6d40316051a0e07e86828de30a34378473987b61ce23b2c0dd11b51d7621b91088df7182437d46f78dee413a395c439252516de07f85b68e0715d45f5401f81fe007a0d2c0351aed05d60d281748e0303cc87546ff81ba47fa37dc49128251bde94c936e8deb140c9d6434d86f20d32377ca6f09d22992376d00b22b210a236fc7f704691b7602a903c8dab0a045ad4069888a01a2368c0dd186d1b3e06e91fd01251b160cd863f19151b0e301860b04151b0666182b7209d1ab60dc81bf109d1aae25e83a726211aa6280917a8d3f18a4961821b251d1a5e19a90b88d2314c48ef46898c5214c49618a63141d1a160d0835f038d1a0e22580448d0303c41fd467581360fea1fcc0e707f119ae27c88788cbf04a40bf465d875e0ed402984288cb3196459785b3166919662d685b1165917de5998b390b562cda2dccea31c1a053c61145b788962fd21c7c1d500c600fc03d86a5071e19c432c811f0d4d16d604882668b5f09ec18f8d708b373f4c2f94307894e0c1a2c9c07f214d0bf617e87ed18f9163692a918485eb04fc17a4579837215de09f8152825b015c253812c8a4339b46f2814f17bd13b6150821689d708642f6449d8c3218ca220d1f10a8d10be2b98115209a0b921fcc6970e090fde9b08a5f07262a821e4c64d08ae50021e3c121024a21121c4c1030a7640ac00d812a86c34acc15b857c867318ac27e85c70c9d04662278118866f05b40b981a909b10c1e02b935707690bf604587ed1baa097c6f642dfa30a0f2a15bc2a122dd0ad605f9174856300ac0178b3114220ed214fc1210ef90a6e07780a4852b18ac3294293a276194a147ce5f193e09747354287939a06fc4dd427d864e0cd4500426f8876485a128c0b901860732124c10b02dd091e65884111d65085602792f88423042c0ce816e841f03bc02780a082a704840a9420ba30a0f3a0f1d40316350036006929503c6164c2c68b1c83c74a54593853d252a4f2a0f0c04101b605e4906815e83b706bc82741d38712101a0c9c2bd210106461d484a8827b06dc1ab413b8bee127208cc37b0811040e016801d02550326092812111090316044844f246500860108cd51976096466540bb824222ea05ace071b02053460e40b389d22bb2058c19d109102ae03d827f04b64172054c287168501c607f8ffc80db06bc286406b8856019e079809e80bb10d40cd86f8808b0a9491c403982060bbc32f4009886a037c20784c902be1a4483c86df0cea0fd4004809480430084797825d1dc1008612f825b1db1007e14c85e905a100460749178801b2a049148a8b1529002e1ef8d9c800f12bc6d440038aee31540228b3b1806000c00880fb18c20a0c632828518e615dc62a800718d212bc37f8c6e800f000c13f8c5f050a31cc1408fe918b9000e00880bb0006001c055921e800f15dc62a80450161000e2bb8c55001a31bc1e3800d0006001c62e800b002215dc62a80451676053c62c80fb18c2318c1b193d10436316c90f80d700be0be443c8c711fd2177c16f400d800615dc62a80451676053c62c8c6306c6404a005c045167615dc62a8c63002202fc064814f18b20d8c1a280fb243e06440cc8c5718de0c5488a800b03c231ca005c011243e15dc62a819918de064462b8045167601748ce856e800f15dc62a800718b60754006866520ea082c63180030022035c0228b3b00be053c09d8c590df20d8c005400d800e316c0228b3b007215dc62a80110182053c62c921f02b6019c6058c66800f15dc62a80110176011459d801f029e316490f800d0cca056c6338007213e008403f808118be43746354021808a2cec00880d700be04f433f4007802215dc62a80451676053c62c921f001a19940ad8c6700b2450c0228b3b02b6319c00880bb0172007c0e980070062019c1bc8c68801b000c0228b3b0aee3154631814f18b20d8c00880d700be41d400586f902764414137400b80fe01f42da40038aee315400880451676000c37a8c608007004406b80451676017c2bb8c5518ca065c001867f213e1be433280c1001a319c0058c5d05de41f45c7806b0ab201c403383cd18d1002e2bb8c5518ca065c0228b3b00be)) (q (ReplayFast.packedGroup 6 0x18644ea4bf5a4aa0b7a5e4cea11842053c7054b9d90ca475c4314127824e0c744f94a4b998613fc52549f3a51a27cc42b895f0aef06dc2bb4015802a2f225c0c01517012e6e00a8bf4968b00545ce4b3b802a2e6a46dc01511b51b7600a86dc95c300545a24201802a0802341c0150d05166e00a859a953b005454e40c5802a0312158c01505612a2e00a8cdc94ff005483f437f802a0dfa056c0150159011600a8044915f00544574a7d802a4702535c0151acd29a600a8c9094cf005478f4a5d802a3f3252bc0152865294e00a943894a30054a1d47d5802a1f52527c0151bf9293600a9406949700548df4a49802a4ea24e9c01515c1229e00a88a693a3005479349cb802a48d24e4c0152411271e00a923a8577005415d4933802a46ca487c01520051f0e00a9110857f005415f47b5802a401206ac01501a900c600a80308cbf00547f0458fa766251a24dc1b706b104ee971831f11f1049e2608627209204ec09384c1097a189c35484f90ca6330c24d89cb0909126e0d3816d09261fda242c4f91e524f5426e42c7858e315a187c1bd238904ee09d815f82be347442b413b8276412c25e813b0c4e049c27c8653064a057c187813b024e057c487865f090a163c24d465f8c4e13e432983250cd616a424285e108b250c40d88357289a210a29fd19109b90c3e818896a8277057c09386c11fce04ec54a896d05ba298419088f9090a189429f87b4827727fc09d8a790cbe138c18788648cbf25b416e945b02ae136c24190f7152104ee53088650cbe04a409d465f93fe25b416e945b02ae3ca42418a910a561802243c3e920cd0c0e00a862b0672359a17fc0f10851057e17f89c8824f130431390491266049c260815f05fe274418189f510b229943e189608607121c32f884305ae0564181910b1b69197e24389d3138e0564a2d815912c606f432f49c790be271c41049d3a0de38dc4b249d1802a510482780c321e1057e260862702be049c3ca8323139619d600a926108de13fc15d85ef0cea1f524e5c627260628449cb49c785ae394214ec2551ae20a7432843979fc624e2093c12720960e5c499ca57139227cc42b815928b6257a2c7c54321510e5e093839705fd12760fa8440872f0e5c9a88858872f3f7c4108159090e36d42719303064a515a17fc1251c6e24e2093c2ff024e12741cb896d064223e49d98a82872f243c2c78396921f3f7c4b24619939e163c4e9449d824e186424e832111f24f1454847b5952214ac9b392490c0216a4936449d8c32475c1cbca6f14d50bfe52f8a5923ae2982093c12714ce29ac536858f093a2582093c2ff0d82243c09383971fce1ed2487c2ff0c2e27fc54887b592da0b74193945b2492056458e88f88d833f9c54146198c2e2a0a17fc2ff139d17d64b5858f12d90e5e4fe858f13fd0bfe4e991d713a9057e17f904b05fe0e5c0af8a4b138e29242438a510c32271c313895d0bea293c2de86c10c632cec2be845305bd18662438cc3149e25742fac2dd0fc5057e17f85f514ae29640af8a5c8beb0bfc1cb938114ce121c2fa8cc309c63fc453f45f594ce121c53e8a7f0a5e17d454588788beb0fbc48742ff85fe29245258487149a271c52a8a510a56186430082dd12b90bfe17f8a672702295a17fc39705fe31843da8a610c621bdc52d42ff8bea0e5c52c8a83090e29fc1f78feb1fe2138c6618a7d0c2a14bc17f92e88beb273c4e58c6113910e5e1cb8a4b14de29221cbc3970bea295c9db90208beb0e5c2fa893302bf0fbc83385a902be21e2499c39714ba24cc7084397872e319452c439793a2273c4e489cb13a60fbc1cb8c67258d17d652985f514ae297452c83ef14d2296c31590670b52057c3274a698e86297a2facc6318ca17d46308a6a8beb318c63283970bea29b46b18a688beb318c63283970bea049c1f78c6798ce419a2fac3970fa617d45484c678bb21052632ca7f14ce121c7f5815910b9318e4e889cf13a627542c792c68c6716ac83345f5a4d617d4319449580561252529ca5514a629342c786330c3318644ae4c61872e384262fcfb11f5631762648e5a8e7b210c39e885a98b707d442e4c5985c604aa62bc4f90c9d315618b81708eab03fc87e47198a5e37ea00ac0150eaa005476d871882bf138c7eb4107820e057a200c4c50801057e262815e989f06fc28c4c499f3e3c442af8f948a7f14fc24d4c3b9a1635f42578d82986f14a42c185449847122c7f2423b8c1e0c6411d47398e72313ca2a8fbc981f17dc7cf477d853a1df239cd2830e72310a606d1d506a9302e544908b2605300e185930697fb2ff40bd81791a892ff6001817719592fee0ac91d2966b27bc2c889d4824f049c591936516692fd6042931897d73b140a58daa97d3193c1a74be786f203041e5428b97ce3d6c1458f2c97cf09fc1428f4097bb33c47d984111f452f6607580e91d152f4645f84f111292f3e1238ec0979b10c420784632186025a5e5c07f00f602046644bc99fc212a25cfcb9f1c3e10ec7114b9f887e10e47144b9d8c1e2e6e24984910061236e30488da8a1f19442874467886e1774233436581f60d941684b9993de29143f68b38971f11d42f74b8d878602325c3c4a7025d2c4e28e8476961b2c345894b8388a2100a5c0c08725d5241e03e90ee862b069c18a875a908302f4068847e906b) (q (ReplayFast.packedGroup 6 0x2a4a06ccbf321ca036466d400f801e2f942ad8bee8b7316e4a398520801f15740074a7b87b23c6a4ddc0bf019e0722134c26915a51bbe4dd86ef09ca29ea01bc037006a000a39cca8d152d05860b087389e830f747e84d779aee3d027adc3a708ed0e3e0ea838f22513d162578f769e8330847c083dd1ee93ce68af923110f13cc68458a890ca52a5e99d8a969e4f116c55b4f1f9eee3c2c2af8f869e3b40349a64f119aee3782770c39523da151276cc46126d92a4e8d48a929cef2a742f94dbd9ce239dc2578dbc9d8f11bc33a85249d2b00b40b64e93891639341bd84de9cbf330c2de86309cb70a8c3284e5189f21fea340c6810f69393624593fb1ff538a61c587d291d706e44754e1b836e2142708d009004537f63a883d9184137ee15a89329bdb4224544819f0a49332e048823f1995378e1d3855690a321440df889e944b378c0db936b14491dd619d87748ceb13e433a446781d6119a258c61d09610ac601382b0838303a40e04c338c0e30ca62ac1a718a9353e237842c86cb0a5c1b24245848a1bda542c12715091df62998d4e86270c4c3be4de9891a4e3a01cc063007102ae06e80aa878300fc1e0420d83aa0832158c01b05612ea60738ba88023063c0084009832a00220e0c18f03811c6631087189bcf33fc8444de3909606fc44c4de19ede3dd41ea8f809bbb3ec47e083d918a1325e7c98c2f07b23e32648cc910806034409a8c96986718346198f289bb735c42be4c9381a2324a368c07b0da108bea08822e9baf29242924a1189f250c43f8ca110ca515ee315857a84eb09d43f8457b8b9215ea5f4c44908962fa26eac0050c0a14e432f4dd1835a06ac3294d79982a3a540a88d789b9705a426f486f800a0aec3ea85ec900320044374db985f21b7a6dbc2e30686059418d40b389e202ca503c2cb046e08d42e682a30bd9276e503832713b536ce27d8a9c9b47087c2f849298afa4df426c860512511b1622186c49b3f0154018478b8c061e2a6c3c193042d30ce27c8c329b074f042924c33862a194a0b0c1611c3630cc1f08c3e9aef4fbc60e83df1ee135d68a582369acf03cc9cd4d2f800a34ba525c62b0b7a413c66184ff0c620a845258344956317ac8ac857c87230e445584ccd8a9a33323c5c60909f21e2c62b4d6381820b42697cd2f01a9356e93e91630c9d353e1d1854e9a7b14c49478379141d34be54e8d2188ea17ca68dcb3b09b1345610281fd006128a68cd8a289a170dac2924d0989f614925cec019075a32dca1280050a9e18243018b9c99bb0f7c1ed8b7099a706dc4264ccd8946183a664c1090256015465b4cbb9aa6008a65cd267208532de00285570aa20eb453e437f800a29f41bf854e996711cc23580d4993f4d4c64f8b3e99574d4c237937b167d32969438014993f16a48c04c9b889217aa64bcffb089e32421c4c3890499324e8f58cd31ff532462458f1c991f02f47b64c8b8916183a644c1591fd531fe3e185ea98fb14340d484de98db04840db8d3a98cb381c0a78c1c8fd71fac06a4c5b88de19746f346818d024c925cec6dd09512c9602c8b24942f0fa48dd42dd89160b724fec44705bd275e0d780d492db12242788db48e8f17242e380d485bb17ec89f405d8506017213ec27d13ae25b44ea812715320b7419a8a91064227f213ec9d704fa29e40938a9913aa1a5c4b6427d93ae2a0c13e8127153227fc4ea896d10ca285c5ce8a6d0e8e29825cec3350c3e4e5432281b109c64e5c9de902093fb492447c49d79fc6049c8ec896e937713c43774747866a40ec2718c8902ae3fea13ec1271fce2a6454a896d13aa0cd430f8789152104ee09d8947027609f44dd413b93ae0c9c3a3896e824f04ec31390490276049c30cc4b918ea18644b1857710b5054e0db81528c330c3c30c485d997a0052403c6270326201c2f948438a064c0c0d38ffa8b0b330c03c86f6872f141c149413b8d820c741cb8a830d8204ec4ea885d11f22a4411f91e70b524cf21cbc6c1063a0e5c42186c1024e0c847f18961118a122c9c64397872e210c09d885d13fa05645ce8c89064a413c2c293b311ed2e765ab88c493fb3f8c410485d86421b02421c9cf1073347442e480788e622ba33ac4fd0ce91b0668a86c11fce27fc0db8121063e23e42cac59503091b067f38c6c8c2f13e45be45f59fce25b209dc5f51db604ec18e88392152316c19088068beb04ec4108d1d063a24e228bcedb12d9121e6ba8650850f0c9414a413b824e04ec4fc884313fa12e44fb81b90a2e138c272887913ea16a48dd848713f504ee093813b09720a1c1878edb12c50a1e093813b09722e7209dcc670c2e17d414391d7036e04ea2fac6c1024e12e497f8a70850f0a1c64685f4973b216c30cc79d2389185e5ce885c8beb31944fe8c650c2e186455085f493fb27f48eb89fe850f049c17c84b9050e31d642189f727a606e40a94287850e31d4410830f12c531e608d8191006131d619382d706ae0ba43ce817728ad2ace559834498e702fc8c74c7185720b0406a4c6f817e0a8c9b946178c2e31b64ff8865027a27544ff832712d9295e59385ce8eeb1dd452b4c6b89fe0a52634c4ff0b9e1952571c65315c61942633cfe71529273648183b2850f273414391c498cb273c4fc8aa112c9318e1198c61045d1cee119873b045d318607b80768c33) (ReplayFast.packedGroup 6 0x218a494d0a913a9142e54c89ff065a2752249d349080e24442f99349144e2134249850b167631b410c840308a224a25c9cb93178931b6426891126f617aa60fcd7718d92cee488855124ae17aa249cb3b0aa24d240448e6709252cee9a486091aa6136a249c4db09263452515c9d30635289e48880890be617ac867845124ae153c2a8927700b2289c26a90790a49289e6d984db03fa2cea426d3490806354c228865483c321340f081b9144d214642881b91c3628aa0d5c627151206ac9814ba19836307c2648ba0a16b49f48be85eaa0a342d41eb83e5177935562f090510b412fd65fa83ca835706ac6aa41df892a077a743c1a103464c0a6add1851ab537de28f919309b5211616f89fd10890ade81782b710f1301e7438df7029e301a85aceab07be2eea613c3e707b6309a858c587004142be2f48a68a15b49c49c250a7a01e4fa27b3c0191ecd40c605f91729c970a5c8174dcd8c4e392c80449f79a8a2f040a68dcc8f3b1e740dc81b713ed3cb66e9889f07ba0232725c0d109fe2faa33dc3d1079e030433d4cdba1420f3a66ccba11c9e0f747254b4b99b22d2c1ee8cda98db27fc63688649d9716dc5344e41a2be48c43274e3b889621e2117d409045d34b62af8e3a993300ac00c820697fb032444485b1053d211622985248bbb21147628ecb0bba3a42599c64116652fae8188878913f2ff47208bfd193234b2436c85b10da227a59bcbeb1c590806100827a96672cdc9f98f2d1665429651b94270efa00c2796c52f0b451cb639693f084bb097479650a38d864f3c2a74fa5949a10a26b2cfa508ed1676001859d04be3592850c1030699426e09088189bd3040c6f450998b0e1f7a56ec58715b942569928f27875e05825f7c05100cd1bb680586ed08552a565f78b171e4e2a5202ac055040d424e0d49186a123005c407508f819e03442ea5083926610a24f0c08713c141e607d8b9aa05b43340d240c5818a40b23fdc5010b8e1fea7c9d14b08553a567c985631e1d360e0eb8e0899a701548a4812a92033b3c4804cc981220fbc67c45478a5207d42a347eb810a1faa63ccde918f131be664812e8d8b0a64637429185221b1201cc04300711b1e07486c683c30d44669418983120782652c4a900b63292648ce95270931ee9ce864e8537122c6488c7b20f1029e39992890536029c05291eb1b05420692a92709a37293468d4bcd81be2f3283fc14d1b913a4e0b58e92a0fb005c54e5079a3d632460818c90a0e704ec1e18800a0df06a406a506b82c2049a834c4952099419653e8b44a0c727641f789e4a0bf009c014853a9acf112c2248654808f011c6b381609487281452183ef1441004e1bb80130e553c5611f92491e2a168a13ac05104e94156923829ca08b0cf4a2148db8c16236a6efce691bbe053c5eb503d81fe11e22cdd1710b3540ee6c28e0b029a3082634c0cf01a20cfc6344ee18b223b8281cca49085137f665985f29bc33dd47b78dfd1bc1184e3098230a063512c2e74c939aee049a56ec3c315b931ee6498cbd18f53f567ea8b22a05b1144327486d88c211744364aa3922a2a8c04888869aab2a241494c95992a3554001502ba52e4a7a72dc21709da396a5a0c0031682053463b50258a3e1fc2811c08d07be374a801d0d32005404e7f790630ca140261a28486a00b06843295003a15a194a6e0c171034e2ed60d48652916322c469c8bb5029a3702800c14b17113d0656a804f00ce027c21280c126a935362ce8d4c93cf2a74992480f80520ed4a1747ef837e1fba2b3c5290acd05fe0db817e8fdf06dc407475f93ce1d7c3f748d99e8223625c7d3ed171d348e6918b749fff2a4452a83ef14d9376e9838dda938708ac4e14ea98c0a12a270acc2f1d52053c70a4c7198e208c27fbc21304612f9617e814d048121264248be516e93f5e9188d6d0bd5325e7eb8c969fd750442f647838f0610a27f4cfe70fe53f9684a93249fc348ac1138d209faf3f5c61283df1f113f5e1f283d7184d26f6a238c048c2701347fa861300ed25268448bb680d701ac212493b92760cd419789bc927724ec19689489fab27a411f892c9fa703e436f4fcd885a10ac42080f914fd3ece93d934c9f4b4dd42154b8d906a04ec5c68800992704cc85e8c9325e93e568cd8ae69863034c9b44adf9f3e3e541ef8c3095bb14a42b2476d8eda2b7c56e4d638aba156c7864d339ac634cc7c483e11f1d358e7c98d631f35279e4f38a2f064e2672575c0bf0182174a573c29905a11db6575932f15cd02ce059876c8e5b1cb41f392ab18813db66178f9b07ba3e4a607c00d181d1d163a289bf937e0cb4197893c980b08dc602823297df3f545f74f41837206dc5164f379e6e3d3412d8ce49ac70f547c64d3387b60f5c7c54c5381a6358a57ec0cf017a0b420f1cfe703c502ce05984e515f91db60598b1083c7078c272876c95af38741ea8e2487230e4456b48fd87260e5447e41059f8a3d046294009820a0022694c4c918952e4e76283dd1d75212642481511a651e1e2f985ed08e611ac152912f0f0e0352569cad317251e9e0468dd307b232540018f6d02f234a23d0c7a10f4e36527b6cd3f07b235027b3c02d07692fbe54a8a5508be29e2202c405239245ea5f2d44f17252b4e71683e31c392a5e55d84f115512a4e8588936951b402c0b047398e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc33c86870dd21d7478583770ee60c543648de5020e39121bbc0f71df605040398e6d0c16181c05e8efd06de0d4c5e98de5062f04fc40f424980e639b41248bdf009a03b465f831701ee050473383770ee604346f243779df639b477e836f21f50c5e0bc817d1c8a35742539300831b06340c58efd0ee63792124c06f0477367c039c1410c16181c06080bd01ea2f7c0398eff17a637940a690610a3e35742538c8d097d01ce05e80bf018224cc65f80f517be02e44e58efb0282182c3038bd31bca05346ae807304be407476640739c323c1420980728313050430586070c1a02fc12b825b04763be2086c141021a03d40c48e6c821b05045ef814d021906260a5810d9aba0434621406180c23864782840b06ed05d61248e448283050407b8efb1cce38647828f090bbe17cc4314141862e32fc70c8f0502823c042198061018202fc05c8bdf031239b44e58efb02ea102c0308317197e38647828377881e3c0c20990bd1dfd06260d88188862f018407680ef031339b470b8bde828305041c08cbe828303040308f0922ba3bfc7338e191e0a035c20983171df603ec07b8e6d17be0ddc0c48f0b02820ee49678f030c8e1e4c2eb8ff8831310dc53b41419dfe386478284130116018473380d7017a15ac1c38f03084e10c42318511191e403c64684c509a63f9c722926f12ea06240a08de486ef39b4371867116f2362218bc0611c323c140608f091cce0a9c2ef915f05be218c2b885f082eb399c70c8f0501ae3c240d285df21c101860308e191e0a3c1c2898e6d01ea03ec11a40739cce40b437e40619e0e01847808381197e01cc73680f502ea3e14781417581ea2f7c01a8e191e0a10d473392131c323c14060840b08262a7c77f407380f6019470c8f051cce01cc36386f917be03dc4df8efa80e7119c70c8f05086a1be45ef80f71df60a0c13f8efd1df201cc37186d90ce20dec7818377081e09bc1fa84af1c8a13146f2831702e90dee70c8f0501ae02fc1bd92bd1d9a07748e78d7104ae0c5c5c2809886f7102c2098eff06f62e0a37cc06f036202f459644679e16119c77d80fb1cda03dc5ef80bd095e27246f2446780f6019470c8f05086a399c06b828508ce1b8437c890717e3066471049bf8bbe3c221c0c0f101da08d2030ce191e0a3c1c21a8061137e3c0c1c08c55197e03b40788bdf1df60a140398f0b0dca2e0c334842117e131567838e191e0a10d462a86790dd201cc77d80fb01ee367e7368f4517bd31567838061137e3c0c1c080b918aa2f7c07b80f51df639b4142827f1e163be45c1840b20364af496c8ecd1aba043c0ee8d9e98ab3864782843518aa3bec07d8e6d1e8b2de40a88d5c98ab399c03986e517cf19a40d24b8582f239125bcc06f017a2f9a4dfce191e0a10d405e8b790dc61b643388b851df603c407d80f7197e39b420792d9137d2f9e8368520970b3864782828304fe3bf477c8b8517ce3bfa5c2cb85098a132462a8e4497e3056c77f4b799cce386478280d708c6103c65f80f116f23bea030ce191e0a3c1c21a8e6700c232fc07680f101de3bec5bc8bdf00be3864782843501ae1b844838521179b47e472240739cce38645bc8f0480c338647828f07086a399c06b80c100f601cc6f2806103321be47a240739c323c1478384351cce035c06080bf01722f3473680f517e22f7c77d803500e619b43748b7996f23c227c2cbdf006a386478284351cce42da5e6c07b1c323c1478384351cce02fc7c2801100be00045ef80f71df6402c7818bcd04ae097c12d8ecd239e3be27c2ce671c323c1406b80c11e8b1b8423184131e89399e70c8f050182399c78483e11e8b453c77f4e679c323c1478083db1e11388672291f91bc9386e8e88ef89c3303e407f82349c2f14840a890d91ab9373633491a71e111b769ec86dc937f26fc2904d89a5b235725c0ce6d17be2cb629089c982a226fe8368d5c935b189c43c916f0ca11f6e7f78fea8edb172c7c341cf9d0e073a0fdc1fb03d91ce60d691868d572a746fe43ab8c52130215cc3fb165a46ba0afd4490b5e080c0ff8e3d0aae378c301838b07560c8418f93cf0d5604bc4d6863b13920ae41a3815f10c6032439c8d891b1e0f7c1ed8b691fea362a39cd0210e89057e1a3812f0eda057c39c88010b1604ea39ccd911b12176c39c83df1ade08ac5b4415f853e162c092815e8edb0d1c097876d11122ff47cf88350fb626fa3b6c3471b62363c3b6863710690ae66e68e5b017e0ae49b949c98b961b146e649ad9bc61302009c0650102004a287c9c91702143a23fc0f908fd22ce4598edb1359168e99085a29c1b107423b84b9075d38267c28f451c1936ce7f388e28c47188c30d89b890af049409088569a9b20cc094898493af11244eb4c6d8c12182c08d4c43894e50521e0c28104be01ec032843320ba11741e041b5836a06cc8424ad7988631b456b8e2c98db0f5c1ed8e189887389471083e11c2d2b4e09f8c430cf64f3c1e78d6d005a051c5694c439c4a052435794791d7636840a88c4298cf128c1da4be597ca16762ce8d4c8d2b006c34a4b939726319c1ef83db1781319e75b83e717792cee00b8029076129de2ec8464936b3f9c4da4a5f898a14121afc35f0a49289e7be840f19bd218e4318c6692d706ec704486390c6297c7ef896a90c725ac25c8a770af2) (ReplayFast.packedGroup 6 0x279a108c503196617ac323860e841f0c7c0f383ff00460e1c98483fd041e17ac86b85a903d60c7c3e5850d063e138c00d80bd013e283c2168fe70c2218a41588641126e4e34595420f863e079c011838726120ff420f841d248e083c31484c2841f4c2412581eb03d200ac00d808720b617b422c84e3070e272c307812b23d618b431c852d041e145443e8f191135083e28a885a83cf0c7c185831109be122c24881e7085210ac237846b076a006c10741e7863e0c4418581e7013e2cbc00d846f08d6083e94e84df0c0a13743288b49019e14320f3c0f108e617ca0f2ca47163606f445f41c9838a070c822833901a90706165836f0be617b419f82a50c9203e445741a59a2e157c682419f87c22daa0cacda1246236c20c6cf6d184e3e3c1ef8c2a831302141518457042e03540f381e50c1e191c9f640db81b60374748417d809e4d720bcc5310a9e453c34f417590f240bc5fa836082b70f0c43241438c1215342544141805e007410341318c5243d43c7410d8282282c098814314160c744ee8acb12f60434568833505aa4922086c1431416412c0864143821a056c566814315a225ec197861f10564e64321415b85560d640db887c8287323417b8a0b028325ec09f815310f904c6190890a821b3f9c56741078b9a0a8c2754061a3f22a2403040f789f2315c152865281df185431140d981b20002076cf211fa2158c7de40e59e46157c7df40d9a8e63c7a058cd951d5a05f467440958e0a2ea435b409398fa1412039c4c50811018692584da80bb13147f94035809204aa008c5eb191a115c3f290d6800301845ef80111cda000401a8f050a4607240e589bb00ba32fc933840b06420dac18e8efb00e61bf495e825b1d9a48b477c4073802239b400080351e0a148c0e481cb00c22f7c0cf8de5029a35741b58efb025e129c77f8dcd0ce5018601a8f05002239b47fa87510a46130c29184bd1d5218ea02ec0351e0a0044736800100ba148c0e4405da2962f7c02f80351e0a1c0477f80111cda061c0ce81a30342067c7228f071dfa379403e814d1aba460c1078efb0816107c07182831e060dd421d867d04dd00d600080111cda017401a81c680bb0174780801100c239b201ac073006a004473680010386024c5ef809521664a946ae8019029a05146f240958002004473680730386448a049d1230d4501ce02e8f01002239b400081c900c3067c6f281a328a1017601a914b006a004473680611aba42cc02e83210739017601a80111cda01846ae90b304ae2f7c02e8eff0076039402f80011bca43147838f09086a0664891819d0342391477e807d00e63bec14193a280e709b41448bfe80c30044736806117bd017601a80111cda000402e8d5d00c305340a48de480bb42cc89180d1229d00d600080351dfe01846f2805d17be05345c38d5c80c300440a48e6c809704246214035806a0f847844035997e104c020804b00e600d403080891e060dd41cd8497004a005c09881251ab901861538bdf00be104c02080df002239b4030815b2426199c33686690a2219c437486fd08ca095c2eb90ff06ca061c77e8ba328be098201ac04b17be32fc366803480e7012c5ef8efb197e2f9c20986730dca1bf495e875d04ae096c7668e1b1e15012e65f8073002e012c0248ecd1aba3c242a18413008200447368001279a018404986cb024a0e7a049c41301be004473686730dca455c231817b0a2202c47224073800201da030c437086a3c2c5278f06802301846f2814b1aba00445ef8001288d01860088bdf00024e2c0a3405d809a318c11393cc806b19b40d2401180de06c40a88d5d0d5e1482000c0bd0126000465f80ed170100060398f07012639b470c8f050a2610d473380d700f6018423186e30dc21b9c338869900ba070404a8001007e00d40088ecd17be089c77d82a90131017606c8d5d012639b402e80bd02f205d206cce191e0a01cc78380931cda144c21a8e6701ae00f40be823b1dfe03649bc809481b3017470c8f050182102c20792771e05024e0498d5d01ea2f7c0a0814d02863792049c05d00e63c1c1088e45032a050405e80bf018224cc65f807b01ea2f7c01a80fb1df6386478280731e0e10d473380d9050609fc77e83131df1017603981410c1a131426d80bd00ba32fc07680ef170101760a0805d022e02f40b683191df201fc18a8efd051201cc783819b01262f7c07a8e6d02fa06346ae40939c323c140398f07086a399c01a8bf280bb386478280731e0e050473380d7020e32fc03d80f71cda03d407d8bdf1df6017c01a810d028637941a9823d1c8a062412480931dfa0174337435397ce1a2a124c3150281050e0898142821b01cc783819517e103de0838cbf1c323c140398f07086a050473380d70a2603dc77e87731bca08ec0868efe8477104c9bc915681ef01cc7838e191e0a06c40a080bd047607041a98efb01ee14840898144847701cc783818f1c323c1428984351cce1a4c34e81d10dd213d4383863d0c7e175c8cd8f0a820f386478280731e0e10d40a080d701da03c40778bdf1df639b402f81070ee63bf41a9828303821a4c4838bcc820f03bc076852080e708ec0398e6d028202f40768cbf020e05e40be8e451aba1d6c0c6c04918b1041e1248eff1c323c140768cbf082603dc77d814100e639b40c68e6722ae)) (q (ReplayFast.packedGroup 6 0x854012820f08ea08942f681ef00224c0c3ea81a718da0474176423d87862b4a10ac0950aae1e3c2a786030c7608942f684b90a6a14cc3058211035a48541028d1506fe1a847988848812b0254107c1ad002214920f5cda71b4a0f9c5b740959fce07741078249024207747f3820f1ffe11d404a84c1173a02840d6942522a6084410a81eb16c22e1c82841eb812a083c260942522a611d40ee8b9d014208547f38249036e290c0f5812d047907ae0ee8fe7041e3ffc00884c108ea02545ce80a1284a454c002846d04221e3c2a788b30c060f0c1908a6b16a207ac620421583ba3f9c7ff81ad04220854637812d07ca0f7c95d9050842b06b40ee8fe7049214f42eb8003042a1c445214215842a1dec6a04215842a02dc1f2824587be364a107c4c104220774488820f035a2efc60d809508ea3f9ca128b9d22a6028461e8b53042a0f5c61a80b705f108564328a55036e02444ff832111f1083e04a81dd12223f9c00881ad041e085475f8245284a454c75a83df14da13c454c4245825e238c6a1421583ba3f9c04a891102a2085443281b713fe0c7467e421587ca0f7c260942522a63e840968d9a841f02540ee8911035a083c74d8151029e35fc6378e04841f3f9c12288b3012a07744888475035a0be41908fd7146e064c0528217041e3ad42af8e72841f0254002847505f2004423684c114d6180c2a7832103ba244410780b719ed083e0c78245012a00140ee891108ea11b40088a6b0c063f5c18e8367146e064c2a78253042e2f2c26080b719a233bc4788cc0812b077448884751fce084400881ad0bae02547e58ec11896063c02f820f146e16bc1659309014a3d747a18cf904b602ac277891c841f0be412540958422004404a8c51035a2f140ee8fe7049206dc521824716ea08541908b59041e07aa123cbc5023a05dc424934f175d02560ee8fe7012a04841244095835a02546a48fe703ba08545c3878f048e3acc7eb8a5507b23aea04ac1dd1fce092c23a8249036e290c18e835b06ce0c84124805f0102175c05287db04c2241455a8aa913b208fc79b83f1012a3cba130c05f0102098457f893107d6024479b809519a9098683183ef19962472124c8b7112a0fbc43b420f84960be47f3847503ba0294488820f08da00440d68a6b0c0613042a7812d0491092e10881dd12223f9c0d68c211d423df40a88d850206085466f812d22a63dbc6f0841114a909266a4823d816e000a11dd40b0aa1084600881ad1fc2155c0f6cff50a4907ae5e88a9301222a5a008c1eb0a3a17ac22b85f303ba12e40088131044a435ca1184ff20f907ae28e85f3059a17ac27181ed09fe07aa0f6ca370be60b0c98485eb08ae49a487c90d7035206bc961878f04324574191876b063507760d6846f03ba50c4a1e939724c21a020eec1dd258611bc10881ed02be509c04f421183ba06b42379397258610a422790d683bb06b49cb846f24c23f9421483fb089e3424028932504e60afc19141ad8a4617cc0ee820504d216bc165821101f617ac86781ad06462c9c5cd80451456509426042118a4617cc28f81dd24c237cc11280050112020c0428f831f023df47298a2709921f02107c0050e921cdc3fc87c719921f620d6c523041e147c2f980fb0bd6342c96e8c8d0fca06b2107c1dd0c0618ec29193a083bb4b0c0ee85230a3e17cc68580fb164e071c74390d683d71f549308fe70ff21f1c88987d883bb07740f5836d05f105ee5a58cd902f64b220f5d2c30aa2155c29a9131180907760ee836903d3155c2f98ff5046d07762f68d21258607740e384ff034247ba0eecb8f035b423c0e341a3800636142c08d7f1a5a35f2066c0d1017a033c0d18b9b252101b6078823080a308ec108838700da0c7c1078141058a0ff41f481e703ba0c740f481ad05ba44fc0288059085a033411e831b0c760b4c10d900b0ed607ac174423d9a9e12ea0eec1dd2611084611d831f041e079c0368141167e2cf42358211091607a4049423b80da0c7c107814100462df459e821194ea2fbc215420f841e37cc9c390a4841f0c7c03681fd2612083c2458387167e12f2107c77d00da0814a1689d3214a05ac26f831b07fa06bc54e942b0d5501b618f806d0aa2155ca1386090c16180c29a9309285a41940b5938709be0c6c1fe84ad035e39da066d1150f8617b2036c31f019a01b40c986f5167a32cc0f3c0171a3e203a036c0cd063e079c59f8709041e0b3415e8b2f196611ac0b4821100da1372107c31f03ce033459f87090bda17cc107821119660a8c11886a30c2610aa108c169154a372a107c473121e0a9426e8169196507b60788f2a819b079c04483fd07fe008c26a81ad019a006c17081ed14560f240d78a9d0bde11bc6598341230d06b601180890c0e0c6c0d7864b153a083c1e485ef08de461a066c1e70046135418e83ff07fa022418f80cd0b36083c27d81af063628ac7f382d30c160b8c108823b035a0ea4a0a804d141e0f2c10f863b183d06b627d823b035a10b4351881b0c16283c10f8bb68477454c2db9336842317cc20e82e9023a47ac25e420f8d562a747db40cda722008c1c383ff07fa022418f860f05a6274c0f480cc83d70a7c44493a7217d033665584bd019a06420f4c50303261aaa0f3c311063e079c984824b03d607a41fe808700460e1c108820f09f6) (ReplayFast.packedGroup 6 0x13145f287e90006348c04b866f0d0e1b5c0e8810f09ae04d40cc8139095e058c69541359a260f9c5ae410fa80a07ac27a872b0332343a058c035191a011469b862b1ca21724a188a490f162f4c19c84f9090a035407980f900b6035c25c8295064a018461980b10c1e42b442291f505f604bc37d821b04f6043c5f287e91bd622c409a813f027a230a09acd011a0e340c5cf81b31b05043e13d8be510163f7c401405b81f603fca184045806a12e472884f9052a18ac66180611a6e02f47438d09034e3ca426e86090c1a45340348045003e09cc13581fb025e2d14646822b00b503de5d283d7174d03165a783d716a10116030803509f20a5437a81a71e5213747438d091986453464686fb0436300c06240359a6e13e401a9431021e04d407b86272606512c13085e908ea22bc0d3804484c313e407b80352862043c5f5422d861a0a4a0e4c1c928f622920e4c5870b1622a207bc0f7006a50c427c84c1237612b48f54135806a50c408780611a6e13e443c8c570caa181426c8f290772069c17c82610eaa0a847e98a7e821f13e4222844b058d03de01a943109f2043c9cb846901ee181479481c90caa069c1868134839300d4a18810f09f24e5c23480f70c0a13642568beb0ea201848d0826d0546130417c81ad045903de07b85cf18ad043e01a94310392315c225810f09090726a1884f90c0a13640819384821f00d427c865301ee315c0d387eb0b9d011627c9397090900d627c8045021e018401a87f10c0a37da01ac4f90392181426c83b9008a0694087803500c2148c17c8c431e221b020e4c04500c203dc62b8b27025e185c2e741a5897204ba062c27b0645011669b84f9018a07240d284b9266a19ac9818f390a4601144e3812701ea42520d2c06103923f9c27c88b3034a06841448c570506181426c802307720d1415082f928e60002144c1a5034201840e48d370b860a943ea89c701ea36e2141c06109f2315c30284d91e520ee48fc82f91c1106960e484f90ca619540d286050b8613647948023232600b499284028393072414184f90ca61814030931b1e510a0e0e484f90ca6181426c83b92606031403080fd01ea0be464941c9850613e414480bf018203d45f581c88513068403081c68507018407d916d034b03ec27c86530caa181414c84d908a20692062c01100c213e406284d90c0a03dc52b8c56818b018459380c504df2aac8f540c580c213e4062887905f2315c3028f291fce47e41dc88e3187503160088451018a173a0e4c0611b71069669b84f9173601149d28f28818b02fc8ba80619a6e13e418e80c5034a070c52981c9038a018429f80d52606194c32a85c50c0a3ca48ca9193003200b420186eb098247cc006836920750696062832109f20c74a1881a518f6195419f877524b202c20d2d431018a0c7427c81a5017a49640588484834b50c4062832109f20c7469b877514d64c0c30284d91e5206940678135095a12a426041a589f2031469b830304da069400885ce834b0c7414d8d37018a0354a18831d034a33fa136c4f9272e173a062c4f9063a03440629431088a14fa062c7fb01a2030406984f9063a14fc228844d1612031432a86051bee00ac1b184ed04c30364129cfe71165092e75d8eb307b22f12108c8951db62642107c121114107760288e10835b122c26d91eb0bf64d720d2c46d09f2121405881a702674c0c26040b199224642008c01103ba04cc05884d909ee13eca168a9d0a3a17ca058d349016104ce24591e2816307740d68d53270a149204ac0950876110c7dc40959f6a10f47e14011812a094c25c820f0aa202c40ee810704de04cc11d826d07620dc4130824b042200440d6853d0bae04b40d2828307be3562141c3bb0b32259c09f8b9e834b157c0d28d35029e2d8a137c24b10ae0f0c04a8253053d09860ee80b1012a08440d6826109722124136d01f028d09a642b83c3053d094e0ee8252849702540ee824b04a712e4098424b83ba06b404a82111fae098425c82530162407c0a3824a84c302c40ee812c84a7084404a8fd703ba02c40d684b916da350480f814719ad083e0ee80b1012a12e480f81470162025425c81dd0c16180c8bf80530a6650fc29886c30c5e084400881ad1092083c00192d11ab214f42eb877a841f06b410885310d86083c125c21504932ef4123c14b171508560a8907e841f14f40d681dd0422025431780b1097214cca1f860b0c0645fc02988490bae083c0a883df02ba2d02107c1ad03ba084404a85350a6202c425c8533287e2124107855f0ab608540a58bb127ca2f1a10acb9527ca2dfa107c095097214c414f41d3995e32a42578c768163025400881dd0a9e180c0e984b90c76083c2368475042a02c4a25930306b64c440978323068634bc06a871f1b4d02c698880950aae1e3c2a786030c76083c11285ed211e42242369401042a12e40ee81d31fae18bc10881ad0a7a175c2888b65048e04bc42488b1049241441fc80b107ae0f9461e4249825e215c001815d16dd091e7cb8c29192e05746704215812a153c3019049012a155c3c7854f0c0618ec10782250bda11b425c8fd703de08440ee824718160852123d401048e1fd4124825307de092c64b896084a74eec4c0424b87de4a349bb4249929a0fbc4aa42478fea4eec4b84215812a155c2a786030c76))) (q (q (ReplayFast.packedGroup 6 0x87618f808100fe4bbc10e91bd0f09087618f821d25de1e440558779046e00448e38034843b08bc10e4237815601f403f8713060a1c5a117c08100fe477210ec0ab063e01f403f878d060a1ea20f4c0ab0f5a1cd403e807b030306dc0c041c1824a04320dac00b16150556040807d237102ae18e92ef0e263b6c3a5406f863a01ba047c7511fea12a2037c715059617b404782cb015616fc2e085f301f2035404780ab1fea1e3c190806f05961d448a58fe702aa0dbc0d3852d107e20645ab88aa8157023c03782cb046e08d438a86f723ce17cc2b9856d01560dbc52e81558386130a055d0770d062edc081812f094a1b72047ca0700de0b2c36d8253011e48ac90e80bf018203e40e0874e811f452c190822f00de0b2c1a881e9011e3f9c1bb8ed11faa161c4ea823f1521023e7a38cdf1e6a11f43b286b90ce23b8c7f3892d257a1a9c47c840b02420e4c6c2812d1edd01be16583510bae18bc3f2904b0642281c117806f0cf6452ca3c808f027e382c6fa8e031bde320413f80650eca1aec379839f0abe0f140008155015608740da8dd8873f096c032827f11ee24bc2cb815507ae0efc91381b50155023e33d822f073e452c4a189a9119e259c11f847d011e3b441ed922b01f23cca1cfd14b045e0e7c4b488d10786023a1cfd14b045e0e7c46288d7078616cc7ba8f770b0e4fb4466922b03d10e7e04783c312722d5c087422f8f9608ba1cec877140a06f455640098a5a34ec74e8e9f194638e40048e9a872f40ac4fb438d85f2072c750837f9fce23621bec0e118210d367f3893482ab04fc0aa42b994b63f7c4b34113a496044c307429b817e435213ec0631a2109ce0908125104909be1e783d1005e2302135d0a10795090e4e38ae082f7425c254410580ee01342544015863e0c840e58243091637dc00a851f1ff6042c59391bb04de06b48a7800b02f612e490e852304e60ad42f9934704d6086c1be857d053617dc00681050a1509ae6bb827c84870c840e584b9002a090c19081cb164e148c90e8381079607bc18f8d771fce24a2121c01522320c840e58523164e36ec90e84b9063e00b4081848d069a05cc25483211fce0be4121417b86420ad418f9176802b0c8415a8b2703960c7c1bf80150a3e3fea00ac31f06422c9c15a837f03960e341cb839d1fce12e458e82b9073e09ac00a801d079603ec0e381a1039612e40b090971a6612a43f986052049005607d81c701862c9c375817b002a040c1e5816082f700ac017812b0796329410f817a873f072c25c8b27056a09ec12a801b005e1bac1e582f91e210e761909120872f0c840e58523072d0e6e2c1858710c50e6613d930704610e5e1909131071a0c7c59382b506fe072c6dd8fe7229e090c25c8380857334744ea424386420ae418f84b9163a090c25c84a702f62c72121cfff13aa090c536438d871a0e0413b8d74871b0c841c3c4b903950e0619082f886ff2e6ca3880fb0f750df631792e486f70484455437791f2161c49642eb85d610a21bac4ff200a50f214cc2991c950c5e0dc831686e33a1c84e436d8c4e0e5a1b5c7ef11d620121b3d02b07ce0f848008b6a86c7074c747825b1cfe3a0c2578dbe86c3371c5dd814d1a7d0d4e02c913e866b0e4c18cd1f10a910c567f388d482ef515c0bb9010862746c407580dd16a90c0e7f3874885a709fc0eb921a854b2c9c15242c79612100a162c0511bd247cc1d381dd1e82496c03541eb8a6207aa156d08707260e54090886883f70cbc4158357055e07ea154c6290c72428c6bb424ba0a2092a152c19d1bf507760ee8cba85470df4633426181a20982089c113028d0a8601287868537172c6074289973222ea141cdf31a3509b611489c284c3034c5f4412984be4d02087c22d021e218c2d7826112d204a449c4261904200444b185af118a098418e895d128e024409093408253231416b90a9249207bca3f813a821f08b44b787570ea62084130895d023e25a42d6810f12be04a4a2986370b4637e42fe85f907160e641c6840d0b421e2432093110cb617941f6819b118a0ab433f410f92de17d413689690b5a09844ae85d70506258430e896912de1904271810f2376149c297937d0aa6259c9a183ad0d8a4d1a141c7990972258a136c82103de1cba130c82104c2257c8f98a231bc509860949313093e07bc1c58556845b25941168fdf14b108b6542822d13f225941308a8309724ed453842619fc62592116c839063a273a0fdc2d526b21e6c3fa82f10886063c95841eb8c5234f42a941d1991a1db20d9d08b0635058e42184bc821f19042718a170b4102c66d583e31b3101861e993cf0a66153a02dc6290c761e3c34f83790d1101161e1858b15a500d64a08edb107900ce59c832d1489002e27c8061006a18ac14a800b00663fea003cd9d000e344a005c00b098100ce0d3822c801700d419c8d370c5602c461982df1ca2172402280d501ea24cc27c82950d0606c402d84b900c206946058c8d00661e2c242860f0afe47d426b821b04f62f943f48003168e348c0f584b5081e002c5b84033806a018427c8e51097234dc19c85c9008a035402d80b10c560a54341893301ea30cc16f81a51422302c29c938705f6035c31e851108160c7c852824f024e05843969165244a00cc592810f022904e6010859d026b421c2c880c8821f) (ReplayFast.packedGroup 6 0x18240a1849921be12040838229044a40649af81011b6e4f8c2f98e4d1826035c13e8041045e13943ce836311e901060e5824b06d6063c05483eb00823d6479f825b19e9010696683d906e601045ac40a9818a10fc1ef83d717c62fdc2af80a8818b0aec15f825b018a0f9467342bf9e9e0f9460442bb97f20f9479d427d8396074c6ee824b06d6086479e8cf304b63d5a10cc3df07ae30e20e9c1cb0f3a2f0c764815d03a5059e04e82c5064502ae31586271fce22cc30188e9284a154485a8167015617b42f58225043102ae31586270c2200447f388b30b5202ac0f7827d08b20aec7f382bf0e1a2c5215fc4890a5e4974065897485771fd44c841678c0650942a8854f11d2027468f8d151d260c8a04ec1670c4e02720b3c33507f20e9c1d280110eb20aec72686a9063a0d7419b8167057e0fb401585ed27c617cc2a685c5059f03e43de42bb867a0cec19e833f00220aec3ac86f708060b3c2f980f906b6281a201c0d50faa09842f5433d866a00441d3833c87f30e94304848f0aa20c7438a8d1486bb4cc41ae884c87db0e9c1d28e4d19161aa408b8aab066d0dce03183d9087e0dcc60092b503b2073a1f5cf1314f62fb219ac011066a4124261433d8ca6429c93443358c06153a15dc0cf01a60cf42e29264852307bc9c14219843217a406c427d8be6089c1128d7680f701ec13e41fb80f607ea136c07b10fd08f603d8290807301ec01c41cf80f641c20bac07b28ed04ae03d92b081b701ec86840ad80f64172050c4fd0a1d027600884c2808f02b42be40258c4e18f40ba809d043a0fb40ed863b04560b3479c8047260621e406d85e90faa021400b8025010604ac0e38f2d0e45011e31e821d02ea0fb404e81db1e72189c023863b04560b3411e84b900f2073c85781611726046420f8b2f014108f6313863d02ea14f404e821d0c7608ac25e851d07923c9a0edc7e5043e09b204ec21d047a161c1f58047013a07d40ed409d808e02743fa88ca813b18f410e8175013a4ecc3b18807066a25ca11ec3eb047a011c15d43eb813a18f41f58174847b027431e8175047a0fae66185bd182617c211ec63d02ea001404e8047043a2bec48c81f5100e0fac913409d8c7a05d410e809d01b64c0c27f823d0b0e26345768579111d08f631e8175013a011c11e82bb95f64f1448c423d81b640bc2d4821d0c422b720edc23d1195036e023834301b6232c71b81211019036e9d98b57127d02760ed8cc2808f189c824863d02ea011c06d83f905763a1c37b821d013a223c44588470b0e3ce41e181bf1d750276201863d02ea027438092fa813b011c201809d0c7a05d406d83f905763a1c05e86f7043a3ce403b824b083f06e40db8a18880718f40ba804701b60fe415d840d1d0e034437b821d080610c420f8435192a0e54086830f141110d6218812e883f107c10e4431885637a4204441f911e224484c887a881b069c0d49302880718f40ba804701b60fe415d80d1235e1164313831f1b820e2c74386f7043a100c44788910b0e1f4a201c21d080638a42c38aed2502286a201c21d279e2bec99483c31582129c04643f98106022400287d71c5210aa15dc63d02ea011c15d846b25f50aee15d880681b7189c3ca8ec70cea036c9308e8728960352136c6271cbd0286447878110d5011e31e817525f60fe425e851d0c7a05d423a853d07f20ebc31393032896330c43c91a1191a3f5c291831f1b820954097821d04da100c3d38047014208c400d84ec88074a3443d425597b6125412a43f987f212e493343f98c4e0fb4609831f05250fd623c93e926690fb631e818287d70e4c55343c98f2a11bc930932506ea2a721e2c6270c76330c2de851d1b4618c21dac0ad14d10df61be898f09723f7c561437d83d2189c577818311ba287a0c1d04b03d105d61da818306fa0f140ba810d073f4c9c10e417583d20e7c10e85910c4e11041e4838b072615045608a9b0e32355418f8abf0b520ce40ba43c98fa62b021e2cee104390e7e10e81e90b220e7c1e2821d261e246a1e2c21d072a16442a5439f873e24220c1c183076b08741be93291585060e1be8183043a28242c887df1439060e1be853d251a060a1cfc2ab181a411a1bec1e9191a0bdc10e837d0b220e7c10e8d4703d10e7e25c8a19131204fc0a9888a86fb263c25c8aef0af2224a117c1e91fce08bc093437795e222e45104305a51a0432117c011045e29b44fa92ff14c90bae16b8f14846f22cc4f293eb0c425112117d04b14d9087610e8fe714d908769998859097225842bc8a6483d307a47f38b0283d307a45638fdf132507a625c8af3132615e444b41ad84b6097c76a403b807646920c1cabd1fce2b149598abf0f9a0c844844181889241ba0aac8bb116e16b445f40db88ea026c17540ab94aa29b45488adb14f102061be80db196101fe1d385570a9e1df40d68f4080fb4d240ee407b9fce01ec03f812100fa060a03fc70f01561c2c3fa808100fe07bc0fa87290aa24c5439840ab8102087405581550e423f643924155843a472c76d8760815707a425c821d00fa01ec05581550e421e943e440ab815601f403d87170f4a1e7a0aac07d00f606040aa871c843b087476d822e843b08dc977821d063e1e5a11bc00b0ece08bc97780ab063e471c3bc422fa5de0c7c389421d863e08dc10e8d1d0f19)) (q (ReplayFast.packedGroup 6 0x4cac0f48aff0a5e08dc2d78040837b08b411d822f042a278c0c18a1f112606f49fe837c845f08ec1178183043a3b64423422f845a08ec117883b1542209a11dc22d111604843d9422d845a3b6c1168183129a26244c78923063e232a117d30d043908b64498183108e0e7c44542159fce2c020c1cfe70422060c0e9c4b9251a21ec76d89788307060c0e982150242209c34b831d107508562d38e37104d074e4458edb131105d62ba87be8277157c129412793e227bc2d689ec821f049c0e9813b0972043c95982b8827727cc0e984b9024f074c09d92b318ea08540938174842b085408780e6842b258c0df937f12c5049e0e981270012189c09d878f0fc237fc3818d3c8277043c4b38a730af2217a087c10f06420854117822d10c64c7c09d831f021d08b610a810f045e0c042d49053063e04ea10ac22f02eb08b44b7410f83a60854004886302ea14f4117810f277e08b676d8866842b08b4117823b042a23ea11dc22d047605d446280cb8c3614a406591e504fb12ac3cd423b845a07d43fa823b0b6625a211dc1d30fea186c32082ed047613a44b1423b897209ca0bac22f0476074c123828310c608ec13e873f045e23ec1cd85b10c36190c2f086410336159c2f1828d02e909f60e98247045e074c13e8283845a043c82487f50c06478213ec39b0a8d08ee472823b0b1e08b211dc1d30012218c1178a010b6214f430d864109c6043c71b87f503de154429389fb225a1d0c1f484c7078e46ec4fa422f847608bc30c81d2847708ec946895e8477215c71b422fa096074a10ad3b312dd074e7f381d283f74efc0fd41d38a2e21920b3c5a9217505766918cdd0fb903b6076800b157a12247f38ad912fa0b540b340ed821a3f9c56c80ed209223740a1412981d602b2076c6270c5604a47f3815d116603b409381d3072a161c2a241d39fbe26920aec1290c062182094c0e50c4e18ac09480111fce22cc5748ae50e322982094c0e50016189c31586111fce22cc9f58985268a2b62076c5290a5e2c8a072c627097502ce8348e5a815707d44f440a381ca03b2035c45100b50186564865280b74204204400f82520bb2004c00f0012004402d874d191e461c3da405b80b6018484791e680c300240d781a901a2030c02d8a370b5e4c24030877d284e28ac1914061a1ae004423c903d281900e61178c488013018416585af001200e402883228073018401c82250c76180c2a78009040a28dc13e806100120b2c0088283097900e603080090596004425e8b7d1bc60a0a004c039001e016c7eb8009146e018415e8217059a0b2c2d78011097a507403b806b003e028c357908923e6499a051c07f016616e471382250aae129c424823b042a4b2a03fcc411c46053c75c406b80c20b3400884bd283a01dc007805b1fae002429e85eb00d608942ab908f094e422404e810f0dde04fc711406b80c20b2c02d82cd002212f4a0e8077001e3f5c00485af0c76180c2a788e9094e02ac5db91f9011a0aa4273873c8073018416582cd00b600e4112863b0c06003c008927b097a435c47484788073003c02d80110aae49ec25e90d7074e11e2004c06100120b2c00881ca8013002403082cb001e4ebc0d380c3068e0af432b8c3107760b3451b85af0c5e004429e85d700d65074a12865f1ff6027c4e9803100ee074c08d84a700fe40f40b0400f8b5e004414b40098b5e28dc0308009044a4c2496e860b0aae08ac98183bb057a016c10b82cd059618bc008853d0bae12f4a0e84a7074e028c24991bb02ba41cc18d91f903a6027400f800f077a0a4477b8e2f1b5e00e4792429187760f7c11d400f877602cc42483df001d08ee00780b30f7106365e1814b172105761dd815c80130024035415d82ba063400f8adf045e02cc148415d8dde0572004c0610c76180c2a882270a9e08ec1dd82cd059616bc00884a711d2028c2498bb723f242249338d770f3a0022148cc2d07be3e72035c0110979018603585f30bda112c8ac878f00c101ae2f9806b26924e1403580890be6004420e84bd146e16bca0e865f00fe12a2035c7e105222c842f685af002212f402093ed00d64f8a148c5f30bda112c2d78011052240c42ea8297808212f2148c011074e12f20e9c6ef03a505766718c2d02ba3e72141d42523763fec24984d121924cc2072c0e50aba156c78b427da70e0a0a13ac18103521ed20c7c5ed0ca231fc327412b96ee2da431f8b7281cf4d643cd8443065e0b541aa83570fea0bc4073818f0255091e17b806e845f358c74a41438286252a0f5c22303d5059e312813f11cd050e1e38e3680fb3f9c02088b300fa26146a6904080fb01f49c9902080fb01047f38011021a0a4448a8ae5142a154416a852f0fc6182430182eb27d6277c03e805109be221c551939e820f02a406a87d50bda0a5c32840f183520c6a06bcb15124e490c01a40c58bd203fc328864f035e0a5c4eb8d1f0a0d02ae13a80f1249a155a020c0110082130a054c5c3193645ea04ec39710922e4c1f383db048e2db2020c011015602740e58c8d02ce0c8c9dc804109462e1c5479309015203141158f31059a0fd42f58849000a32dc6db87d4818b00449f182cf0be502a61d6942500223334112942113a50106055809d06464ee400881cb284a161479c8c8d02ce134431785d70c7a14f42a785570aaa) (q (ReplayFast.packedGroup 6 0x147c08c806d02ba0a0c07484b507b6339c20781b51f4103a664682292296043c6768eed1f4e03a4646822318163c4c56b818b078105761f088fd07aa33d47798f5908261a6c0ea82231e3504b6096815d07c20f5467a8ef304be3d620aec28304760f6c676825f1dd904b6096815d07ae3d44774825f19d505767af8ef504be33ea096ccf11eaa097c777411982323adc76283d71d5d046608c8eb307b63aaa08cc3e107aa3aea07bc09d021d02ce02284b900da407c869915d0a3e13f427f84e301da026c00580f7017e407c0b7873316760ebc004812d1662043c007862701662eb46468229044634f412781190912077c47982a908ba227a08cc59d00420a7c2c580c881ef011428f806d01da12e480f915d28fa434c059c0b3021d01b6076809b00da02fc07b8271085203dc022800b023103de076810f084a10b4805914b02c101b625c80ed008a13f40368c0b0ee213fc06a851f021e03dc0ae8a8d08490576097915d013903de8a580750f0610b2036c0450a3e03b408784b9001601b48ae8c0b0166452c1fd40b3825e0272036c04501da043c04d842d0f1e1a8c8af8160808b011431388790ca603b4087806d02c2115407b830905bd01b60368045191a08a42ab404580da323431390490012194c07684b90136002c29283650fe244c4022815d04364b0c059415d964a0c248bf40458012043c1d1812f0d12428c0ae80c904e6011414f406d8c4e194c07684b9191a01b46618f3907920ebc148406d991a512c43c86270ca603b408784b90136002c03683070a4a0dd41b291310162086c3f380b30562057419c824f0fd224cc09c40b1964a08c4151913e80db21e4076810f0136189c05886a302c239045068575003a0504036809e816312e40978c8d10f216a4a2586270ca603b4087809b0016003c14b900b141a03dc213802f005a05041a1824f02de09dc12280b1045604e214bcc8d0c4e194c0768291a0d642ac2924245825e08663f487a111e503de22a8bf481db069407640f39092092c07983e502a20912079c0f30432132407b421984323102079cc3507ae30f2076c09b0c4e14743298879052e112c291810f0972002c646908b055a03b442488b1000a03cc148904905720aec15e89830aee221215eca6f001d0aee4ab8fdf14250ae6155904102850a46064858b0b220a7c0bc908681db026c25c87e9262e03b2079c51d10f2112ca2586270ca6026c23a835b052103b604d84b90a3a21e422580f301da00249618bea81e712e404d82ad0c4e1474329908b10f20a5c291810f01e621242c882a8855b026c313851d0ca621e4225944b0db603e4824829185220352076c0ed1fbe2332154c9131fbe234a14bc44b01fe1dd400f429186860c8a11dcee704be339a0efc8151fe220220cfcba5099230d204dc09b033e08a4646419f8136080c25c809b0016189c0ef819f1ece489418f82e4833f08ec28e84b9021e067c84382910b22161c0648cc3053d0a4625c812f0c4e1474329908b0a4621220cfc4b9025e08ec28e819f021e0a445ba8d9907b23682148c4b9025e002c04d823b0a3a148c0cf8879089609e4087800f052e330c23a886f081a1e9c148858711023f7c416429784761474005809b0972067c43c844b04f20aa418f82968553323410d8627055a15fc293810f03de0aa415c80ed0722128215cc3f70a910ab643c844b17d5067e43c844b033d0aa600785910523349c0764277a10e0ab406490bf0b22419c62e8fb0847708ec79c8339033d08ee04d82790136002c31384b903be043c11d816104ab0ebc02c8f671f4908ee101809b81360b0404d825504ee08ea12ac627018e034427e8061076a14941af8b268477043c25c823b002e00a436d83cb04aa0ec40b0851d08f617a443c425582be424211dc2990c4e0354121943d081a42bc23d86ed04aa057c25c812f1816043c11d902305720aa41488591210d0ae6076859111090a5e005862700b610aa0e4c1c9021d09561158c8c81430584087409b8016189c04d827b052e0284a2584b904a9028600584ff01410a5e04d829704f50aa67ef8830852f12e405f800b0c4e095618f825485073d4c1ed8f4e813712e48a5809b01e7002c31383c5052d026e04d84b922960aa41d7810f01e60a0c0b083391e710aa6005862728920a5e05982308507043c8a583af02c2067e18f8134816302c4359819f16e102c60588b74826b189c5fa409b93c22a1c18f809b0642057c09a8e87038d04d625c810f2296002c313823101660adc798821324221d1ca1e8701049608ec14181350523002c693800e850703b40a18591138108ee25c812f109103ce28e80f31c7611ea11bc00b001d08bea2b8034845b189417a414f9c263a9c0a78c2c843b41b40a2848f0951085600d801d0a750846223826a83d3126489f41d39e22043a0dec58b021d060e0fa831881cf0e4c087402588ba043a007c00f1fce0842007c1d3037a003c00480e7004a223476d898a81cf060c0f480e711164ed441340e783d23b6c2d389888197032c07341838306253476d8846801f060c0078fe71441003e0078fe715e1003e7f3889503060ddc10a89e5063e2474090800e842b2a040de8fe7112a085457b87ed0fb20b5c0f4821d0dee22cc2c3822d0c422bfc3e98a031c8d08b63e78ac4842b0bec0de92c31166) (ReplayFast.packedGroup 6 0x146005801f063a03a412982a300f20144087800f00fa026c2c393c506ba0d6c9a5836480fb033c0618a37214a093c6db4079803e002c933401f83260c7418f8087003e32cc0059289021e32e403c90af07ea030404c807d10e622749f0884e8133002408780e900fa026445288710cc2076a04cc00901d208c4480814107a600243138c9921be043c005824b200604b4512407d8012189c00580e900fa003c11882dd097901f631384c5021e08c405881411932437c1e9816f0f4d01e6043810f01d2094c151807901fe01f404d858728b2497a03cc2a3003e32cc00580e904a61f5406a8a7f27d245446af8d670c9e0c9403c80e4810f002c00f8cb301d203e43ea80d514fe4fa48a883f51ace193c12982a3064a0cec0728d5f00f32df400783ef0739007e18f86db010e0c7400280b90112002c0e68099003e0314079887900f21c7c9278d491ad636c46d3859f0d5903ce04d830327660f12062c00900820f141de93390781026600b8027046207bc10380090fea0f1203ec0e9001201f2035d447095212f2027c00b009e12f202dca2503c242c41b5404f83ce058c1c986270016013c5718e8715660a4a027c3930c4e18ec07483930c4e3ce408781e702c60024005805b2606018458c900f081a37440278307094651f482a8405013a189ca3e80e91e72002c1fa80c50131013e0f3839301d2189c08781630016016c58c8dd12606403c817806b1e72002407983f50856452c027829d049503ce08792fb02c204641158229229603ca02dc3930c4e0024074805b094606ac4e68ecf197a085413b41ab8726079c0d580e90c4e3ce48aa805b28fa128c202905500120c1c087800b032602a41a2840d0132031404e409988160024183810f0c4e03a400585d70c2602c412b8279058e212481188b1168248f404c86770d7e0acc140827f1cd50b1e087829d944a0784096c5871091016e1c981e722aa189c02d822b0db6452c03b801b0032007414e8201064503ce096836a80b70e4c0f381ab22aa03a43138f39021e058c0078009001641ac13083f506da016c215840d035e03cc027c04f0711079e825839282c703a41c986270786122c0f382c702c600243fb84de880b413472d43c3801612f20b1c3930016058a163c62721020b1a0f3c3930012079c1e184730726002c20281630fa910165338392878717cc1c987710c4e1aa4005816315390ec616b82d505790e4e00584c284b703a451b8d86848b3b5465a825b1db908ee71b831483b70e4c91340e98dee03a416582a7209e0c940ed83550761002e0059261008a004404d823b0dee0aa4129423b80160114930801101360a8c29593530dee16a412986210aca04ce1e1810e80170114202800b193a004404d93b30721002e005800f008a04cc202823b0912138c1ba831f1b6a0b1211dc0451986094c0058133080a0a8c0078391091240fa099c0451d8e19d411d82450265101602282a3008a004404d84050c5610c41294405808a10141298011013610c63c0810e880b102c0058405001e0fbc02280110136043c1c986f7000a1a3c7d5441f83ea3272209c45b021d0f261a180e5020d0e761ce835707090e061758309206a0ac211dc2c3070217cc11d81a10642410a11dc5f30022026c237810f0bda1a0c00283c90d1e08ea0f1c4e316fa078a04dcfe70135049e7f3812681573f9c05540d79fce035a107cfe7041d05567f38154873b3f9c1ce440f9fce2cca019cfe70065056e7f3815a83cb3f9c0f244099fce4f1a201cfe721350fee7f38a9485133f9c14443f99fce2cd21fbcfe7163902ee7f380ba87db3f9c2fb43eb9fce4f6a1e4cfe70f8d0f167f3877687833f9c39b43bd9fce1f421d8cfe70f5d0e8e7f387fe873f3f9c4e2439b9fce28b21cacfe714890e467f38974870b3f9c502437d9fce2ada1bdcfe715590dde7f387c486eb3f9c43b43739fce22821b3cfe711750d967f3881886bf3f9c4ac435d9fce249a1adcfe711dd0cfe7f38936867b3f9c58b43359fce266a184cfe7148d0bd67f38b3885e33f9c55d42ed9fce27c2175cfe716350b3e7f389b8858b3f9c4ec42c19fce238215fcfe713dd0af67f3894485773f9c42942b99fce20fa158cfe7117d0ab67f388328553161c08742a39fce26cc76d88b6852f3f9c49a89310b5a24da148ce571f3a13247cb42838916003a13bc2e50c1d091600a939684770e4c7b74219a3d6003a0efc4d9001d06d67fd800e831724ec4ed415d9f8e10e404a4139836e04842ca40ed85f23dd2074c5bd0bd902ce953810e81370dec38d406d80562172022c10f01da02cc036816100da02cc022851f09fa13fc076810f0972456c8b4935710920e5c1b383e707c22eea036c04509fa13fc36d806d05322eb2036c0e9191a08a436d914b016601b402280ed021e12e404d862722be402c8ad89172092088c525802f070a4d5c2bd824f02720862074cc8d0452452c059806d01da043c25c809b025a03a40ae88fd03163d7c77a8cfb036a1a6c11181d51e4106d603680ed082206d47e4418b80da026c08780b301da12d41eb81b517b90576074810f01da02cc8a58c8d045204b4036804509c612e404d800b001e3ebc7d184b502ba0f0c889892f122e24aa0aec5910b0e0aa42f885bd222624ba074c4b90136043c07680b322963234114812d008a))))) (q (q (q (ReplayFast.packedGroup 6 0x84e10a81ed01fe03f400d821283fb07f47fb42158466130a109c0c1074a0dbc961821b161e466c3158d3c80d3006c02c83a719fe07b4a2483a509860014034847b0892111c2258dd50afa41ec0ef82130f9600c410a8ff5048609140b184a728510916018831d1456071c17c810b176d090e0f684c30672006c1d38c7319fe451202cc09b02d6006c04d838b00b20266204806da44e0a8a02cc01b063e02ec121401b803611b4261401b8132013402c870100360c7c1618398803707b404c91590496006c02b804d00b200643808147048a087c03642458f9608065f28220803702641d6809b07521c0400581ed000a499c81e9187048a007400c801b04020c0418f9416848b11641c582450506077c1f4823b8632105420f409984ee1c040f68459071645646ea829d08ea004404d8cbd1d9e29341518279063e08ec09681df0e82026213cc2a3066e376c13c812c853b07b48ac8dd504ee1c0400584590716499c818918700aa026c65e8ecf149a077c5a482a304f314ac11d86b50a9109de23784c284eb129c5db424b8afa17a45924245854608ee295854925da107a110c403047507b6122822104963d6c0f6424b84960914005825b85623b6c167424b84960914129822108b20e2c0de81ed067a0e9c1bd85af06e61dfc1ae424b88b22432122c2450012092c11084591fea094412d800b027e09d451c8153115909d613a8edb113109d62bc90b9065e212a12dc2a90016096c12ecb110af222d212dc25b1db6226a12dc4e903c21462122c2211eb6383442082450a12116412d904905ee128c8448627230e172c59481df09e214545868e0884b708847ad824504b60974125824504423d6c5948e0d1082128c8c393c903bd097612e824b04423d6c4208245000a189c1da837109463fd4844840501620c7c42882931ffa455409f8dc484bb09141108f5b04b6092c4208459000a0cbc1938b290c4e0ed42518ff5080a02c418f81c9250200d212dca3b055228d2125c2450442092c7ad825b1345092e1258ff504a30bdc503424b8442092c12880090016116412d8951134e13a4627425b8552092a128c00905522652125c2450442265c4d5800b135e13a422c8247189e254a122c2450bae08840de816b08ee0e9c4cf42458bae08840de816b08ee0e9c58285790391090e80882be844312e4129822103d908ce17c806c844306f400883a706fa11641c582a3095a4bb4141851d03bd07b612982a9013501b625385231fea2edc8c684b9000a148c2538ff5176e085404d816b03da11bc036814683db3fd45db91f903da01b467f8144842b00441d38de683db108c2968366829b12e41108f75029a04cc129414d840e129c6c2814d0a3a457428f8f811eea3a840c9814b184251e4705414d840e07b4610814d042a402c7508f750a46089e0c98f8083db44c40f64221a79e453c805915d018251f4610814d829a3a841038215894e05446c2414d9f063df410384a3094e077c6c284c9029a394c8cf8e0a840f13041d5863a83cf11248c441db893a32720e6c28303bd043e1df810e835b0f5408741ab87b6043a0d4c3d9021d064e1ee810e831f0f8c087418987ce043a0c0c3df021d05d61f0810e82e70f5c087417187ca043a0b7c461021d05ae2c8810e82d313142034163898a05c20b0c4c5069105062628172801f136c007413b89ba003a096c4df001d0466270800e820f0ff400740f382d2003a078c3ff001d03a6281800e81cb140400740c582d6003a05cc00b090d02be0048ece80ab004402a40a980162faa04ec00b18d102660428180810f0a9c189407da12a043a03cc1a90311016e005874e80ab0024261404f821e1644474809a80832664129402f848a00bc6638259199d00be0d6825c804f03e47fa8027045618ec3028029a88e12a2013cff501f2511c25c8077229647ac00e8ad527c5007e7a48e4909923d2a005c00b009d005e125810e8017002c00f92fa8017002c31383928017002c00f80e9002e183430584050be60c7416680290456089c31d855101e6009c8af80788053002c00f80a90be60c740148251048500a600f85f3059a03a400b860d080a0b8c17080290c7608cc0178bb71ba2041c06280f2805f015402092148053007c00b82e301d2400c0148b87021e4f3c04e4029802e007c2f9860b25ba0b3405480e920d600a486d8026805341ac074915e802f016c00f802f25ee03a405485f300fa005c0148083011203cc82f863b0c1e356c214822b20d6128c1db407d859a2a74013834301e1016e00f802f25ee4ee400580410be60b340628027079209d418d402f946e007c2f9800b003e03a416682cb1ab600bc02d8221045618ec03cc37f071a072c000813b1d31016e767906a805f006c00f809f005e01460ee8428804f193c32983430fa9007e18f801f01d201449dc8e5b05c20c740138343176a02ba013c0e91cb6009c0c785e90152006c033825b0b9a3f6c00581071966294407c810f02ea3b3c02d824a80a30c7418f800b01ca0104313809b01d2094c005810f0b0e0e3200fc31f003e0d0c06880bd00f201f402893030a060f0c3138009001611e40588de904622fbc56a407d803e030c2f4818f068619543038079017a033c0c0831d0636473c11990af05f101e600f8343017a1a8c02893030a06519c03b8ff5129d) (ReplayFast.packedGroup 6 0x6c03f4083810a020c1e08e310a5901fe1d882e880eb037c06e8d7280e3343c5ae81931a2501be25c92b305ee006c031c12f009f36140278d7b279e35f40c081ab16ce3fd46c0404f82ea05cc6c08d6d1af9006e00d8db305ee01bc00d8db3008a4acc14f82f717fa03240de81d080370254038807f0972018c08e801b00d218740278bb7026e47e40da848901de12ca027c075023a12e403180bb00fe14942388ff5245612a419092370c12013c201407580c601fc292811d003612e46398cff00ea01c419080a701fa3fd407c84a914fe0a0c0778a3c81fb04744a4407f8972018c08e801b017601fc2548523050603f403a80251efe01c407740fd823a01fc25486090a4603f48ef91191dbd03f625c811d00fe12a4190840301761824027c04f093a026a03fc071038a018ca3e81c30972047400d80bb00d2128c291807f01de06d40ef91f9016a009403a91e90842026c3b482a280ff42243d5406380e212e4034861d09c6018a03ac12106e9018e034812102aa190200dc3690972047403a85250036492c8448cff064247a420180630135006e03a85250972047400d84a90c0a1824306828313fa01c405d806901de01fc111857f2552094a00dc0750a4a12e408e8ff500362122077c4f100d101fe03f818d023a06a40a88360817331446948bae80eb2a2403a40b7816e3adc7628181178102de05b819303562f1205bcbbd03123aea03ac11d0a3a01d425486050c1a211405b839701720d840c781ad177902e60a8814b171206b45c540b7823a01d4254860d0c0a211430484b90a3a08a405d8553016e026c0a5816b1c3a38b40d68e24816f154c04d816b1d8a3acc0d68eba80eb12e428e915d017251f48a5807518c202ec03880b72336177205bc14b016e321464181ab190d02e608e915d0a3a0e5c42481890356092204ec61d09e2190404bc5ad0545025609084b906420d94008809b16ae0c7415c40718972047409082ad027e01c404d832108060c8476b84b9046e0a8c8f9837502d20fbc04a862b063a404c79882b9047e37c204ac4b904a6027466d815b2112387a038c4b902420ab403893b3080501c625c83f680d30484158406382424ecc1564005894e51f405f822901824b0c2e787b10c061b6c1d68a370cbe2aac05e800502c6077c03184b9209226b42864063a8fa03041148aab0db60eb451b865f017a1ec4301800502c6077c2718c61229602fc991827b074e4b0c2e783cd04463fd412980a307f608dc1f680ef081d00161d6800528fa1b6c53e860b0c1202f4844811a800b1ec41d6824d28fa030455580f5017a452c03184b920923234002914f094614341a58af903be46445c6829080c70eb4126947d01822aac07a80bd22963fd41d382a300c6058c296837506ce0fbc0128f7880c751f407a80bd22963fd41d382830c1e1d6c29681b506ea0d9c54480251b020166703814b1d39015e7bf84c91c9d011e981930b0172033c8c440058946412471e83a5075a001430789d3064500be1d286888027006c25c801300123d6a00fc241030200ba009c01b0972007c22484a30026002c01bc4ad0125004e00d84a3003e11240f68629097221047069189002604b200fd159003607b425c801f03960da43f2401f806e006c0f686292092006c25c801f006100de00d81ed0c5200dc009d049002500de7fa81b500ba011c01b81811d6a132471f4037972e13245df4013a2b2006c0f686290972007c23b840b1f66383442087011846004c0f38d1902c604440858ff50062220c514857d008e37ac18f8311061a18ec0f4805703022d0c10f803680af2ef42578b7a806f060401b802f1b9202547528ca90516065c40940479786060475c4013803607b431484b9003e2104611915908ee0e842058fb31c1a1c0402b800503be3ff40389187017e03e464684a723f200c401e816d0202004a01ec0c5114d004e5ed832304f6086c0094031944a05ac4284013968201645b08bbf177a2ecc5d8803d03b2004a00fc01b0972002c25184ad003e04b484981de803f07b48ac8057000a007c018804680b306048d540479a3201a465e403183da006c31491590a7247e40ab84b900163fd40e584a30bae1c042ac8005019e499c0d3840b074200c40b2811717b60c8c12b83010586045402c804701f90166865875e808f301c91e901705020acc35d86b9213e19c484680971989007e00d81ed0c5212e40058a5f1fea12b48ac87e50396129c251870100ae15640028059008e033c93383a10a7200c400f82e3063e31e412781b2803f061c00585d70646095c1a3883505860e6400f821b247a03f4031901705020acc36786b719c2490467140fd97c206047864047803607b4314915900ae001402389cd00d31d046594047803607b431484b91fea45640e584a709461c0402b80052112236c307857f13a60b8c10483a1008d015e00d81ed09720ea423b84a30016499c02b9187095a077c8ac8053009a0064959824b19720824023cd1900b201a402340599ba6060404640479052208c56d882e803707b400d805907520eb467f809b22b205ac0238209136a01a616a822c808f00140238b2480b301641d3801b03da51248798c7319fe14c41d2800500d203fc07e80f903fa197c10a8213046618ac798833b20aa09345078bb704360802119c31d069d)) (q (ReplayFast.packedGroup 6 0xd9a019c00d0982010401981ef0d22094c86082a28083130400681bd008100ce155800d0982099c7ee808b08b23b7a00ac34d03f60c52006c01502da00347f48032806b402c0e64033802a00cc01a813d057100d60068033006a01b4158403580661fb41fb8034802b026c030831f002a046c073818280c3003418f803301360cfc0658314806705b4019831f010500ce0b6835b013607d4260816d057600541c2826504724e340b6800d06121304306828326e213c40649033206d00562618015001a01fc034831f013602640b5800d063e032412b80d500c202ac24480331b6a027417640338336026c006844103e2122427784f107460bb40ac8bfb065200cc26783f30b250356006831f01920184036937105d90056034800d0982005403f831f0136073415183e920ce049c68e8154819300340b682bb061225b41cf409982da0a2200ac4e300d200541fb8121256e0ba203fca8700d305b4260801500d201fc1b2835b08060ba40bf92b70962065a03fc0690136130400a81f509620612034c00d01360cfc03493aa802b00540b6831f00fe020e15d8d1d073d01fe00a83f71a3a0054006831f01360bb406582bc80db05dc1ab4061863e0ac41b382b90c3a0cb406b4015802a003404d816d098201b4030807f05760c241ca8385093a07d40c285b50bb628c203fc16d001a04e408b836680c305b4006806100fd01b603f801502da026c036808306b60cc4199816d06ca32741ad85d70132039c24d8c9d00ca032420d823b08721b42064c065086604a204cc0e70631020e036807f002a026c260808306ea07d40c282e70306132c2788f7b05b60b6420885ff0d1a4b5a041c0150136020c0c68015013605cc0ed40838136039c04d877f03560672036c0150136020c036800d05e2039c04d407f802a003404d803505e2020c073807e8107003419f81f5013501fe036809a806b00d404d807f098100d60b6835b027a0d9200ac09b0982005401a808301320a8c06480d508124dc40c240d582d64f0a064c00d02da03ba04cc00d067e187414b8642810700d40b68015001a020c1ad833f06ca0d5430e9035054e190c0b3835c8107005401a82a3013605b429584c1001a327c1c0807fa6e20a0c9c64035806a05b400a800d01361274030c35b01be0cfa01ac015013605ac0d581730132026c01a9353167e16a41f49067054500d601a800d098205b404d81e30a2a032201ac16d001a3fa200ac00d02da0c7c00a81ab1fd2026c0b5816d001a00d417a82c3264a079428d82ea806b0c7c04d816b006a05b485c8061150e0e543f6836680c305b41b987ed073500d61fc90b905864c9401a403386520cac006809b02da00cc22081f103ee02ac08f81ce802b05b4006831f00ca005415c810f1fd2003418f82ed04ae4dc400682ed098218740b6839f013601840e682a307d2497c8de864506aa0d5c0f884f312d5018600682ed0c3a4d6a00ac16d002a347415d4015801a05b418f8fe907ee130403080150edd01860b6800d063e0d1a006c00d00c20fdc090807e80c305b4191400d82da1304005806104a6003466d813301d901862618061068631aa030c4c1034e18ac798831f012237a40b6806103620dfc04182370672035403980bf08e240e421286a304e901860d3806106820c2c1518091098237a40b684c3046e0ce4039814d2242420a0a6c16d0122020c73d8e9b1bae167c88a8ea280c318ac04884c11bd20a54030915b098608dc28f851d00e63a6474e8425035605320d3c16d05f106763e982a2831b107c18c418585064cfa0b6c01b0985035e3c482a28177094c1f6905281570abc0dd8358812b0cdc09640918b76025400580910176404204ac09502da0a8c11b8489012202ac11b8c8907ed02ae0488d1d06e90256151809105f60614055839b06ba0254155809b01ae07bc11f8b07034d02ae04882a3046e02ac64e848919120d92055c2370546024411f91d327ee0c940558fed0b4a0ddc1c283f10652098c97181f32581061600d816d81220bec10787b2815716a42d5819c812b2d5c1ae409182da02ac0c28237063a02441ae837302720e6a048c16d0156061411b831d036606340488094836702ac18e8185046e05b4005837d193a0dec0d98374830b070c0c2816d01560d941ba82a307de444c18e874309c60aec12982872441070e0c2800b06cd06ce4918384830b06140b68edb062a04e41af40d58c560ce43a380d5068219420c2c31d015502460dc81211c6e02440c240ab836600d40559027057906ce162816d0582002c15f801b073e488419282ab004a470c2f385a9037a06768ed825281570b140b682c1001608dc15f803508be0ec417381ef01560a8c0ce81a7a586094a0cec5ab160e09642f2416d863e05b415c419782ae138c0da418d80160dfc05d8727041d05b60908e37057905a68c4806114bd058e0b18181035630720b1c2271841056e09b8c1703263da209bc1ad031e3062007c12d1aa6003a08dc391083e1fd208bc2b1055a07ec15d4115833a3462088ce5d1f9e13247e4410196e236ac0c08d9c81fb311c2648c4c81df0bd491083088113022409640df865e0c5202bc0571ef103760858d1881930bac1cd80cb0669029e6d38daf099234c2037d24b001d006e18e806f0035024618a80910721025671b82ac8037) (q (ReplayFast.packedGroup 6 0x320e2c3b50019070e00d91208377006c18b41b78d1200320d9c01b054906c600d836a82f305e40064131826200320d3ce0d0019069600d89ad0019067e00d81e0833b006c8aa40a9815200320cdc01b2011065e00d82b70019065600d8afc831b006c3af4185803624ea0c1c01b15cd05fe79c800c82f7006c3564177803628920b6cc0b001905a600d8b2682cf006c4284161803620d20afc69f0019056600d82b482ab006c1494153803620020a6c01b0ff9050e00d92da827b006c9e84139a6160032094cb090019049e43c800c824740bc006411f80360c8a08dc6390019045e314800c822b189c00641138036207a088c01b1465043e00d8854821b006c0a1410b80360d1a084c01b05a1041e00d83448203006c0e340e380362902070c63b001902d600d88ec80f7006c4ad4075803628fa02cc01b145d00ee00d8836800736ac001801b00b2367401d8b7102e2041a02cc3bb0006040201dc0590007012c1118d610452355c0ea803b1ae60a046d5914b000601d412f90151b5a017c89e86d50ab248c46ce405f807e097c352909f0cc61aec0fc816b0da50166006801b008a00ec6b98b7100be038c6d5810102e2365c9e7837922ba453c2ac8a0d1b5230c46d68d8b0bb608f201dc00d009600ec25c822b16e236ac05a810102e2402c6cb83790cb900ee006804b043e35841128d570076199483a80e103aa08ac02c9089028e2a248458187005636a46c5807b051a10ec88b8639016a044c6d2855927210166025821f1ac208946ab803b0cca41d40ea822b1a261bc46c5839701f6016201dc01b01c2012c1158b711b5600ec08081079b2e453c068927b21120e5a070c01b009608ac5b880e10396351205ac101001a2dc402580b51ae6038c6d5863902e2402c6cb8da5279e34f4a24857504361f2c6d68d571ad2176c90c40b5801a36ac02580b50c52041c1158b7102e234f46cb4107843e012a06fc01b18a502d6025822b01bd01be006822903d5001e003882480b3006c8c54057a3f22a24037404b801a015c02c80b5034a006c02581cb1d39015e083804b80b230740a88c651b02012c08481d321a6402c8fc906d00ae03440da93570795041e0a48e9c80b30034083947900b236040d2810728f201646c084bd094e3daca2380c11f0205cc1358f70820f003407a80fd00ee51f400e8f6b0972041c7b88207079d041e0b98f8081fb006c0e540ef82de2ae204dc0d10182034c224809a806b457401a40ed803628bc4ce813f02a6228a073c00d00360e1a004c4b90019001e00380090b4e0432004c01b001a00240038143061e0432004c987000e15e40864007801a0114003898705aa22241744007800e006c0a181b71db604849fe893d00120c7c4644009801a00249d5897c800f006c0738143036e3b6c090812f000e25fc09985b1037a0652003c00d003604bc02280ef02922c9c28f852301da024469281ab000d03be00d81431a9205ac4be94491192260415585ad1a723e546a540ed80360034593851f0a4602446d0816b0fc225f2048d14f20160f2c00e83830dd602440ef40e79db6260a06fc1011b562dc49e781711b2d035e64a808d02e6035635e8b5e819300343138261261502ce646800c804b042c0be8161020e109a00dc025003612f2012c00d05ee0092017c02f001902ae0098f1d10910096190802481331f940064025801a02640128ff5002612e40558f1d108242245e440258166009400684b9048e234c4928579102d009600680b301324acc9e784a70972175c06483a7004a3dc40278163226251e402c40c9801a026425c80c90197247c4668579102103261c5816b019630dc49040b3801a4acc04c84a709720d4412380c920920e9c313804f016604842c4816f1f0206f448688b4816704842c48875016622f2064c00d048e4acc04c84a709720d4402780c90242003464681c90b12032e0b78f808193048445493b3106102ee0158c99180902ae00692b304a100960558413004a2492055c8c711fe15e4404409d9d96003204dca7f0399026600682f72566412464686050c060c8404c809b06de0c742a784a920ae334c34a89bc813700348248605059200a400683212092180c30292b305ee12a42a7869519a6301204cc00d2092181417b92b3097240341e8809921fe0b2c420817b03a5026600684b91376412430292b305ee05ec36f40979dda3bd40d68ef28123402c1e58089005a0452044c0890116024404b817101fa2eaa04bcfa909923962048c18902ea067a045c08b031205d461c408b989a05c47d640898172317c0c78110810b0214020c16300823dd2042cc211832004c0b14083863e0daa03fd3cf1ada3d840c78f6480db265c27489ae80c31d1441a87fd02461672020c1891ee100ce0b9817118310056149816922724622008c00d001211da006c01502da0c7c04184c3001a0054019863d063e004402081270c3a0faa020c0330c7a130c0068011065a2a0496180ba8067003400a825b02be024200ac16d002a0aec76d835e802b00342618011002a00cc0128041069900ce019800d09860044030837d03f60e4200ac01500c20034261801106ca0d9c04b91c2802b018400684c3002204e400a406180660244030833e80d30214044406182720ac2019c06100660882030c055001900ce01980418272) (ReplayFast.packedGroup 6 0x9405d851114be018c5448c8f0142129c01c40638b1a456a01cc283095200d4016d47d01ed009603e80bb0a22042c01286090c1a128c252924b091e0a0c246802d09ca00e48a58083141e05040b0820b01ad00e60458848805b018c0418a0f041602640e98f9c804b02ec0168025007201b405b807583720582036c02d004a00e403e853901761444a3c80712296020c000857d00da01ac8cd8ddb02c24bec0dc8363029900e62ac807d0176042c01c80712296014c0418001010a15f404c806d8db60134a3e80bf017a03044e68dfd0ba100e603680b6804b01f405d851102162fd406080d12112009401c84a728fa0e5c70a814f0312144c5dc403980d6018a012c07d20162fd406890890182073405d851109ca00e4209818500ea12a40358025011101d6253947d109206243dc40399d8638ac0df81ba805b01f4016858d079d00b605d810b013e12a401c80b700da072c0168c3f02a23672016c513005a0544620406d80da144c7ce80591f2101b67c78f9b030230aa01cc0bb021651e4038947d2296014c04180bf0182016c2e880d9007202140368f9903563e42036c51109d201b44f58aa100e9027e05d851102161abc25380a100e201ac029914b010602fc060805b0ba2036401c809e81b3054c0e580a30f46389c09f816f09d226da05dc0bb00120632066c44717e900de22480368177002405d80ed019a18740e98644819b06d40ab822e8177138c076861d0c8902ce52f8ec9179e01ba056c0210361024604885b1015a16cc4d840ad8b520c0402a80910b66268446893ab024220ba048c0ad0ac6157430d8559012218fc17784b7090612240ed8e2515123f02048c2d50c360bcc04884ab0c8902460488529223502b604882a90a52186c0998568812316cc0568111015a16c42d98090815b0b5430d90070ac2479413e860081230154071406f89ca2aba000c06f000100160028000810f057c00040838446000203ec11b000101c6115800080c3087c000405384520002027c21b000100b601681ab03122db2016c0ad16e9000e0ac80fd008a021c0e181170012013c01683af0ee23d9c89881690a3e02440418ded00c201f457c800300a62a2a001c25500050186000811701fa0024027802d075e070c0b4851f012201140ac821f01f615f42bf81010ba2182429b80cd18b5000e022807d0ba2000c18f8398800737ac097824f00c207ac2ce800300e22bd40958189015b064c6d0408783424512030c12f1da61fa46c88d8d1ade000c6868d8f088617641428199010e02b2016c00101fa070c0b4851f0122020c004812f008a05642ac802d0142088c1158229215603d42be876b173617445a4831b25f6018404fc085013302640ba81731f1d02667c581ab1f1102167878ce51dca0e3c7a6406380c602140ba818f185d021661581711f35018e7c58c2503123e3202cc1ab0302313200fc01f004100b60d9914b005a0282027c04f001204c43be81b6809f000480681788097171c22981268083049c22580a88067112c09340018002026402a803328f242240a380bb019e0b0c36f402da016453c00cc089027500060198147005a0064015908901a202f4067814921161abc0b6804101c2045c10b85d307a6012c18f809f0001012e06c81531af10006019908901a2051c01680e1022e0f4c0b680cf0056085c84581490d5e2a2492591f900821b7c1538195063e30140f7929100662a2492581190a5a00045d0816127be068a020d47900670264019804f0406015403180b3010a012c020829b00b1012e019804f0406015413783d101be08d2020c163009604dc02081e0810b02cc03184bd0066013c1018055017e030436f83d100fe012c042815a8167018c25e804f006602cc02a921d0cf648ac8a580f915d604f46478edf009603bc0f281de809f00cc04c8a370aae3014027873a80b301fc36f404f842e02fca3e40338066013c946810c809f01640198063232e0c12019c03300c603f2019c099006619ec08487511fea03fc0278e9702e63a82027c099006619ec084875101fe3fd40278e0102e6382a027c03302121d4404c814b009d03fe70180ff1d31042604c80330cf6012c0f28f7502ea04220f2c1ab035a382c7508f6f0296129c02741099c063da474c84a701ff052c6be4033976e0c1c3db8033009605d45e44033976e0c1c3db80991ada00cc5e440598166016203dc0bf0335016603d80590132018c07681bf026604244d382a91d4203fc7ba40ef81da11dc077804a821304cc09f8e031b8603fe80683d080f7026403180b304ba26ba02cc059016601ea02cc09900c602cc09f807500b2409c946810d050604cc0ed8e0280ff03fc084406383ca07b402280630cf60f4431a807f1829018e004806303da09a40228e031ec604f4342814b1d31018e004806283db00240978045009e07ae444804784e60cbc02341e58012081a0f1cff51f2507867b4947d1831077e7b98f770c7e3d8a0edd00b22be077a0ecc0d11a3105560aa80d10151062e436841302de21d20c2c18b030a25da0e9c4e509e203b2041c1170a71006e00d808280c3006c030401580360052023c01b078d00c600d8030801b011c00640af815e00320e8d2ff0019009e013800c808b01140064135826a00320e7c2990019062e00d818a8397006c83941c7881a)))) (q (q (ReplayFast.packedGroup 6 0x4002807d0022082c6b6900b279e457c1e882e3003100460028011002a297c00e40158022028425380e700fa3cc407b40118022001442081e700820044420800501ce005401084a70072005c0cf81bd02cd008600880051082079c073800d007612a40d38013004e067c0a1816703a64aa200ac0e7001a47e406e80150951004666d802101ce47e40168010804300140058a5f004235b480593cf01110086002800b14be039c0088021016e017400980279d923b042648e42804300140058a5f00aa067c0bb81d302660aa47e040118016015400280e70072005c0cf82a902ed001600281cd077200040da80c501ce009c01080330022005c86f817d00470c7c01181b10622196400f4011883a004420b4033801a12b42544021800a07341dc80e7004206d2013c005039a0ee40da80e70136008605084a723f203da002c0e7000a114c04d80e508ae02dc0a1819f026602447e28fbf03123112002c00d004e04b40028c8f0a1a00841dc8479153e0282010c3b907d2000407380f103ba210405b8143033e4e9c0bd4005801a009c09683b907d2000418f806901ce04540058a89004237a40198de3074e23a41028017000a059c0cf817b0c9a04cc0de85ab1f8900ce005800d022a101403480e703d208c404e80b702ce067c0bd863302ed009e000831f001a01a406280f3061a4914286812300f204540059003004242940f48231013a0bfc0c14021a2be039c5898056803b074c01b400d801203f430284a500120a0c2518001001a297c00e8021042200ec01c801702ee0aa418f81d3033e06c46a8804f03ea000a010c01d05061814004800d14be123c251860d0142402c16f801983b2006200ec0330c0a00740418d51019e03440068071004e016c2e982830012297c30682df091a0084200815d030e182425180530aa6452c0e4818b012e02cc7908f5f014609b2019c01d01a2181401384a3001a0a0c24680210802002430682df2296129424180d702ae133403781210f41009e00e8009004d0076038914b001212342518001003a03e46b293e303ba078a010c48d0506128c0398424803b18148a584a51846128c10e860900a6154c03880090106354421685f319b6035c0e4806a801b181425280090506128c304800b1e620074006914b00a6020c2a9857f00b20084611812901ae0724019842500d7062c59b403383ce00ca02cc6090c0a007400680830afe128c029855322963cc400584a50012033c0e380d703923f340c58841166d00863048605003a020c2bf800905064624054401d8c0a18340bf804b05bd00363028f310016129400484a30142005c01d8031109100160008a2b20521942001ceeb17aa06a477840018002001408f4001803a011407e816d022a00840018bf500024a3c027802d122d001600e80030042002c08a8e3d040607fc988800d02aa182472d800500d203a46384057814200b625380148043034c06881070271005603680f68007005400e81151206016402683b3005a000c2ac800b008a3cc48a580530db63184a3e806b0106128c253819d0a72015c82a8c7904f6055c010803100ea01dc2ce828f05fa3b4c09082ef103901de065816b11bd01d6005827b008a045403a80cb02d6249446e80b480eb0b5c2ce828f05fa3b4c71a812105de20ba02cc01d022a005401680031e62129c02c806d8026212202cc01d022a3cc4016806b002a129c00180f6802b00b400e800b008a045402c806b20d6210400a806d050608640cb842f0ada4f62036c01d008a002c02c802d00d641ac00180170afa16dc11881ef006205dc92f817a80d70074025813480b300b400e80030ab2002c022811500e2452c02980831aa241540108059019211fa010c27b004206c4031ccb11cf23a441c78e6880b3007408a802d0106354482a8053229601c4001855900160114031803102ea39d46568e8d1cca01647404063803a0454016808300a6452c03880030ab2002c0229055006239bc73e8e611d12329c02cd08d04fe075c02f40578c164954507402d803a05b40bf800b008a00b402b84a700b202ac07e80f680b30074005811528fa02fc05e819a80af00740bf80570142452c216402d805a129c02c402d803a04540168283043210144818cbd07663b3c04a8b2505ca073c3079257034900b600e800b008a11dc07e806302da05fc08a8015017a071c016800b008a11dc07e80a1229632540c581c91f5d018e1c58059803a05fc02b80a10016011408a8155001a0a0c074807b00d5003600e811502aa011400a81af0019015e00e800b008a032414d85cf034900ee8f980108073297c0e98fc11f6206a462840258506402c01281cc806f00dc02c8fbb0312310201bcfcf18a2064c7e0402588a6402c049401d803a02ec28880fc803b009401c80f900ee00748a98ff50ea2086401b80bb09ca00ec02b4027804e210202bceb91d9205cc7584039806e009405d8039094e004c424805723f2017405380b902a213947644039804a00e405d803b837e06e401d810f0d2e044a01cc07d019a005a01bc02500fa02ec2888a5f191e11241418bf5006e01ac00b8075017614440128a5f050600dc03e844917ea323c03580171ffa015439c810b1c2a06fc0dc8177037600ec85485431c1d009605d8511004a297c6478283007251f4035403980fa) (ReplayFast.packedGroup 5 0xc0028117001a00042548015229e0de406380191a7a0eb44e9856e8033003400184a9002a453c060947d1caa00d4008800f01ce32f40a28d19072e000c00480e7031621240c48dd2802f00340028117010e07a200ac00d000612a400a802f0009005600680030952003c0738cbd0d1e051407b8005022e003402689d1000a020c3b54013801200c40564011800a003c008801300aa003400184a9197a051407385f30bd601c42df826b01ed004e0008de900a100460078003001a000418f84a921ce09c2007c009000600ec073800d095208447fa800f197a0514016400f801a000c25480051fea084400780e708d611cc3a08e330059003e0018005022e002401d80e7001a000417d84770536102c18f8de9032212a4108835300fe019c7fa801301022c7c453802b049e007c0d88d491d2239a46588e850086106416940038012039c0068001094e000c9ae817d0092126400780a1002e004400a80dd0032461c01181cc8033005407384a700064d74024800f002e0284006849902fa38c40048001038a08c418f87cb003e06c200ac00326ba0124253800f014205f408180090002499c42081dd08550046001935d0092129c00780a101a2037404d400f8006040c80583cb22b6073406880dc8007001408184a7023a0024006878f002209ac001875100e2452c041842d001e0054004800102ee4eac00d4003800a045c008826b094e1e3c000800d063e07a400480e70142005c0bb801b03ea000c420803120da377a001c005022e0024253878f01ce0044135801702ee000400d81f5001a0c7c0f48103001607740a18093039a13c40014011800a129c000831f02060024060944720b200448a9844b088a35942be842b00c24f8a00ac021003100460028103094e0024050900b0096456c0448024800b0024002801500e2004200ac00d011d00460028053229600441e88001004e067c00a81331de633d47ac825f0035009e0028053229600441e880e7005200cc7328e8d1d6e32b4041802680670014029914b00220f44073800105f606ac6548e631d162f6401f825f0bbe020c738820d050207541698a630dfe405473f840b1d6a2d3475e4029800a014c8a5801107a2039c75d8e911cd232c40418e7902660e3a010c0532296039c0108e651d1a3adc65680279cea0a040ea805f16b50086029914b01ce05d40d58ca91d56398c745803f04be129c2ef8083011a1b3c1408e708033014c8a580e71d8a3aec7488e691962390c03281ad086603ac75984a728fa020c06a80bd28f239e43539189050219c46e780da802b06f4154816700aa05da008c005001a0304a3e8028800b)) (q (ReplayFast.packedGroup 4 0x45c004800f108202dc05080bd019e003413880170362007c923824e8023003c05e8003001a0412007c0210db6001408b800d00060054254802128fa02fc8a5807100322664000831f06a606446f48011001e039c453802b049e004c01180250036398c0d58e64804b008c0088005002a266400680030952045c000831f06a600848a580711bd20644453802b28fa02fc12780130032003c0738e8d03563a2a00dc011000a00544cc800d000612a408b8001063e0d4c010914b00e237a40c888a7005651f405f824f0026102c07382fb003619cc35892bd05a6328200dc0190022001400a8999001a000c254811700020c7c1a98021229601c46f48191114e00ac4e9947d017e093c00980e70036422463c803d001246240418559213e44f46de40238002003400180150322001408b8de90952229c01580210022266418f8353229601c4a3e80bf049e004c041855901ce018a010c019001a000c00a84a9000a045c4cc8001063e0d4c008800f0012039c05b8177006206c40fa8ef51de6064c5eb401b8032003400180150952001408b899900020c7c1a981911bd2004400780e7018e034c06080df114e51f4138802b016e093c0094019801a000c00a84a9000a045c4cc8001063e06446f48011229e031c06080df13a651f42b780b0802b) (q (ReplayFast.packedGroup 3 0x1c092810d0012052c8f28004801300040038125021a0d5c0008047000f410471b80058002001a001c003000a0004820810c800b000402281d10609000e0008125021a01140e881c08003003c068826b001e00040098003063e0652001c0130022003c0688009001a002c001926701422a7c049801d0399000e002800300120034000831f1bd212a40ee8061167a16dc5584013801e030c0018005022e00340008013002a37a40c884a9114e274c2f681650c1e0a8495740158026005400280550022003c05e81170012039c0069267014a028405b80af06a606c497b801e802b0c7c000401380020c7c00880e7000a) (ReplayFast.packedGroup 0 0x2001c00188890002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32799 : (runProg 6 (evenMask 217) (s32799,get4 s32799 0) p32799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h43 h46 h54 h61 h64 h76 h78 h84 h90 h91 h94 h100 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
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
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s32799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4732,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z902 84),(R Z5597 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1919,(R Z6827 u116 116),Z1919,Z1919⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7249 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5016 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5695 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),(R Z6907 u28 28),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3386,Z7429,Z3386,Z3386⟩⟩,⟨⟨Z387,Z5263,Z387,Z387⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5835,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2441,Z7038,Z2441,Z2441⟩,⟨Z3825,(R Z7590 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5469 u91 91) u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),Z6752,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),(R Z7132 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4392,(R (R Z7761 u28 28) u116 116),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4954 u78 78) u91 91) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1002 84),Z5630,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,(R (R Z6846 u28 28) u116 116),Z1957,Z1957⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7273,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z5040 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),Z5714,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6934,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3491,(R (R Z7451 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z5293,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5857 u117 117),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2489,Z7056,Z2489,Z2489⟩,⟨(R Z4091 u78 78),(R Z7625 u116 116),(R Z4091 u78 78),(R Z4091 u78 78)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5495 u91 91) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,(R Z6769 u28 28),Z1743,Z1743⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7156 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4446,Z7797,Z4446,Z4446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4978 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R Z5647 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1996 7),Z6866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7302,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5208 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),(R Z5764 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z6965,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3551,(R Z7477 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u43 Z509 43),(R Z5424 u91 91),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1594,Z6716,Z1594,Z1594⟩,⟨Z2570,Z7075,Z2570,Z2570⟩,⟨Z4216,Z7672,Z4216,Z4216⟩⟩,⟨⟨Z782,Z5514,Z782,Z782⟩,⟨Z1771,Z6788,Z1771,Z1771⟩,⟨Z2858,Z7191,Z2858,Z2858⟩,⟨Z4524,(R Z7830 u116 116),Z4524,Z4524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4998 u78 78) u100 100) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5670 u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2047,Z6890,Z2047,Z2047⟩,⟨Z3326,Z7403,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),Z5233,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5782,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2347 u125 125),Z7003,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3689,(R Z7520 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z623,(R (R Z5446 u91 91) u100 100),Z623,Z623⟩,⟨Z1637,Z6733,Z1637,Z1637⟩,⟨Z2626,Z7102,Z2626,Z2626⟩,⟨(R Z4339 u91 91),(R Z7733 u28 28),(R Z4339 u91 91),(R Z4339 u91 91)⟩⟩,⟨⟨(R u65 Z847 65),Z5550,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z6809,Z1830,Z1830⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7214,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4926 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z5609,Z917,Z917⟩,⟨(R Z1923 u117 117),Z6832,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),(R Z7254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5020 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5699 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6916,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3443,Z7436,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z415 65),Z5269,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1474 94),Z5841,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R Z2450 u107 107),Z7042,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3966,(R (R Z7595 u28 28) u116 116),Z3966,Z3966⟩⟩,⟨⟨(R u7 Z707 7),(R Z5481 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6756,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,Z7138,Z2671,Z2671⟩,⟨Z4403,Z7769,Z4403,Z4403⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4959 u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1010 84),(R Z5634 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6850,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3046 121),Z7280,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5044 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,Z5730,Z1184,Z1184⟩,⟨(R (R Z2187 u110 110) u122 122),Z6939,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3505,(R Z7459 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u26 Z459 26),Z5297,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1555,Z5861,Z1555,Z1555⟩,⟨(R u57 Z2509 57),Z7060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4099 u78 78),(R Z7633 u28 28),(R Z4099 u78 78),(R Z4099 u78 78)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5499 u91 91) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z6773,Z1756,Z1756⟩,⟨Z2825,Z7164,Z2825,Z2825⟩,⟨(R Z4455 u117 117),Z7803,(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4984 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5653 u100 100),Z1049,Z1049⟩,⟨(R u71 Z2012 71),Z6871,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3255,Z7344,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z327 71),(R Z5212 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1225 84),Z5768,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,⟨Z3633,(R Z7486 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5432 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1602 u91 91),Z6720,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7080 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4248,Z7699,Z4248,Z4248⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5522 u100 100),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1803,Z6793,Z1803,Z1803⟩,⟨Z2869,Z7195,Z2869,Z2869⟩,⟨Z4559,(R Z7835 u116 116),Z4559,Z4559⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5002 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z5683 u100 100) u117 117),Z1103,Z1103⟩,⟨Z2058,Z6894,Z2058,Z2058⟩,⟨Z3353,(R Z7409 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),Z5237,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5786,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2407 43),Z7010,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3696,Z7541,Z3696,Z3696⟩⟩,⟨⟨Z641,(R (R (R Z5450 u91 91) u100 100) u117 117),Z641,Z641⟩,⟨(R u94 Z1644 94),Z6739,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2637 u179 179),Z7113,(R Z2637 u179 179),(R Z2637 u179 179)⟩,⟨(R Z4344 u91 91),(R Z7741 u28 28),(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩,⟨⟨(R u65 Z854 65),Z5575,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6813,Z1871,Z1871⟩,⟨Z2914,(R Z7225 u116 116),Z2914,Z2914⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4931 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R Z5613 u117 117),Z943,Z943⟩,⟨Z1931,(R Z6837 u116 116),Z1931,Z1931⟩,⟨Z3018,Z7258,Z3018,Z3018⟩⟩,⟨⟨Z267,(R (R Z5032 u78 78) u117 117),Z267,Z267⟩,⟨(R u7 Z1149 7),(R (R Z5703 u100 100) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z6922 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3449,(R Z7442 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z424 65),(R Z5273 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1481 94),Z5846,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2454,Z7047,Z2454,Z2454⟩,⟨(R (R Z4064 u78 78) u91 91),Z7604,(R (R Z4064 u78 78) u91 91),(R (R Z4064 u78 78) u91 91)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5486 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,Z6761,Z1723,Z1723⟩,⟨Z2678,Z7144,Z2678,Z2678⟩,⟨Z4411,Z7779,Z4411,Z4411⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4963 u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5638,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6855,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7293,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5048 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),Z5740,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R u43 Z2210 43) u44 44) u171 171),(R Z6944 u116 116),(R (R (R u43 Z2210 43) u44 44) u171 171),(R (R (R u43 Z2210 43) u44 44) u171 171)⟩,⟨Z3521,Z7465,Z3521,Z3521⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5308 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1562,Z5867,Z1562,Z1562⟩,⟨(R u121 Z2535 121),(R Z7066 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4107 u78 78) u117 117),(R Z7645 u28 28),(R (R Z4107 u78 78) u117 117),(R (R Z4107 u78 78) u117 117)⟩⟩,⟨⟨Z758,(R (R Z5503 u91 91) u117 117),Z758,Z758⟩,⟨(R Z1760 u100 100),Z6780,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2830,(R Z7172 u116 116),Z2830,Z2830⟩,⟨(R Z4472 u100 100),(R Z7815 u116 116),(R Z4472 u100 100),(R Z4472 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4988 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),(R (R Z5659 u100 100) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2019 71),(R Z6881 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7359 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5218 u91 91) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,Z5773,Z1232,Z1232⟩,⟨Z2332,Z6986,Z2332,Z2332⟩,⟨Z3644,(R Z7502 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z557 12),(R Z5437 u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1606,Z6724,Z1606,Z1606⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7085 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R Z4320 u91 91),Z7707,(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5528 u100 100) u117 117),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6799,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2875 u117 117),(R Z7200 u116 116),(R Z2875 u117 117),(R Z2875 u117 117)⟩,⟨Z4584,(R Z7848 u116 116),Z4584,Z4584⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5007 u78 78),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u94 Z1110 94),(R Z5687 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2071,(R Z6899 u116 116),Z2071,Z2071⟩,⟨Z3373,Z7416,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),Z5246,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5821,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u43 Z2413 43),Z7017,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3757,Z7549,Z3757,Z3757⟩⟩,⟨⟨(R Z649 u78 78),(R Z5454 u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1659,Z6743,Z1659,Z1659⟩,⟨Z2656,Z7121,Z2656,Z2656⟩,⟨(R (R Z4356 u91 91) u117 117),(R Z7749 u28 28),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨(R u26 Z873 26),Z5586,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1885,Z6818,Z1885,Z1885⟩,⟨(R (R Z2929 u116 116) u128 128),Z7232,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4935 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),Z5625,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6841 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3022 57),Z7267,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z271,(R Z5036 u78 78),Z271,Z271⟩,⟨(R u71 Z1165 71),(R Z5707 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z6927,Z2145,Z2145⟩,⟨Z3472,(R Z7446 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z431 65),Z5287,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,Z5851,Z1490,Z1490⟩,⟨(R (R (R Z2479 u44 44) u64 64) u176 176),Z7052,(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z2479 u44 44) u64 64) u176 176)⟩,⟨(R (R Z4074 u78 78) u100 100),Z7615,(R (R Z4074 u78 78) u100 100),(R (R Z4074 u78 78) u100 100)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5490 u91 91) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1730,Z6765,Z1730,Z1730⟩,⟨(R Z2689 u20 20),(R Z7150 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4420,Z7788,Z4420,Z4420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4967 u78 78) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5642,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6860,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u108 Z3107 108),(R Z7297 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5053 u78 78) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),Z5751,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2280 108),Z6954,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3546,Z7471,Z3546,Z3546⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),(R (R Z5419 u91 91) u100 100),(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨Z1578,Z5872,Z1578,Z1578⟩,⟨(R u121 Z2548 121),Z7071,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4196 u91 91),Z7659,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩,⟨⟨(R u12 Z771 12),(R Z5508 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1764 u100 100),Z6784,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2849,Z7179,Z2849,Z2849⟩,⟨(R Z4486 u100 100),Z7822,(R Z4486 u100 100),(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4994 u78 78) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5666 u100 100),Z1077,Z1077⟩,⟨Z2030,Z6886,Z2030,Z2030⟩,⟨Z3319,Z7372,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z335 7),Z5222,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5777,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6994 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3663,(R Z7510 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z609,(R Z5441 u91 91),Z609,Z609⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6729 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z7094,Z2613,Z2613⟩,⟨(R (R Z4324 u91 91) u100 100),(R Z7716 u116 116),(R (R Z4324 u91 91) u100 100),(R (R Z4324 u91 91) u100 100)⟩⟩,⟨⟨(R u1 Z823 1),Z5540,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z6805,Z1822,Z1822⟩,⟨Z2884,(R Z7205 u28 28),Z2884,Z2884⟩,Z4644⟩⟩,⟨⟨⟨Z194,(R Z5011 u78 78),Z194,Z194⟩,⟨(R u94 Z1119 94),(R Z5691 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2078 u100 100),Z6903,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3380,(R Z7421 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z367 71),(R Z5256 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5827,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2430,(R Z7025 u116 116),Z2430,Z2430⟩,⟨Z3818,(R Z7568 u28 28),Z3818,Z3818⟩⟩,⟨⟨Z654,(R Z5465 u91 91),Z654,Z654⟩,⟨(R u65 Z1689 65),Z6748,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),(R Z7128 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4371,(R Z7754 u28 28),Z4371,Z4371⟩⟩,⟨⟨(R Z887 u20 20),(R Z5592 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,Z6822,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z7241,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4716 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4922 u78 78) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),Z5598,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1920 u117 117),Z6828,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R Z7250 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5017 u78 78) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5696 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z6910,Z2083,Z2083⟩,⟨Z3388,Z7431,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),Z5265,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5837,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2443,Z7039,Z2443,Z2443⟩,⟨Z3854,(R Z7591 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5470 u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),Z6753,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z7134 u28 28),Z2667,Z2667⟩,⟨Z4396,(R (R Z7766 u28 28) u116 116),Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4955 u78 78) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),Z5631,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1963,(R Z6847 u28 28),Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z7275,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z296,(R Z5041 u78 78),Z296,Z296⟩,⟨(R u71 Z1174 71),Z5715,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2164 108),(R Z6936 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3498,(R Z7452 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z453 12),(R Z5294 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u94 (R (R Z1547 u78 78) u90 90) 94),(R Z5858 u117 117),(R u94 (R (R Z1547 u78 78) u90 90) 94),(R u94 (R (R Z1547 u78 78) u90 90) 94)⟩,⟨(R u108 Z2498 108),Z7057,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R Z4092 u78 78),Z7626,(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5496 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z6770,Z1744,Z1744⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7157,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4450,Z7798,Z4450,Z4450⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4979 u78 78) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1041,(R Z5648 u117 117),Z1041,Z1041⟩,⟨(R u7 Z1997 7),(R Z6867 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7305 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5209 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1221 84),Z5765,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z6972 u28 28),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3611,Z7480,Z3611,Z3611⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5426 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1595,Z6717,Z1595,Z1595⟩,⟨Z2576,Z7076,Z2576,Z2576⟩,⟨Z4224,(R Z7676 u116 116),Z4224,Z4224⟩⟩,⟨⟨Z794,Z5516,Z794,Z794⟩,⟨(R u43 Z1773 43),Z6790,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2859,(R Z7192 u28 28),Z2859,Z2859⟩,⟨(R Z4540 u117 117),Z7831,(R Z4540 u117 117),(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4999 u78 78) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5671 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2052,(R Z6891 u28 28),Z2052,Z2052⟩,⟨Z3327,Z7404,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z340 7),Z5234,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5783 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,Z7006,Z2401,Z2401⟩,⟨Z3690,(R (R Z7529 u28 28) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z625,(R (R Z5447 u91 91) u100 100),Z625,Z625⟩,⟨Z1638,Z6735,Z1638,Z1638⟩,⟨Z2632,Z7106,Z2632,Z2632⟩,⟨(R Z4340 u91 91),(R Z7734 u28 28),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩,⟨⟨(R u65 Z849 65),Z5563,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z6810,Z1831,Z1831⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7216,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4927 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),Z5610,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,Z6833,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,(R Z5029 u78 78),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5700 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6917,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3445,Z7437,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z418 65),Z5270,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1475 94),Z5842,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2451,(R Z7043 u28 28),Z2451,Z2451⟩,⟨(R Z4055 u78 78),(R Z7596 u28 28),(R Z4055 u78 78),(R Z4055 u78 78)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5482 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z6757,Z1712,Z1712⟩,⟨Z2672,Z7140,Z2672,Z2672⟩,⟨Z4404,Z7771,Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4960 u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),Z5635,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6851,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3055 121),Z7284,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5045 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,(R Z5734 u117 117),Z1197,Z1197⟩,⟨(R u43 Z2202 43),Z6940,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3506,Z7461,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5299 u117 117),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1556,Z5862,Z1556,Z1556⟩,⟨(R u57 Z2512 57),Z7061,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4103 u78 78),Z7634,(R Z4103 u78 78),(R Z4103 u78 78)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5500 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z6774,Z1757,Z1757⟩,⟨Z2826,(R Z7165 u116 116),Z2826,Z2826⟩,⟨Z4458,(R Z7806 u116 116),Z4458,Z4458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4985 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1060,(R Z5655 u100 100),Z1060,Z1060⟩,⟨(R u71 Z2013 71),(R Z6872 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3256,(R Z7355 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z328 71),(R Z5214 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1226 84),(R Z5770 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6980 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3635,(R Z7488 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u12 Z547 12),(R Z5433 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1603,(R Z6721 u28 28),Z1603,Z1603⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7081,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4315 u91 91),Z7702,(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5524 u100 100),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6794,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2872 u117 117),Z7196,(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨Z4570,(R Z7840 u116 116),Z4570,Z4570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5004 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 Z1104 94),(R Z5684 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2059,Z6895,Z2059,Z2059⟩,⟨Z3357,Z7411,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z344 7),Z5240,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5787,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2408 43),Z7011,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3750,Z7543,Z3750,Z3750⟩⟩,⟨⟨Z644,(R (R Z5451 u91 91) u100 100),Z644,Z644⟩,⟨(R u94 Z1646 94),Z6740,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2651,(R Z7116 u116 116),Z2651,Z2651⟩,⟨(R Z4348 u91 91),(R Z7743 u28 28),(R Z4348 u91 91),(R Z4348 u91 91)⟩⟩,⟨⟨(R u65 Z856 65),Z5580,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,Z6815,Z1873,Z1873⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7226,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4932 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5614,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1937,Z6838,Z1937,Z1937⟩,⟨(R u57 Z3019 57),Z7262,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z268,(R Z5033 u78 78),Z268,Z268⟩,⟨(R u71 Z1158 71),(R (R Z5704 u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6923,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3469,Z7443,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z427 65),Z5274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R Z5847 u117 117),Z1484,Z1484⟩,⟨Z2463,Z7048,Z2463,Z2463⟩,⟨(R Z4067 u78 78),(R Z7610 u116 116),(R Z4067 u78 78),(R Z4067 u78 78)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5487 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z6762 u116 116),Z1724,Z1724⟩,⟨Z2680,Z7145,Z2680,Z2680⟩,⟨Z4412,(R Z7780 u116 116),Z4412,Z4412⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4964 u78 78) u91 91),Z35,Z35⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5639 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6856,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7294,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5049 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),Z5741,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R u43 Z2212 43) u44 44) u171 171),Z6950,(R (R (R u43 Z2212 43) u44 44) u171 171),(R (R (R u43 Z2212 43) u44 44) u171 171)⟩,⟨Z3522,(R Z7466 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5309 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1563,Z5868,Z1563,Z1563⟩,⟨(R u121 Z2541 121),Z7067,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4108 u78 78) u117 117),(R Z7647 u28 28),(R (R Z4108 u78 78) u117 117),(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5504 u91 91) u117 117),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1761 u100 100),Z6781,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2836,Z7173,Z2836,Z2836⟩,⟨(R Z4474 u100 100),Z7818,(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4989 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R Z5660 u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2021 71),(R Z6883 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7360 u28 28) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5219 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5774,Z1235,Z1235⟩,⟨Z2334,Z6987,Z2334,Z2334⟩,⟨Z3645,Z7503,Z3645,Z3645⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R Z5438 u91 91),(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140)⟩,⟨Z1614,Z6725,Z1614,Z1614⟩,⟨(R (R Z2610 u116 116) u122 122),Z7087,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R (R Z4321 u91 91) u100 100),(R Z7710 u116 116),(R (R Z4321 u91 91) u100 100),(R (R Z4321 u91 91) u100 100)⟩⟩,⟨⟨Z811,(R Z5529 u100 100),Z811,Z811⟩,⟨(R Z1817 u107 107),Z6800,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2876,Z7201,Z2876,Z2876⟩,⟨Z4624,(R Z7852 u116 116),Z4624,Z4624⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5008 u78 78) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1113 94),(R Z5688 u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2072,Z6900,Z2072,Z2072⟩,⟨Z3375,Z7417,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z364 71),(R Z5247 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5822,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u43 Z2420 43),Z7019,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3795,(R Z7550 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R Z650 u78 78),(R Z5456 u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),Z6745,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,Z7123,Z2657,Z2657⟩,⟨(R Z4359 u91 91),(R Z7751 u28 28),(R Z4359 u91 91),(R Z4359 u91 91)⟩⟩,⟨⟨(R u26 Z881 26),(R Z5588 u100 100),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1888,(R Z6819 u28 28),Z1888,Z1888⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7235,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4936 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z998 84),Z5627,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6842 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3029 57),Z7269,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z289,(R Z5037 u78 78),Z289,Z289⟩,⟨(R u71 Z1167 71),Z5709,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z6930 u116 116),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3473,(R Z7447 u28 28),Z3473,Z3473⟩⟩,⟨⟨Z436,(R Z5288 u117 117),Z436,Z436⟩,⟨(R Z1499 u125 125),Z5852,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7053,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R Z4082 u78 78),(R Z7616 u116 116),(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5492 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z6766,Z1734,Z1734⟩,⟨(R Z2691 u20 20),Z7152,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R Z4422 u100 100),(R Z7789 u116 116),(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4971 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1024,Z5644,Z1024,Z1024⟩,⟨(R u7 Z1992 7),(R Z6861 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7298,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5054 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,Z5752,Z1212,Z1212⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z6957 u116 116),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3547,(R Z7472 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z499 12),(R Z5420 u91 91),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1583,Z6713,Z1583,Z1583⟩,⟨(R Z2556 u117 117),(R Z7072 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4200,Z7660,Z4200,Z4200⟩⟩,⟨⟨Z772,(R Z5509 u100 100),Z772,Z772⟩,⟨Z1765,Z6785,Z1765,Z1765⟩,⟨Z2850,Z7185,Z2850,Z2850⟩,⟨(R Z4494 u100 100),Z7824,(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4995 u78 78) u100 100),Z87,Z87⟩,⟨Z1079,(R Z5667 u100 100),Z1079,Z1079⟩,⟨Z2041,Z6887,Z2041,Z2041⟩,⟨Z3321,(R Z7375 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),(R Z5223 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5778,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6996 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3666,Z7513,Z3666,Z3666⟩⟩,⟨⟨Z615,(R Z5442 u91 91),Z615,Z615⟩,⟨(R u94 Z1633 94),Z6730,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2619,Z7096,Z2619,Z2619⟩,⟨(R Z4328 u91 91),Z7717,(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩,⟨⟨(R u65 Z840 65),Z5541,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,Z6806,Z1824,Z1824⟩,⟨Z2885,Z7208,Z2885,Z2885⟩,Z4648⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5013 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5692 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2079 u100 100),Z6904,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3382,(R Z7424 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R Z5257 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R Z5828 u117 117),Z1447,Z1447⟩,⟨Z2431,(R Z7029 u116 116),Z2431,Z2431⟩,⟨Z3821,(R Z7578 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z657,(R Z5466 u91 91),Z657,Z657⟩,⟨(R u65 Z1692 65),Z6749,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),(R Z7129 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4372,(R Z7756 u28 28),Z4372,Z4372⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5594 u100 100) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1898,Z6823,Z1898,Z1898⟩,⟨(R u57 Z2945 57),Z7243,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4720 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4924 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),Z5606,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u117 117),(R Z6829 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),(R Z7251 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5018 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5697 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6912,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3390,(R Z7432 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),Z5266,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5838,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2448 u107 107),Z7040,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3866,(R Z7592 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5471 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),(R Z6754 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R (R Z7135 u28 28) u116 116),Z2668,Z2668⟩,⟨Z4399,(R Z7767 u28 28),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4956 u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),Z5632,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6848,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7276 u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z5042 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1175 71),Z5716,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2166 108),Z6937,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3500,Z7454,Z3500,Z3500⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z5295,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1553,(R Z5859 u117 117),Z1553,Z1553⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7058 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R Z4095 u78 78),(R Z7630 u116 116),(R Z4095 u78 78),(R Z4095 u78 78)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5497 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z6771,Z1746,Z1746⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7158,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4451,Z7800,Z4451,Z4451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4981 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,Z5650,Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z6868,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7322 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5210 u91 91) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,Z5766,Z1222,Z1222⟩,⟨Z2295,Z6973,Z2295,Z2295⟩,⟨Z3613,(R Z7481 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5429 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1600 u91 91),Z6718,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7077,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4236,(R Z7690 u28 28),Z4236,Z4236⟩⟩,⟨⟨Z804,Z5519,Z804,Z804⟩,⟨(R u43 Z1782 43),(R Z6791 u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2860,Z7193,Z2860,Z2860⟩,⟨Z4545,(R Z7832 u116 116),Z4545,Z4545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5000 u78 78) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5680 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2053,Z6892,Z2053,Z2053⟩,⟨Z3351,Z7406,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R Z5235 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5784 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u43 Z2402 43),(R Z7007 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3691,(R Z7537 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z637,(R (R Z5448 u91 91) u100 100),Z637,Z637⟩,⟨Z1640,Z6737,Z1640,Z1640⟩,⟨(R Z2634 u179 179),Z7107,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R Z4342 u91 91),(R Z7736 u28 28),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩,⟨⟨(R u65 Z851 65),Z5564,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,Z6811,Z1834,Z1834⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7217 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4929 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),Z5611,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,Z6834,Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z7256 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z261,(R Z5030 u78 78),Z261,Z261⟩,⟨(R u7 Z1146 7),(R Z5701 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6919,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3446,Z7439,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z421 65),Z5271,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1476 94),Z5844,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2452 u107 107),Z7044,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R Z4056 u78 78),Z7598,(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5483 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1717,Z6758,Z1717,Z1717⟩,⟨Z2674,Z7142,Z2674,Z2674⟩,⟨(R Z4407 u117 117),(R Z7774 u116 116),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4961 u78 78) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),Z5636,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6853,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7285 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5046 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1198,Z5736,Z1198,Z1198⟩,⟨(R u43 Z2206 43),Z6941,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3517,Z7462,Z3517,Z3517⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z5301,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1557,(R Z5864 u117 117),Z1557,Z1557⟩,⟨(R u57 Z2515 57),Z7063,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4104 u78 78),Z7636,(R Z4104 u78 78),(R Z4104 u78 78)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5501 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z6776,Z1758,Z1758⟩,⟨Z2827,Z7166,Z2827,Z2827⟩,⟨Z4463,Z7809,Z4463,Z4463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4986 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R Z5657 u100 100),Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z6875,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3257,(R Z7356 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z329 71),(R Z5216 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1227 84),Z5771,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6983,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3641,(R Z7491 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u12 Z548 12),(R Z5435 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1604 u91 91),Z6722,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2596,Z7083,Z2596,Z2596⟩,⟨(R Z4316 u91 91),(R Z7703 u116 116),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨(R Z808 u78 78),(R Z5525 u100 100),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1814 u100 100),Z6795,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2873 u117 117),Z7197,(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨Z4571,(R Z7842 u116 116),Z4571,Z4571⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5005 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5685 u100 100),Z1105,Z1105⟩,⟨Z2064,Z6896,Z2064,Z2064⟩,⟨Z3359,(R Z7413 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),Z5244,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5818,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2411,(R Z7014 u116 116),Z2411,Z2411⟩,⟨Z3754,(R Z7544 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5452 u91 91) u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1649,Z6741,Z1649,Z1649⟩,⟨Z2652,(R Z7118 u28 28),Z2652,Z2652⟩,⟨(R Z4350 u91 91),(R Z7745 u28 28),(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩,⟨⟨Z859,(R Z5582 u117 117),Z859,Z859⟩,⟨Z1874,(R Z6816 u116 116),Z1874,Z1874⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7227,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4933 u78 78) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),Z5615,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6839 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),(R Z7263 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z269,(R Z5034 u78 78),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5705 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u107 107),Z6924,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3470,(R Z7444 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z428 65),Z5275,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R Z5848 u117 117),Z1485,Z1485⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7050,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R Z4068 u78 78),Z7612,(R Z4068 u78 78),(R Z4068 u78 78)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5488 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z6763,Z1726,Z1726⟩,⟨Z2683,Z7146,Z2683,Z2683⟩,⟨Z4416,Z7781,Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4965 u78 78) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5640,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6857,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z7295,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5050 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R Z5748 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R u43 Z2213 43) u44 44) u171 171),Z6952,(R (R (R u43 Z2213 43) u44 44) u171 171),(R (R (R u43 Z2213 43) u44 44) u171 171)⟩,⟨Z3524,Z7468,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z5310,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1566,(R Z5869 u117 117),Z1566,Z1566⟩,⟨(R u121 Z2542 121),Z7069,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4115 u78 78),(R (R Z7650 u28 28) u116 116),(R Z4115 u78 78),(R Z4115 u78 78)⟩⟩,⟨⟨(R u12 Z764 12),(R Z5506 u91 91),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1762 u100 100),Z6782,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2847,Z7176,Z2847,Z2847⟩,⟨(R Z4476 u100 100),Z7820,(R Z4476 u100 100),(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4990 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),(R Z5661 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2022 71),Z6884,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7367,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5220 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5775 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2336,(R Z6990 u116 116),Z2336,Z2336⟩,⟨Z3649,Z7505,Z3649,Z3649⟩⟩,⟨⟨(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140),(R (R Z5439 u91 91) u117 117),(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6726,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7088,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨(R (R Z4322 u91 91) u100 100),Z7713,(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5530 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,Z6803,Z1819,Z1819⟩,⟨(R Z2877 u117 117),Z7203,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4631⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5009 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1114,(R (R Z5689 u100 100) u117 117),Z1114,Z1114⟩,⟨Z2076,Z6901,Z2076,Z2076⟩,⟨Z3376,Z7418,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z365 71),(R Z5251 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5823,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2425,(R Z7020 u116 116),Z2425,Z2425⟩,⟨Z3799,(R Z7559 u116 116),Z3799,Z3799⟩⟩,⟨⟨Z651,(R Z5462 u91 91),Z651,Z651⟩,⟨(R u1 Z1666 1),(R Z6746 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z7126 u116 116),Z2658,Z2658⟩,⟨(R Z4360 u91 91),(R (R Z7752 u28 28) u116 116),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩,⟨⟨(R u26 Z882 26),(R Z5590 u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,Z6820,Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R Z7238 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4952 u78 78) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R Z5628 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,(R Z6843 u28 28),Z1951,Z1951⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7270 u116 116),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z292,(R (R Z5038 u78 78) u117 117),Z292,Z292⟩,⟨(R u71 Z1169 71),Z5712,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6932,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3475,(R Z7448 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z440,Z5290,Z440,Z440⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5854,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u108 Z2485 108),Z7054,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨(R Z4083 u78 78),(R Z7621 u116 116),(R Z4083 u78 78),(R Z4083 u78 78)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5493 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,Z6767,Z1735,Z1735⟩,⟨(R Z2692 u20 20),Z7153,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z4424 u100 100),(R Z7794 u116 116),(R Z4424 u100 100),(R Z4424 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4972 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,Z5645,Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z6863,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,Z7299,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z320 71),(R Z5055 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),Z5762,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6960,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3548,Z7473,Z3548,Z3548⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z5421 u91 91),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1588,Z6714,Z1588,Z1588⟩,⟨Z2560,Z7073,Z2560,Z2560⟩,⟨Z4204,Z7670,Z4204,Z4204⟩⟩,⟨⟨Z774,Z5510,Z774,Z774⟩,⟨(R u43 Z1767 43),Z6786,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2856,Z7189,Z2856,Z2856⟩,⟨(R Z4504 u100 100),(R Z7825 u116 116),(R Z4504 u100 100),(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4996 u78 78) u100 100),Z88,Z88⟩,⟨Z1082,(R (R Z5668 u100 100) u117 117),Z1082,Z1082⟩,⟨Z2042,Z6888,Z2042,Z2042⟩,⟨Z3322,(R Z7390 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z337 7),Z5224,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5779 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6998 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3668,Z7515,Z3668,Z3668⟩⟩,⟨⟨Z620,(R (R Z5443 u91 91) u100 100),Z620,Z620⟩,⟨(R u94 Z1634 94),Z6731,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2620,(R Z7097 u28 28),Z2620,Z2620⟩,⟨(R Z4330 u91 91),(R Z7721 u116 116),(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩,⟨⟨(R u65 Z843 65),Z5544,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,Z6807,Z1825,Z1825⟩,⟨Z2888,Z7210,Z2888,Z2888⟩,Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5014 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5693 u100 100),Z1129,Z1129⟩,⟨Z2080,Z6905,Z2080,Z2080⟩,⟨Z3384,Z7426,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z369 71),Z5258,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1461,Z5831,Z1461,Z1461⟩,⟨Z2435,Z7030,Z2435,Z2435⟩,⟨Z3823,(R Z7588 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z663,(R Z5467 u91 91),Z663,Z663⟩,⟨(R u65 Z1694 65),Z6750,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),(R Z7130 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4376 u100 100),(R (R Z7757 u28 28) u116 116),(R Z4376 u100 100),(R Z4376 u100 100)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5595 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1899,Z6824,Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R Z7246 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4925 u78 78) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),Z5607,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1922 u117 117),Z6830,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7252 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5019 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z6915 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3441,Z7435,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z398 1),Z5267,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5839 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2449 u107 107),Z7041,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3868,(R Z7594 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z705,(R Z5472 u91 91),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6755,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R Z7136 u28 28),Z2669,Z2669⟩,⟨Z4400,(R (R Z7768 u28 28) u116 116),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4958 u78 78) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),Z5633,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1972 u110 110),Z6849,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3045 121),Z7277,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5043 u78 78) u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1182,Z5727,Z1182,Z1182⟩,⟨(R u108 Z2177 108),Z6938,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3501,Z7458,Z3501,Z3501⟩⟩,⟨⟨(R u26 Z457 26),Z5296,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1554,Z5860,Z1554,Z1554⟩,⟨Z2507,Z7059,Z2507,Z2507⟩,⟨(R Z4096 u78 78),Z7631,(R Z4096 u78 78),(R Z4096 u78 78)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5498 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z6772,Z1755,Z1755⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7161 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4452,(R Z7801 u116 116),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4983 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z5652,Z1046,Z1046⟩,⟨(R u71 Z2010 71),Z6869,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3254,(R Z7333 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z326 71),(R Z5211 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,Z5767,Z1224,Z1224⟩,⟨Z2306,Z6975,Z2306,Z2306⟩,⟨Z3632,Z7482,Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5431 u91 91) u100 100),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1601 u91 91),Z6719,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7079,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4240 u117 117),(R (R Z7695 u28 28) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5521 u100 100),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1788,Z6792,Z1788,Z1788⟩,⟨Z2868,Z7194,Z2868,Z2868⟩,⟨Z4548,Z7834,Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5001 u78 78) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5681 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2055,Z6893,Z2055,Z2055⟩,⟨Z3352,Z7408,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),Z5236,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z5785 u117 117),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2404,Z7009,Z2404,Z2404⟩,⟨Z3692,Z7539,Z3692,Z3692⟩⟩,⟨⟨Z638,(R (R Z5449 u91 91) u100 100),Z638,Z638⟩,⟨(R u94 Z1643 94),(R Z6738 u28 28),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2635 u179 179),(R Z7108 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨(R Z4343 u91 91),(R Z7738 u28 28),(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩,⟨⟨(R u65 Z853 65),Z5571,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,Z6812,Z1837,Z1837⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7220,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4930 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z5612,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,Z6836,Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7257,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z265,(R Z5031 u78 78),Z265,Z265⟩,⟨(R u7 Z1148 7),(R (R Z5702 u100 100) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3447,Z7441,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z422 65),Z5272,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1479 94),Z5845,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2453 u107 107),Z7046,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R (R Z4063 u78 78) u91 91),(R Z7603 u116 116),(R (R Z4063 u78 78) u91 91),(R (R Z4063 u78 78) u91 91)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5485 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1718,Z6759,Z1718,Z1718⟩,⟨Z2677,(R Z7143 u116 116),Z2677,Z2677⟩,⟨(R Z4408 u117 117),Z7777,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4962 u78 78) u91 91) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5637,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,(R Z6854 u116 116),Z1977,Z1977⟩,⟨Z3071,(R Z7290 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z5047 u78 78) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1202,Z5737,Z1202,Z1202⟩,⟨(R u43 Z2207 43),Z6943,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3519,Z7463,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5303 u117 117),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1560,Z5866,Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z7065,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z4106 u78 78) u117 117),(R Z7641 u116 116),(R (R Z4106 u78 78) u117 117),(R (R Z4106 u78 78) u117 117)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5502 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1759 u100 100),(R Z6777 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2828,(R Z7170 u116 116),Z2828,Z2828⟩,⟨Z4464,(R Z7810 u116 116),Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4987 u78 78) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R Z5658 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),(R Z6876 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7357 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5217 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1228,Z5772,Z1228,Z1228⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6985,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3642,Z7496,Z3642,Z3642⟩⟩,⟨⟨(R u12 Z551 12),(R Z5436 u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1605 u91 91),Z6723,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7084,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨(R Z4318 u91 91),Z7705,(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩,⟨⟨(R Z809 u76 76),(R Z5526 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6797,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2874 u117 117),Z7199,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4574 u117 117),(R Z7846 u116 116),(R Z4574 u117 117),(R Z4574 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z5006 u78 78),Z141,Z141⟩,⟨(R u94 Z1107 94),(R Z5686 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2070,Z6898,Z2070,Z2070⟩,⟨Z3372,Z7415,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),Z5245,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z5820,Z1358,Z1358⟩,⟨(R u43 Z2412 43),Z7016,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3756,Z7547,Z3756,Z3756⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5453 u91 91) u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1657 u128 128),Z6742,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2655,Z7119,Z2655,Z2655⟩,⟨(R Z4352 u91 91),(R (R Z7746 u28 28) u116 116),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩,⟨⟨Z864,Z5584,Z864,Z864⟩,⟨Z1879,Z6817,Z1879,Z1879⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7228 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4934 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),Z5616,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6840 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7265,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z270,(R Z5035 u78 78),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5706 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6925,Z2136,Z2136⟩,⟨Z3471,(R Z7445 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z430 65),Z5276,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,Z5850,Z1487,Z1487⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7051 u116 116),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R Z4071 u78 78),Z7613,(R Z4071 u78 78),(R Z4071 u78 78)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5489 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z6764,Z1729,Z1729⟩,⟨(R Z2688 u20 20),Z7147,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z4419,(R Z7785 u116 116),Z4419,Z4419⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4966 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5641,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z7296,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5052 u78 78) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1208 u20 20),Z5750,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R u43 Z2215 43) u171 171),Z6953,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3545,Z7469,Z3545,Z3545⟩⟩,⟨⟨Z493,Z5312,Z493,Z493⟩,⟨Z1574,(R Z5871 u117 117),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z7070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4116 u78 78),(R Z7658 u116 116),(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩,⟨⟨(R u12 Z770 12),(R Z5507 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1763,(R Z6783 u28 28),Z1763,Z1763⟩,⟨Z2848,(R Z7178 u28 28),Z2848,Z2848⟩,⟨(R Z4484 u100 100),(R Z7821 u116 116),(R Z4484 u100 100),(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4992 u78 78) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5664 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6885,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R Z7368 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z334,(R Z5221 u91 91),Z334,Z334⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5776,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2339,Z6991,Z2339,Z2339⟩,⟨Z3661,Z7506,Z3661,Z3661⟩⟩,⟨⟨Z599,(R Z5440 u91 91),Z599,Z599⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6728,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7090,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4323 u91 91) u100 100),Z7715,(R (R Z4323 u91 91) u100 100),(R (R Z4323 u91 91) u100 100)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5531 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,(R Z6804 u116 116),Z1821,Z1821⟩,⟨Z2878,Z7204,Z2878,Z2878⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5010 u78 78),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u94 Z1116 94),(R Z5690 u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2077 u100 100),Z6902,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3378,Z7420,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z366 71),(R Z5253 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1438 84),Z5826,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2429,Z7024,Z2429,Z2429⟩,⟨Z3800,(R Z7564 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z653,(R Z5463 u91 91),Z653,Z653⟩,⟨(R u1 Z1672 1),Z6747,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z7127,Z2659,Z2659⟩,⟨(R Z4364 u91 91),(R Z7753 u28 28),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩,⟨⟨(R u26 Z884 26),(R Z5591 u100 100),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1895,Z6821,Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z7239,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4953 u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),Z5629,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1954,(R Z6845 u28 28),Z1954,Z1954⟩,⟨(R u57 Z3031 57),Z7272,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z5039 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),(R Z5713 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6933,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3489,(R Z7450 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u26 Z446 26),Z5292,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5855,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u108 Z2487 108),Z7055,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨(R Z4084 u78 78),Z7622,(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5494 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1738,Z6768,Z1738,Z1738⟩,⟨Z2735,Z7155,Z2735,Z2735⟩,⟨Z4431,(R Z7796 u116 116),Z4431,Z4431⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4977 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z5646,Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6864,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,Z7300,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z321 71),(R Z5056 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z5763,Z1217,Z1217⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z6961 u28 28),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3550,Z7476,Z3550,Z3550⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z5423 u91 91),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1589,Z6715,Z1589,Z1589⟩,⟨Z2563,Z7074,Z2563,Z2563⟩,⟨(R Z4205 u100 100),(R Z7671 u116 116),(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩,⟨⟨(R u12 Z777 12),Z5511,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u43 Z1770 43),Z6787,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2857,Z7190,Z2857,Z2857⟩,⟨(R Z4508 u100 100),Z7826,(R Z4508 u100 100),(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4997 u78 78) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5669 u100 100),Z1088,Z1088⟩,⟨Z2044,Z6889,Z2044,Z2044⟩,⟨Z3325,Z7398,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z338 7),Z5232,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),Z5780,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6999 u28 28) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3670,Z7516,Z3670,Z3670⟩⟩,⟨⟨Z621,(R (R Z5444 u91 91) u100 100),Z621,Z621⟩,⟨(R u94 Z1635 94),Z6732,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2623,Z7100,Z2623,Z2623⟩,⟨(R Z4332 u91 91),(R Z7725 u116 116),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩,⟨⟨(R u65 Z845 65),Z5549,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R Z6808 u28 28),Z1828,Z1828⟩,⟨Z2897,(R Z7213 u116 116),Z2897,Z2897⟩,Z4655⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5015 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),Z6906,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3385,Z7427,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z370 71),Z5261,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,(R Z5833 u117 117),Z1464,Z1464⟩,⟨Z2437,Z7037,Z2437,Z2437⟩,⟨Z3824,(R Z7589 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5468 u91 91),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),Z6751,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),(R Z7131 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4384,(R Z7760 u28 28),Z4384,Z4384⟩⟩,⟨⟨Z897,(R Z5596 u100 100),Z897,Z897⟩,⟨Z1902,Z6826,Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z7247,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32799 ok32799)
