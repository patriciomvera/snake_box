import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s28800 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 6509830173) (lf 7379508371979579588652) (lf 6509830173) (lf 6509830173)) (node (lf 125907840344261) (lf 720658411603361814) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788370084) (lf 828753600967917590) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 352267) (lf 981870486713761803) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 1026932877306724404) (lf 12416589989) (lf 12416589989)) (node (lf 13893214411) (lf 720650713075810312) (lf 13893214411) (lf 13893214411)) (node (lf 132507191877809) (lf 8191291202118238208026) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 139646432886795) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 1080983764853276726) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 5903633720499123699724) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563640382) (lf 101166210547750) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407194837147) (lf 1117019159478976523) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559963) (lf 9150566957436944203852) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120901705) (lf 7010438369321756573716) (lf 8120901705) (lf 8120901705)) (node (lf 3309867) (lf 999903577860980798) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 6644080675) (lf 1116987273641377836) (lf 6644080675) (lf 6644080675)) (node (lf 5302198343) (lf 12348989528) (lf 5302198343) (lf 5302198343)) (node (lf 1071983720075411622) (lf 7231979443291280621590) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552835717) (lf 981879286095626284) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 9371927873127721943092) (lf 11745468587) (lf 11745468587)) (node (lf 1495239061920055308) (lf 855785093397463048) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007251) (lf 7305676353091263610912) (lf 2007251) (lf 2007251))) (node (node (lf 5704491029) (lf 1144016568389681163) (lf 5704491029) (lf 5704491029)) (node (lf 3691421747) (lf 1144050653250650166) (lf 3691421747) (lf 3691421747)) (node (lf 680003) (lf 8191048000041778364428) (lf 680003) (lf 680003)) (node (lf 3416479) (lf 792726999885283370) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 8486313007608072929308) (lf 15944730714125) (lf 15944730714125)) (node (lf 851282596235411612) (lf 9150593983432754987092) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6510338139) (lf 7231844334202947633172) (lf 6510338139) (lf 6510338139)) (node (lf 3408183) (lf 999907975907491910) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (node (lf 1315075282931302404) (lf 9371954890327439704108) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874311) (lf 6493884492663606050824) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973564586) (lf 1071939182068957206) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433739) (lf 1008905281637974068) (lf 1433739) (lf 1433739)) (node (lf 1351106279510409228) (lf 900822184887795766) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 882780300735184904) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 7453376406470775062560) (lf 2007221) (lf 2007221))) (node (node (lf 7822230220957683957892) (lf 1080980466318344203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387172460461703188) (lf 9371954898024021098554) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 134154714497172) (lf 828753600296828940) (lf 134154714497172) (lf 134154714497172)) (node (lf 3162383) (lf 891817192172601406) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 9371783744745506291740) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228259873) (lf 1117018066544164954) (lf 4228259873) (lf 4228259873)) (node (lf 1144037465621479582) (lf 792714905257377812) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3408193))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 8264979113515059462196) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135164195684672269221896) (lf 7010438362724686807048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203907735727) (lf 7453250302382673575962) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957257) (lf 116557561364534) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 1144024264971190326) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 5903624713299868942348) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 7305676355290286866468) (lf 2039929) (lf 2039929))) (node (node (lf 5972877321) (lf 1117015860944044039) (lf 5972877321) (lf 5972877321)) (node (lf 9002857885867424645268) (lf 8486484168583169130568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729173) (lf 855760900920426508) (lf 729173) (lf 729173)) (node (lf 3375389) (lf 7305793463174249873470) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 8486484144393913319452) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1144040764491153510) (lf 15235342531) (lf 15235342531)) (node (lf 15101313184) (lf 81370840498196) (lf 15101313184) (lf 15101313184)) (lf 3244363)))) (node (node (node (node (lf 286731) (lf 3391835) (lf 286731) (lf 286731)) (node (lf 6509830161) (lf 1026919682630123564) (lf 6509830161) (lf 6509830161)) (node (lf 125907571875973) (lf 936833392740794394) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 747680008495218710) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1400971) (lf 1035913685262712860) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 8043735278220454035508) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698537163) (lf 6493992579054663139336) (lf 14698537163) (lf 14698537163)) (node (lf 132507124760752) (lf 8781650062872800903194) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013707411) (lf 918836583665713163) (lf 12013707411) (lf 12013707411)) (node (lf 7583703085) (lf 1080987063388209206) (lf 7583703085) (lf 7583703085)) (node (lf 132505178546321) (lf 7305586270103599759372) (lf 132505178546321) (lf 132505178546321)) (node (lf 140204310257855) (lf 7305766428382346068006) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 102815008776339) (lf 1144046255204073483) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 1035953272311824460) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 6125012668180596998164) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506477) (lf 891820485338775620) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 8043681230626878980140) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 104461457227838) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243913) (lf 855766399552307222) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046280383705464964) (lf 1035922479140667403) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452195) (lf 9150593965840568942644) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 101164197281800) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 8191147090228696973344) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 981894678989979720) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 1026930678686089274) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 6125039685380314759180) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 855785096081817648) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635340) (lf 837755296490635292) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228309023) (lf 1144039663905783892) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 8191075026037589147668) (lf 8523604059) (lf 8523604059)) (node (lf 3522871) (lf 114356189331536) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 9372062976718496792620) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 5682263782215928414216) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574823) (lf 6272613645666841002010) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 1035926877187244043) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 125356808290358) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 891787499989942280) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 8781541979780278698016) (lf 991351) (lf 991351))) (node (node (lf 3691241495) (lf 1008926169741606919) (lf 3691241495) (lf 3691241495)) (node (lf 101716973740181) (lf 1144039662160953402) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376071191) (lf 747674510937079820) (lf 6376071191) (lf 6376071191)) (node (lf 3293455) (lf 936856486981271620) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 9371846795140289593372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926021586976) (lf 9372063002007264231514) (lf 175926021586976) (lf 175926021586976)) (node (lf 1843297) (lf 855765298966937620) (lf 1843297) (lf 1843297)) (lf 3522881))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 9371783757939645825076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 8191029983444245594120) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718415) (lf 8781415875692177211418) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731940489) (lf 123151745204231) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 1080976068271767606) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 6493920523659648335884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988130267224) (lf 792723700276658212) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5972959241) (lf 1144037459110920203) (lf 5972959241) (lf 5972959241)) (node (lf 11437512784544503578646) (lf 8855446071655795523656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901705) (lf 8191246158425383026700) (lf 8120901705) (lf 8120901705)) (node (lf 3490077) (lf 7674737351848366751806) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 1026943870812553244) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 9150666050922397696102) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 6493974572352735019030) (lf 1859683) (lf 1859683)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 837764092583657516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377182341) (lf 936836691275677728) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 792716003695263766) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 1116978478823964700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882275464) (lf 8855392017465150701620) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921925) (lf 747672310840082440) (lf 44535388921925) (lf 44535388921925)) (node (lf 958515) (lf 738678305724858400) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 1008908577555300359) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 131956697071670) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855378520966094717072) (lf 6272586616372495335436) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204243140798) (lf 8781505954281794551846) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6862900449933387776138) (lf 9150359765465805717532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 9372062994310682837068) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066955) (lf 7305604288900155785236) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244337) (lf 909835982286176326) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 8265096202707324796972) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278150) (lf 134703462678598) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282196226605860044872) (lf 891795195497594902) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 647179) (lf 98959670804491) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 1117018063994028084) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 7305766411889671651336) (lf 112713499443340) (lf 112713499443340)) (node (lf 1108019663920054450) (lf 101165807894560) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 99516339626117) (lf 1117002667811340360) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 8265096210403906191418) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 7674566187574735667212) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 891809489148756016) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 1008892084880850972) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251522628260181950494) (lf 9372062998708729348180) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862875) (lf 6493992585651732906004) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473723) (lf 1071978764487688286) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 981883680853508148) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 7010429355525432049672) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503521126143398363182) (lf 7453205266386399789082) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7600842271574581133446) (lf 1116991672963498036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 918844280247222326) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 936823496263729160) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 936836690403262496) (lf 8523800631) (lf 8523800631))) (node (node (lf 86871553228934) (lf 1035947767908483083) (lf 86871553228934) (lf 86871553228934)) (node (lf 103916265447589) (lf 9372026955618059157562) (lf 103916265447589) (lf 103916265447589)) (node (lf 6375923735) (lf 765688908372852748) (lf 6375923735) (lf 6375923735)) (node (lf 3490073) (lf 108864000032838) (lf 3490073) (lf 3490073))) (node (node (lf 2214846487) (lf 8265096193911231774748) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1144039664711090272) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 7674737328758622568468) (lf 53332287299617) (lf 53332287299617)) (lf 3342661))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 8265042163909842763828) (lf 15503515811) (lf 15503515811)) (node (lf 936859236700815496) (lf 693629115311538184) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856913489) (lf 101165405241370) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715081) (lf 15301263371) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 125358553333814) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 7305577262904345001996) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905708437688) (lf 891802893152731172) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1261056276323008520) (lf 131956697260144) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 16644513972) (lf 1080989268317175880) (lf 16644513972) (lf 16644513972)) (node (lf 66526963769429) (lf 999876089399148556) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 8781541996272953114686) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 9371954881531346681884) (lf 12819095703) (lf 12819095703)) (node (lf 11953868503918762827780) (lf 1103490769484300296) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15369789603) (lf 7674566193072293806102) (lf 15369789603) (lf 15369789603)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 123156108116112) (lf 1008900880973873196) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412670170696942895236) (lf 101166210785318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 891813891356016662) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 900814492534374444) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 1026940573888233524) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920104516) (lf 765686709349597192) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 7674593220167616217120) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1035930175722176523) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1117019159478976566) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 7305604284502109274124) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 999890383721447462) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 7822230220953321111580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 9150566961834990714964) (lf 12685107357) (lf 12685107357)) (node (lf 122060489244826) (lf 6051252713483388846100) (lf 122060489244826) (lf 122060489244826)) (node (lf 3473717) (lf 8781587036667273412678) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 8486484153190006341676) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 5682227753418909384712) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040681643) (lf 8191264178321450680342) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 918833285130780683) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 9371981916323250487348) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 855758702970912776) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 8191210140623480274976) (lf 958517) (lf 958517))) (node (node (lf 810733704834072708) (lf 1008922873824018516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 9150566947541339553850) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 7305649320498383061004) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244301) (lf 936845485422542896) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1116978477548355612) (lf 103914386186381) (lf 103914386186381)) (node (lf 139650796044462) (lf 9150593986731289870426) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699612367) (lf 7674593213570546450452) (lf 140202699612367) (lf 140202699612367)) (lf 3244351))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 1080962874132054068) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 666607518621007880) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194319) (lf 7453232287984164061210) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473613) (lf 109960223064118) (lf 3288473613) (lf 3288473613)) (node (lf 846771849111306380) (lf 125357747929142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 999873891047030792) (lf 14966972615) (lf 14966972615)) (node (lf 17114800375) (lf 1071944679627096096) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675913) (lf 125359358738443) (lf 1543675913) (lf 1543675913)) (node (lf 9002857885867424759972) (lf 1026937276695478344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856315682838) (lf 792710506137124876) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 3244315) (lf 122058139484248) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9372026976508780085344) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 936830092259754004) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457353))) (node (node (node (lf 900799099506311300) (lf 85765531074571) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416508069) (lf 9150485879449511854132) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 7010483398720960593928) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138960) (lf 7453376403172240179226) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14027071633) (lf 131948911968267) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1144030862041055286) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 8191020978444014092300) (lf 123709085556937) (lf 123709085556937)) (node (lf 1999036) (lf 882806693175001126) (lf 1999036) (lf 1999036))) (node (node (lf 85232590831888008332066826) (lf 139653278654590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 9150666034429723279432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120901717) (lf 5903633724897170210836) (lf 8120901717) (lf 8120901717)) (node (lf 3326247) (lf 936853183077679166) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 9150666010240467468316) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 765688910319009804) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 8781370837496880168982) (lf 1859779) (lf 1859779)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 6509830173) (lf 7822230229749414133804) (lf 6509830173) (lf 6509830173)) (node (lf 112713432342661) (lf 936831193717538838) (lf 112713432342661) (lf 112713432342661)) (node (lf 1099004218327990436) (lf 7010510428015306260502) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 614411) (lf 1008892087498440732) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 8486421107193269551156) (lf 11879620745) (lf 11879620745)) (node (lf 120410282221763) (lf 8191075019440519381000) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175186128) (lf 936833391868379162) (lf 16175186128) (lf 16175186128))) (node (node (lf 5570224147) (lf 139647305891894) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 1117012562409111606) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579089) (lf 6051207673089068548108) (lf 132505178579089) (lf 132505178579089)) (node (lf 1720444884563509310) (lf 999900283486847014) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 102814874558611) (lf 1144040758250029158) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399648939) (lf 1026943874033778764) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 7674521155976508391444) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 1071961172301643838) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 1144008871808253996) (lf 2886000675) (lf 2886000675)) (node (lf 6912811079) (lf 16443179096) (lf 6912811079) (lf 6912811079)) (node (lf 1108012517094375590) (lf 7305766419586253045782) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552966797) (lf 1008900880973791243) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 1026943872423166004) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 882806691161735176) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 7305703374689027883040) (lf 2007219) (lf 2007219))) (node (node (lf 3556941829) (lf 1144016569262653498) (lf 3556941829) (lf 3556941829)) (node (lf 3959857203) (lf 7822320309438543102010) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 693631315408535564) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 101166478983210) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 8855247889082935050268) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1035953272848695380) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 7305631310497920057364) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 8781650087062056714310) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 1315079680977813508) (lf 1035953270164340780) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 44535120453641) (lf 630578720528236552) (lf 44535120453641) (lf 44535120453641)) (node (lf 15168258218) (lf 8781650060673777647638) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695883) (lf 1008905281906409524) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 954865381221548086) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7674737322161552801800) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7674737335355692335136) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248516) (lf 1117009264881107028) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11363716796102272647188) (lf 1035953271103864890) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098995421161226388) (lf 7305658327697637818380) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211535) (lf 104465953390654) (lf 3211535) (lf 3211535))) (node (node (lf 720662262378037388) (lf 7822320292945868685340) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 21475344432) (lf 1144039664308437082) (lf 21475344432) (lf 21475344432)) (node (lf 9371954918371161129118) (lf 855785094202769428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440961))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1026922981701926964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877768) (lf 7305586267904576503816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114718439) (lf 7674611231267590848538) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 119855827861558) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 981896874993221686) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 6051198665889813790732) (lf 62127843418185) (lf 62127843418185)) (node (lf 13872496543863466164312) (lf 765702102512386084) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214764553) (lf 1117015861950873696) (lf 2214764553) (lf 2214764553)) (node (lf 34638307581975) (lf 9150566955237920948296) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288969) (lf 855760901994168332) (lf 6510288969) (lf 6510288969)) (node (lf 3391773) (lf 7674728344649111994430) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 8855419025868775440412) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 1117024664285020272) (lf 14161633475) (lf 14161633475)) (node (lf 123709957996704) (lf 1071938082557460500) (lf 123709957996704) (lf 123709957996704)) (lf 3391821)))) (node (node (node (node (lf 548875) (lf 3440987) (lf 548875) (lf 548875)) (node (lf 123705863954589) (lf 8486313016404165951532) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 134700509888538) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 6494019608349008805910) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1663115) (lf 1035913683047514123) (lf 1663115) (lf 1663115)) (node (lf 101166882275492) (lf 8265096207105371308084) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698504387) (lf 738665111585325064) (lf 14698504387) (lf 14698504387)) (node (lf 16174940336) (lf 7231862355198526914592) (lf 16174940336) (lf 16174940336))) (node (node (lf 14161191059) (lf 954865381221548043) (lf 14161191059) (lf 14161191059)) (node (lf 7583703057) (lf 1117015860944044086) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353681) (lf 675616915825278988) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773386943) (lf 855775194571587622) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407194820755) (lf 1144050653854679160) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221098) (lf 1080989268585611340) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224209946) (lf 6272586620770541846548) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522861) (lf 936856480538820676) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 9371846803936382615596) (lf 15235063971) (lf 15235063971)) (node (lf 927851487757353094) (lf 1103490773510832196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755017) (lf 8781505945485701529622) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046286980976582794) (lf 1080958476085460999) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550791339) (lf 9371954894725486215220) (lf 12550791339) (lf 12550791339)) (node (lf 114362968260804) (lf 999900281473581064) (lf 114362968260804) (lf 114362968260804)) (node (lf 1859795) (lf 792721502327144480) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 1008916276754251848) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 9150485882748046737466) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 7010483400919983849484) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 101166881636400) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 900805692213346332) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341879) (lf 8855473099850629562452) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 720657311219318804) (lf 8523604047) (lf 8523604047)) (node (lf 3359035) (lf 1071971067906162768) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 837768490630168628) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852101) (lf 5903624711100845686792) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574767) (lf 7010483408616565243930) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433759) (lf 1080962875676033076) (lf 1433759) (lf 1433759)) (node (lf 103915460059277) (lf 1035930175722176566) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 8781541966586139164680) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 7674755349754201849888) (lf 8121147447) (lf 8121147447))) (node (node (lf 253975) (lf 1008926169741606923) (lf 253975) (lf 253975)) (node (lf 103915996995749) (lf 9150620990736868098106) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973270551) (lf 8781397853597086302220) (lf 5973270551) (lf 5973270551)) (node (lf 3326223) (lf 107764488405060) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413179532) (lf 1026932875696111644) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 21475229728) (lf 1035953273654001760) (lf 21475229728) (lf 21475229728)) (node (lf 53332690018385) (lf 855765300040679444) (lf 53332690018385) (lf 53332690018385)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 7527172400960118521908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 675614717875765256) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718383) (lf 7453277323980437848090) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 123154362794038) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1117004865827602486) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 828743704692031500) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712122612) (lf 792723701350400036) (lf 16712122612) (lf 16712122612))) (node (node (lf 1261056276323024916) (lf 126459139121254) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 11437512780695877238806) (lf 9150593976835685220424) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729161) (lf 891789699013197836) (lf 729161) (lf 729161)) (node (lf 3522845) (lf 891817185730150462) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 9372063008604333998182) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 828750302432985110) (lf 15504023779) (lf 15504023779)) (lf 3539277)))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (node (lf 123156108132508) (lf 900814488306368556) (lf 123156108132508) (lf 123156108132508)) (node (lf 8412670172896167502018) (lf 134700912541728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526599) (lf 8191147084731138834454) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 1144000075715018763) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166882259080) (lf 9150539922645040398388) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388921869) (lf 747672311913824264) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 738678306798600224) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 1008908577555300363) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 136354743648310) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966672) (lf 6493947545257412608012) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203706269886) (lf 891803991590617126) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8043492070650799079562) (lf 810733698457960476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 1026940576035717204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 7674539170375017906196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 909835983359918150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 9150539918246993887276) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 999907976779907142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621361844068098120) (lf 8191246163922941165590) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 81605370723245044590002182) (lf 837768490630152203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 1144039661758300212) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968211596) (lf 7674701293364533772296) (lf 114362968211596) (lf 114362968211596)) (node (lf 2007157) (lf 999900283084193824) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 1144024265575612488) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 9150539925943575281722) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623812) (lf 720652912099065868) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326217) (lf 8191246178216592326704) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638235) (lf 125354794991644) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200551866543) (lf 1026943874973302874) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195679) (lf 7674584206371291693076) (lf 123710025195679) (lf 123710025195679)) (lf 3506491))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 1008905279020384308) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 7305577260705321746440) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361578709332299202606) (lf 7674566195271317061658) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187857) (lf 1144013269854748683) (lf 1187857) (lf 1187857)) (node (lf 846773498580123812) (lf 954873077803057206) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 999873890375893000) (lf 13893198023) (lf 13893198023)) (node (lf 974951) (lf 8781587015776552484896) (lf 974951) (lf 974951))) (node (node (lf 10134634630) (lf 1117012563684425818) (lf 10134634630) (lf 10134634630)) (node (lf 103916265447573) (lf 9372062984415078187066) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856315781190) (lf 8191120057635816423436) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3522841) (lf 1071965575314260038) (lf 3522841) (lf 3522841))) (node (node (lf 4228128799) (lf 1026937273742688284) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 9150621011627589025888) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 891794095985967124) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162439))) (node (node (node (lf 9731907717) (lf 126452897726475) (lf 9731907717) (lf 9731907717)) (node (lf 15503581351) (lf 1026930678283436084) (lf 15503581351) (lf 15503581351)) (node (lf 110514207752328) (lf 693629116385280008) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856913457) (lf 7453340374375221149722) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 126452897726518) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 1035944469373550646) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 7453151215494289850380) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712106168) (lf 828755801064947750) (lf 16712106168) (lf 16712106168))) (node (node (lf 1269787) (lf 136354743771256) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1117018065336205384) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 999876090070286348) (lf 6510288981) (lf 6510288981)) (node (lf 3211559) (lf 909831585313407038) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 1080989265364385820) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 134699301928968) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892579) (lf 720658409657204758) (lf 1892579) (lf 1892579)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 125355868733484) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 134702523793446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 101165136805910) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 918828887084204043) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994520702000933650442) (lf 8486484157588052852788) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12248998395249496195084) (lf 7305703361494888349704) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13651122103079349665842) (lf 747685504979615776) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3556941843) (lf 1080966172666970123) (lf 3556941843) (lf 3556941843)) (node (lf 16174686353) (lf 1144040757645852726) (lf 16174686353) (lf 16174686353)) (node (lf 696403) (lf 7453178237092054122508) (lf 696403) (lf 696403)) (node (lf 3227907) (lf 8781650069469870669862) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 8043591149838238384156) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9371927890719907987540) (lf 12685058221) (lf 12685058221)) (node (lf 122060489179290) (lf 6125039689778361270292) (lf 122060489179290) (lf 122060489179290)) (node (lf 3506485) (lf 999907975236354118) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 9150566939844758159404) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259987013) (lf 5903588682303826657288) (lf 57729259987013) (lf 57729259987013)) (node (lf 15235375275) (lf 936831191771381782) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 918833289358835764) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 9150666023434607001652) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 7305793433487435923464) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 855771897110446112) (lf 2040053) (lf 2040053))) (node (node (lf 954848892909928580) (lf 1035944471588290644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 29140480991253) (lf 1026943872825819194) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486509076) (lf 738667310608580620) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260685) (lf 96764003287088) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 1144000075715231772) (lf 88521223348365) (lf 88521223348365)) (node (lf 139650796044446) (lf 9371954915616207143002) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612319) (lf 747678907909849108) (lf 140202699612319) (lf 140202699612319)) (lf 3309887))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 1116991671687888948) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 5903633718300100444168) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194287) (lf 6494019610548032061466) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 109960491499574) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580074636) (lf 1035937872303685686) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 1071931485487693832) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 999887085186564128) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972877333) (lf 1035951068658057312) (lf 5972877333) (lf 5972877333)) (node (lf 9002857885867424759956) (lf 9150539933640156676168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 792710507210866700) (lf 6510288981) (lf 6510288981)) (node (lf 3277083) (lf 12348883032) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 9371900838335818137628) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 9372063005305799114848) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 8191291198819703324692) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3539273))) (node (node (node (lf 1138699) (lf 837755296490422283) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 9371846808334429126708) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 7231844327605877866504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662138928) (lf 891797394520850458) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14027202705) (lf 136348502523958) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1008926169741606966) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579145) (lf 666609717644263436) (lf 132505178579145) (lf 132505178579145)) (node (lf 2089087) (lf 891813892429758502) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897410068490) (lf 1080990363466727526) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 9372026963314640552008) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526963769417) (lf 6051207677487115059220) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 999903577189843006) (lf 3195179) (lf 3195179))) (node (node (lf 270367) (lf 9372026939125384740892) (lf 270367) (lf 270367)) (node (lf 125907840311491) (lf 792710508083281932) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 6272631657866327261206) (lf 1859747) (lf 1859747)) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 270353) (lf 8043591158634331406380) (lf 270353) (lf 270353)) (node (lf 125908377215173) (lf 765696606900404250) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788124324) (lf 7305658333195195957270) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1155211) (lf 1008892084880637963) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 8855355988668131672116) (lf 12416491657) (lf 12416491657)) (node (lf 13758980291) (lf 720650714149552136) (lf 13758980291) (lf 13758980291)) (node (lf 16175186096) (lf 8781587012478017601562) (lf 16175186096) (lf 16175186096))) (node (node (lf 10134659219) (lf 900822189115768890) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1144034160575987766) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 6272568601973985820684) (lf 132506252353737) (lf 132506252353737)) (node (lf 1720444884026638398) (lf 101166210678822) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120407060603027) (lf 1144040757645852683) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916399583387) (lf 9150593979034708475980) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 675621313871790100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 7674737355146901635140) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3228009) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 9150422824656682041388) (lf 11208532131) (lf 11208532131)) (node (lf 6912860231) (lf 909831586185822270) (lf 6912860231) (lf 6912860231)) (node (lf 1108016365720617126) (lf 855766398478565398) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6346382602072256233604) (lf 125355868651527) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234467) (lf 8486511179185817124916) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 891813890416492552) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 7674638256163890004000) (lf 2023651) (lf 2023651))) (node (node (lf 5704687637) (lf 918844284206678088) (lf 5704687637) (lf 5704687637)) (node (lf 3557187619) (lf 8043681238323460374586) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 8781343810401557757964) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 7305766430581369323562) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 9150395794262824747036) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4228341815) (lf 1080989269122482260) (lf 4228341815) (lf 4228341815)) (node (lf 8523620447) (lf 7674566191972782178324) (lf 8523620447) (lf 8523620447)) (node (lf 3473719) (lf 1071965570348154950) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 1117018063457157164) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745223) (lf 8190984947447971807240) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857051963562) (lf 6051252716781923729434) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302663) (lf 125356405587979) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 981886979388424246) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 891787498916200456) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 891800693055733792) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 1144030862645379156) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 1080989267377651770) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134154714382484) (lf 7453232280287582666764) (lf 134154714382484) (lf 134154714382484)) (node (lf 3244303) (lf 999903583229689918) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228692) (lf 8265042150715703230492) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 21475344416) (lf 9371981937213971415130) (lf 21475344416) (lf 21475344416)) (node (lf 1144037465621381278) (lf 101165002588180) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473729))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 8855274923874838855732) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 7674521149379438624776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911055) (lf 8191120065332397817882) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 119852807667723) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 1008918473160097846) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 6124985642184786214924) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264583272) (lf 765702103586127908) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5972959253) (lf 1117015860944044043) (lf 5972959253) (lf 5972959253)) (node (lf 11437260579116744491030) (lf 9371927884122838220872) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120967257) (lf 7453376395475658784780) (lf 8120967257) (lf 8120967257)) (node (lf 3440925) (lf 882809986475393086) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1144046262049292400) (lf 15235375299) (lf 15235375299)) (node (lf 123709957996704) (lf 7010456384819777716246) (lf 123709957996704) (lf 123709957996704)) (lf 3440973)))) (node (node (node (node (lf 286739) (lf 3473755) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 9150395803058917769260) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 792721503199559712) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 828759098526138390) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 1080949679992307723) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 1026937275353301044) (lf 96768164659336) (lf 96768164659336)) (node (lf 8043708269824413548682) (lf 828753600028393480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974965) (lf 7305649331493499338784) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 981886979388424203) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 1144037459110920246) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906966728) (lf 8191029985643268849676) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140204243271902) (lf 8191210143922015158310) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073901723) (lf 8043555121041219354652) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 1117018065604640844) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558295504352788506) (lf 7010456383720266088468) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 936856481612562500) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 9150503889449974857772) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 134703328460868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 882787996242837526) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980775231620) (lf 1144008871808172043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550758563) (lf 1035953270701211700) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 101164197412872) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 8781442900588476366880) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 1035937874518523976) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 9371846811632964010042) (lf 12550840499) (lf 12550840499)) (node (lf 981901281160872082) (lf 7231844329804901122060) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178761) (lf 855780692129726512) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305586188) (lf 954848888547098652) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8523341855) (lf 9150621005030519259220) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 8781370836397368541204) (lf 8523603999) (lf 8523603999)) (node (lf 3391803) (lf 122052770775128) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 900818886352879668) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 6493920521460625080328) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291535) (lf 7231844337501482516506) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695903) (lf 1080962874132037643) (lf 1695903) (lf 1695903)) (node (lf 103915728511141) (lf 1080966172666970166) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 909801898499457032) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 936836689329520672) (lf 8523800679) (lf 8523800679))) (node (node (lf 450583) (lf 125358956036103) (lf 450583) (lf 450583)) (node (lf 103915996995733) (lf 9371981919621785370682) (lf 103915996995733) (lf 103915996995733)) (node (lf 6376022087) (lf 7305676342096147333132) (lf 6376022087) (lf 6376022087)) (node (lf 3408153) (lf 936857586492899398) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1080989269927788640) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 7674728321559367811092) (lf 53332690018337) (lf 53332690018337)) (lf 3195205))) (node (node (node (lf 4899020805) (lf 3473791) (lf 4899020805) (lf 4899020805)) (node (lf 10847144912193109417990) (lf 7822320306140008218676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 5903651732698609958920) (lf 114912455598217) (lf 114912455598217)) (node (lf 9372026984762097385646) (lf 7674638252865355120666) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456909) (lf 123151745204235) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 981901273039798326) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 7010429357724455305228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905708437688) (lf 855774095059959844) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1261056275651919880) (lf 126459138850827) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11437512784544503480342) (lf 9371954905720602493000) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 991321) (lf 8781541968785162420236) (lf 991321) (lf 991321)) (node (lf 3195173) (lf 8191246185913173721150) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 8855446047466539712540) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 9372063014101892137072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 7010483406417541988374) (lf 1876195) (lf 1876195)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 1008894837821505680) (lf 954857684640120876) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7822338331541218279556) (lf 999887086058979360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526567) (lf 8781442895090918227990) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 810742494416699403) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 9371900851529957670964) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8781397851398063046664) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 828753601639006240) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1008908580441292858) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 139653278580790) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906933904) (lf 7010456379322219577356) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1148553160883421374) (lf 8191246172719034187814) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8043618172539944263818) (lf 7379508363183486566428) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 8486484175180238897236) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 693635712381304852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 936857580050448454) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 8265123224305089069100) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 114357061746768) (lf 1646665) (lf 1646665)) (node (lf 16040878283) (lf 891795196571336726) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 900818890580885556) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 8855473082258443518004) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 855758701897170952) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 7674701306558673305632) (lf 991349) (lf 991349))) (node (node (lf 117110136348821) (lf 1035940071326973963) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 9371900854828492554298) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 8191075021639542636556) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178765) (lf 891809490222497840) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 1035913683047727132) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866527) (lf 8486511200076538052698) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862863) (lf 738671708655091732) (lf 140202833862863) (lf 140202833862863)) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 125356405604404) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 7674512142180183867400) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194343) (lf 720660608680460314) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 102263641554998) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 981894675969933366) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 74773770731528) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 999887084515426336) (lf 7986798647) (lf 7986798647))) (node (node (lf 10604437638) (lf 1144034160575987723) (lf 10604437638) (lf 10604437638)) (node (lf 101716973625493) (lf 9371864833728054919240) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315781142) (lf 765688909446594572) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3162395) (lf 114361558040656) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 8486457122796149047324) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 9371981940512506298464) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 891794097059708948) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227975))) (node (node (node (lf 13490004101) (lf 774704900767711243) (lf 13490004101) (lf 13490004101)) (node (lf 1035923583015338118) (lf 8486403092794760036404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362699792520) (lf 6493974564656153624584) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129856716849) (lf 8191210137324945391642) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940553) (lf 126450682740747) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 1080980466318344246) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 7674512144379207122956) (lf 123709085573321) (lf 123709085573321)) (node (lf 3113076) (lf 828759099599880230) (lf 3113076) (lf 3113076))) (node (node (lf 50031738724379) (lf 136354743648267) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1144039663100477512) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 1071933684510949388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 936853182003937342) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 1117018062383415324) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 666609718516678668) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 8191075027137100775446) (lf 15504007363) (lf 15504007363)) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 1035922479140749356) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 936845487368699952) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846534) (lf 999900282413105174) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 95118293049477) (lf 954857688062918700) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218878664867) (lf 8855419039062914973748) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495239061920104460) (lf 792708307113869320) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023669) (lf 747685506053357600) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 1116994970222805003) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080961229026328720) (lf 1117024657037197366) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107603027) (lf 7674539165976971395084) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 7305703380186586021930) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236565) (lf 8264952078723155656732) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058205) (lf 1026943874570649684) (lf 12685058205) (lf 12685058205)) (node (lf 120410617757850) (lf 828750302298767380) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522869) (lf 108858631192646) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 1026943871886295084) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 6051162634893771505672) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761226) (lf 999881586957287446) (lf 15973761226) (lf 15973761226))) (node (node (lf 1695889) (lf 954862082686615563) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458380) (lf 9372026952319524274228) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 7674728314962298044424) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 7305793446681575456800) (lf 2007269) (lf 2007269))) (node (node (lf 954862087519248530) (lf 1035944469373550603) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1387137825643986964) (lf 8486511182484352008250) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 738667311682322444) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 1071953475720118320) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 8043618171436002656284) (lf 103914654638229) (lf 103914654638229)) (node (lf 1144019321196232862) (lf 1035953273251348570) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144037465621479630) (lf 6494019607249497178132) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3350935))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 1144013269854765108) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 6493929528659879837704) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203907735783) (lf 7010528444612839030810) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214731785) (lf 116557292929078) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1080973869248479286) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 5534689831825006821388) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 1071944679627227168) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214780937) (lf 1035951066443415563) (lf 2214780937) (lf 2214780937)) (node (lf 9002839869819446395028) (lf 9371900862525073948744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 101164465717260) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 122058139566174) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 8265123215508996046876) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1080990369707851878) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 936830093333495828) (lf 123710025113761) (lf 123710025113761)) (lf 3162443))) (node (node (node (lf 106507) (lf 900805696441352220) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 7822338320538517733428) (lf 11879637129) (lf 11879637129)) (node (lf 12175202411205714526218) (lf 7305631303900850290696) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1657386792661942320) (lf 891797395594592282) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1204243) (lf 136348770959414) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 125358956036150) (lf 16040452267) (lf 16040452267)) (node (lf 114912724066449) (lf 8781316788803793485836) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438225983) (lf 909828290939273254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421711769747) (lf 1080990361923141643) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414162721943142426) (lf 9372062992111659581512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288969) (lf 6493929535256949604372) (lf 6510288969) (lf 6510288969)) (node (lf 3244331) (lf 104460584681534) (lf 3244331) (lf 3244331))) (node (node (lf 6509830175) (lf 9372062967922403770396) (lf 6509830175) (lf 6509830175)) (node (lf 125908377182403) (lf 936825696159399948) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 6493992586751244533782) (lf 125909316706469) (lf 125909316706469)) (lf 3539285))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 794657) (lf 8264952087519248678956) (lf 794657) (lf 794657)) (node (lf 117111478853765) (lf 891797396467007514) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 747680007421476886) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 125354794778635) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 9150503893848021368884) (lf 12416589961) (lf 12416589961)) (node (lf 14698520779) (lf 6272631650169745866760) (lf 14698520779) (lf 14698520779)) (node (lf 132507124760752) (lf 84669375381530) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403094675) (lf 900822184887795723) (lf 10403094675) (lf 10403094675)) (node (lf 7583703087) (lf 125359358738486) (lf 7583703087) (lf 7583703087)) (node (lf 123709085524113) (lf 6493929530858903093260) (lf 123709085524113) (lf 123709085524113)) (node (lf 140204310388959) (lf 1071957877524906022) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120409073885339) (lf 1117024658043895920) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 9371954907919625748556) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 675621314945531924) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457325) (lf 891820484265033796) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 9371783753541599313964) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 999903578733396030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 8191210135125922136086) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7526974222789667537028) (lf 1035922481355735084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550774955) (lf 8855446060660679245876) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 936849886690279432) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 792721501253402656) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 954873081225707592) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 8265042167208377647162) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 6051252709085342334988) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 855777394668585002) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635348) (lf 9371756723147742019612) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8523341883) (lf 1117018066141511764) (lf 8523341883) (lf 8523341883)) (node (lf 6510338079) (lf 720657310145576980) (lf 6510338079) (lf 6510338079)) (node (lf 3506487) (lf 111057654448202) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 9150666019036560490540) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 5534689829625983565832) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 6125039693076896153626) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 1035926879402246196) (lf 1433735) (lf 1433735)) (node (lf 103915460059301) (lf 1008908577555300406) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 8191246156226359771144) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 891800694129475616) (lf 8121147495) (lf 8121147495))) (node (node (lf 188435) (lf 1144030862041055243) (lf 188435) (lf 188435)) (node (lf 103916265447603) (lf 1117018064396681274) (lf 103916265447603) (lf 103916265447603)) (node (lf 6376071239) (lf 8191102043237306908684) (lf 6376071239) (lf 6376071239)) (node (lf 3260687) (lf 104465953521726) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228684) (lf 1026930676672823324) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926021586976) (lf 9150666044325327929434) (lf 175926021586976) (lf 175926021586976)) (node (lf 1144036915530023070) (lf 7674701299961603538964) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3506497))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 9150422829054728552500) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614661) (lf 675614716802023432) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 765696606027989018) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 119856096297014) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 1035940071326974006) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 6272559594774731063308) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264583256) (lf 7305703376888051138596) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972860937) (lf 1144037459715145824) (lf 5972860937) (lf 5972860937)) (node (lf 11437512784544503578662) (lf 1026943873765343304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794713) (lf 891789697939456012) (lf 794713) (lf 794713)) (node (lf 3473693) (lf 882809987549134910) (lf 3473693) (lf 3473693))) (node (node (lf 12819112095) (lf 9371927859933582409756) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 1144050660095803512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101198496) (lf 8191048005539336503318) (lf 15101198496) (lf 15101198496)) (lf 3457357)))) (node (node (node (node (lf 548899) (lf 3490139) (lf 548899) (lf 548899)) (node (lf 88521290514576) (lf 9371756731943835041836) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840311429) (lf 855771897982861344) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365607) (lf 7305703369191469744150) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 42334217805837) (lf 1116978477548142603) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166211170440) (lf 8486457135990288580660) (lf 101166211170440) (lf 101166211170440)) (node (lf 1679437) (lf 7305658325498614562824) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 7674584212968361459744) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 981886982677020730) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 126459138850870) (lf 11879702701) (lf 11879702701)) (node (lf 8265082710607389065360) (lf 6125012663782550487052) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140204243271870) (lf 855775195645329446) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120409073868947) (lf 8264916049926136627228) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 9150666036628746534988) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765570287405265141786) (lf 7231817312605183361044) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211569) (lf 107759119564868) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 8043735273822407524396) (lf 12013854883) (lf 12013854883)) (node (lf 1035937878814244998) (lf 936857581996605510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621357445551800392) (lf 7453376400973216923670) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 385035) (lf 98965106638900) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 1080989266974998580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114362968260748) (lf 7231979435594699227144) (lf 114362968260748) (lf 114362968260748)) (node (lf 1728691) (lf 855785095008075808) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 1035937872303685643) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 9150503897146556252218) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 7305631306099873546252) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 855780693203468336) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397525) (lf 981870486713974812) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216705591) (lf 9150666041026793046100) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 6272631656766815633428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440955) (lf 130849266532440) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 954862082686631988) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 828743704423596040) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 7305631313796454940698) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695919) (lf 1116991671687872523) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 1116994970222805046) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 936823495189987336) (lf 14966989007) (lf 14966989007)) (node (lf 1040503) (lf 8191291205416773091360) (lf 1040503) (lf 1040503))) (node (node (lf 86871553228934) (lf 1035947770123173978) (lf 86871553228934) (lf 86871553228934)) (node (lf 99517816152213) (lf 9150666026733141884986) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376022039) (lf 7453250294686092181516) (lf 6376022039) (lf 6376022039)) (node (lf 3424537) (lf 108863999901766) (lf 3424537) (lf 3424537))) (node (node (lf 2214846491) (lf 8043735265026314502172) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1117018066946818144) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 882786896731209748) (lf 53332689952801) (lf 53332689952801)) (lf 3227973))) (node (node (node (lf 4899086345) (lf 3506559) (lf 4899086345) (lf 4899086345)) (node (lf 11745419427) (lf 8043681235024925491252) (lf 11745419427) (lf 11745419427)) (node (lf 114362699792580) (lf 6272586614173472079880) (lf 114362699792580) (lf 114362699792580)) (node (lf 1974385) (lf 8191147086930162090010) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 15301926966) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 1008922871206674486) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461164236816) (lf 7231790286609372577804) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136905708437688) (lf 855774096133701668) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1261056276323024904) (lf 131956697071623) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 16711622837) (lf 1035953272043389000) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 909804097522712588) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 891817186803892286) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 11953832472922519257092) (lf 1103489669972656136) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15369789635) (lf 7305631311597431685142) (lf 15369789635) (lf 15369789635)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 123156108132496) (lf 981879282806997036) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412634141899923931268) (lf 87968782811168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 855785094336987158) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112709673787525) (lf 94561624227851) (lf 112709673787525) (lf 112709673787525)) (node (lf 90067113590792198824411146) (lf 8265123228703135580212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 6494019600652427411464) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 7305658338692754096160) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 125356808290315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 1080990361923141686) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609772716176) (lf 7231817308207136849932) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3187075) (lf 91266445148198) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 7527082315773431414812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 8855419056655101018196) (lf 12685107373) (lf 12685107373)) (node (lf 122060489244874) (lf 8781343814799604269076) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424565) (lf 936857581124190278) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1026940573351362604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 5460866824533992112136) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878251) (lf 8781541974282720559126) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 900818886352863243) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 9150620987438333214772) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 8191210127429340741640) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 855771896036704288) (lf 958549) (lf 958549))) (node (node (lf 117110136283269) (lf 981901273039798283) (lf 117110136283269) (lf 117110136283269)) (node (lf 837768498751226002) (lf 8855419042361449857082) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762974708232082422267924) (lf 720652913172807692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3195149) (lf 8781541988576371720240) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186389) (lf 1080949679992520732) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015844126878) (lf 8855446081551400173658) (lf 105015844126878) (lf 105015844126878)) (node (lf 140202833862815) (lf 828753600833699860) (lf 140202833862815) (lf 140202833862815)) (lf 3162431))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 1035926877187260468) (lf 12148056197) (lf 12148056197)) (node (lf 57730333810761) (lf 666607517547266056) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114734831) (lf 828753601236353050) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731789) (lf 102258474139659) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123788) (lf 1008916274136809526) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 1071931485487562760) (lf 16040714443) (lf 16040714443)) (node (lf 974903) (lf 87967910264864) (lf 974903) (lf 974903))) (node (node (lf 2214780949) (lf 125359359058016) (lf 2214780949) (lf 2214780949)) (node (lf 103915996881045) (lf 8265096218100487585864) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557378146326) (lf 7305703363693911605260) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3195163) (lf 114361558171728) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 8855392004271011168284) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 9150666047623862812768) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 7674755343157132083220) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293511))) (node (node (node (lf 13490069641) (lf 810733698323546123) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 8855337974269622157364) (lf 11879637157) (lf 11879637157)) (node (lf 114362699776136) (lf 828750301493461000) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129454063665) (lf 855768598575562778) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 131950455947318) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1117009263874179126) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595529) (lf 666609716570521612) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007229) (lf 855785095410728998) (lf 2007229) (lf 2007229))) (node (node (lf 85231410240267290920763402) (lf 136354743804024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 9371981927318366765128) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 5973385289) (lf 5682272796012252938260) (lf 5973385289) (lf 5973385289)) (node (lf 3309863) (lf 8191291221909447508030) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104918) (lf 1144039660147687452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571876035) (lf 720652914045222924) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 720658410730946582) (lf 15504007331) (lf 15504007331)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 1080958476085542956) (lf 2885984291) (lf 2885984291)) (node (lf 4899528771) (lf 96764875833392) (lf 4899528771) (lf 4899528771)) (node (lf 1108016365720846502) (lf 101165136936982) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112710479093893) (lf 981879282806915083) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 9150566944242804670516) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495237412451287052) (lf 792708308187611144) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 7010528447911373914144) (lf 2007267) (lf 2007267))) (node (node (lf 3557007381) (lf 1116994971498381370) (lf 3557007381) (lf 3557007381)) (node (lf 1466419) (lf 1144046255204073526) (lf 1466419) (lf 1466419)) (node (lf 745555) (lf 693631314334793740) (lf 745555) (lf 745555)) (node (lf 3318163) (lf 792726998811541546) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 1026919681556381724) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 8855446078252865290324) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 7010483405318030360596) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 1071965570348023878) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 9150593961442522431532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852103) (lf 6272523563778688778248) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761194) (lf 82470352125974) (lf 15973761194) (lf 15973761194))) (node (node (lf 1302667) (lf 981883680853491723) (lf 1302667) (lf 1302667)) (node (lf 1351104630041640972) (lf 9372062981116543303732) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 882780299661443080) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 882793494874718240) (lf 2007253) (lf 2007253))) (node (node (lf 954862087049461892) (lf 1080980467862077524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387172460461703204) (lf 9150593969139103825978) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 134154714497220) (lf 6272640659568023879692) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326221) (lf 882809992917844030) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 9150422815860589019164) (lf 103914654638221) (lf 103914654638221)) (node (lf 139650795946142) (lf 1080989269525135450) (lf 139650795946142) (lf 139650795946142)) (node (lf 1008928926708908190) (lf 7674638249566820237332) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375425))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 8043618184630142189620) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 828744803935240200) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203907735759) (lf 7305676349792728727578) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473609) (lf 116553870131211) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 1117002666804314166) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 5682263784414951669772) (lf 1712209) (lf 1712209)) (node (lf 139654621749478) (lf 828753601907441700) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5972959255) (lf 1080987063388209163) (lf 5972959255) (lf 5972959255)) (node (lf 9002857884217955877012) (lf 8265123239698251857992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901717) (lf 7453340366678639755276) (lf 8120901717) (lf 8120901717)) (node (lf 3326235) (lf 130854232637544) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 1026940572277620764) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1117019166726881382) (lf 14161600707) (lf 14161600707)) (node (lf 15101313232) (lf 8781587009179482718228) (lf 15101313232) (lf 15101313232)) (lf 3195211))) (node (node (node (lf 221195) (lf 954848888546885643) (lf 221195) (lf 221195)) (node (lf 12416508041) (lf 8265060178308352278580) (lf 12416508041) (lf 12416508041)) (node (lf 120410416455883) (lf 7674566185375712411656) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792259289136) (lf 909811794104107034) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1812111379) (lf 139647037456438) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1035947767908483126) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353741) (lf 5682272791614206427148) (lf 132506252353741) (lf 132506252353741)) (node (lf 1720444884563640414) (lf 936849888703545382) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 102815008792731) (lf 1117019160485757030) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559979) (lf 9150539935839179931724) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967257) (lf 828744804740546580) (lf 8120967257) (lf 8120967257)) (node (lf 3260715) (lf 1071961172301512766) (lf 3260715) (lf 3260715))) (node (node (lf 270365) (lf 810742494550982700) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 999876090942701580) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788370116) (lf 738672808166719510) (lf 134155788370116) (lf 134155788370116)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p28800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c60348430a1eb1b6c3754ff787ba3fda7dcc0671f7143ae0dd90eaa1e7079483ac06520e943c62fc802ea1df04140a9c06502a543b615f87990f0f20e43c350eb81d6083a168c2d10df1053e032814ea1d3436c3be415580ca07940aa4fe98bba3fa2219c0690865439e0f485c6a17b16a485e50e583d217123bfc6570e251d6e3bf875aa1c703e428850e18d4e1c4286fc4fb09551d5639a88530ea9437603e80d9057200ec04850db90861dbc12050d98056106a86bc107005d053e0f2814ea1ab07940684fdb80923f6a3a3c6cf20d509ae02f826a81671d1c05950d381f6133406850d181f6433e26780d093530eac4d450cd86260342865c67509d51f4e3e9872c907720ec3e587c9079541be173906e8fbf21543ef50c986320342863c0f70421431601980948e3b037c262860d0e39430e076868a8e971d2c059474181661d04429872d00e143062e78fe28e3b112402d871ca17f1d040595071a0e209aa85ec5a116193fce0288ff2a0ef004405990770e311e0640a8780a17701940f981508f9f210c3e75093820a424a3ddc7bb102a1d723a1c74301653f8e05984ed1fc61d0285cc2f70d0542de85583ca852f0dd414b50b58a3e16842c450b383da0bd41de50b181020a5a853c6b5214d42be1d383c2905b21a43d6c85b0f591dfe416877ea15b1fcc3de873e8e7b1e0440a873c8ef7021407682cf0ef542ae42487c2a1531b9442cc6f5108e216c42c46e78d6a14742bc86e68e4f1c9c3fd508d8d724232853c6c50dc94126434880990b620223d5d0490f55212642588488e931d2405950a5900a207c43747f790b61fda851c6b902ae0d02850c3230681414e1e190530f55427e191833f8d720cfa84ec6cf0b4a1c0a84dc79d0f9642664288fc4a12f0ca41d78378906f03ac41b486590ce21947eb509589a2034238fc0e90e3d424e03281f1029d4236191908c8eeb210c3ba473190861cc2846c33f207a0de2840c8670f553ff60228ffc8e6f215439b506da0da0c3282ec72b0e051f5635a905c8ef70134052477790aa1dea3b8c05f21191c7e042804301491c5e3b887770e2e1c7c39687d721011d163a280b28e3b02cc3a087450e2e1c7439687d521034204038509190861f52847c777102a1f5a846c22304d5422e0f8908980ca0552843c0d100460542842c73710aa1e3a841c08b09960342840c005084d20de04281bb106d41fe416875aa0fb214c3b8475790aa1d5a83dc4d50b8d1f4e42987d2a0f302cc3ab907790aa1d0a0cac087032941d6082814ea0e71c7c3bb50718eee02cc38f87488333021c0cc506f844609a20ccc10d033141b6059878d10a61d0241bc04b01491c963928836a0d71cac3805069810e06621ddc4d90bbd0ee61dd80cb0771419e32e870e8f531afc1ff853e8e531ca43d4503da07a1eaa832c22f04621ac2831d0570ba538de71b8e050c1638d219ec11904720cf2373c5350ff61b9c393c727109d418603b8470a0bf08042ea505d8e563f5a04cc0990965416e0ba81a69faf1b1438147218e4221647eb5023a0461eaa3cac85b0f291c8e42487230f860f0a82cc0f90429410e36984230aa5175e37a85d720862162395c8650e56215e42b86f4a0af40cc40c46ed8d761bb282ac22b005d414e39587bea0a3175435b851b103640a429a504f903a1c9c3e383c4a09b1b44381504b840e0f12824c72b0f7e0f12823c7bf0f3f219c3cf50458d6e1fe63fc872310bb217437a504390b62062820c51f0b111e5e3cb83c50e461f0a81fc865207b219c3c9503b86823fe637a8ff90f2d40e61019037878a40d63e090338e42216437a50318d6a1b9a817c14d06d120fe41f869aa05b140c343502b8eca40a642587f8900f201c4338760a04f1b6438747518e4e1d42812c867100d408e43388448dd71aec37550218e461e8c1b447ff90ce1ffa80fc765203b212c3cb501b8dae159c80cc14d0aa9405e17d82aea02b1a9434f86eaa027121c255501190ca219c419500f8ba6145e424884b1035143628680bd0a2d403636883ab06cd402e35b855d0a3614ca804c227058e0aba7efc3dd1fbd401e5c68b8b0c4e2e22766d0071d8a1104766500788ae11147615005a00a333c2208cc4a00b3ffc66884451985400e186877110a61e32800c39707211ede42987b69fff115c21f8cc8885701a42154ffd80c603c403c4ffb818603240174ff990962172115c22904561ac27fbc06909a610aa7fac6d90b793fce1aa81389fe3291c1cb8b4e9fdf1a0c34582f71fdb13740684feb821614b27f4c4cf03d216fa378c6db0de1204e42988128433041409d4213843202e410946f38d761bca377c6bb0db21bba7f3c5dd099e14527f2c0f706393f8e42987ec9fc30bdc3364fdf8116134c2464fdd8d8209643024fd981160f5c7ec45c1899a01a423383d5085916f62e080cd0b793f6e03180f508da01e27ecc4a309961232130c6f50786216442d87c0849f0984127802e9faf1ad437a4fd5873e1be22c3c5871fa71bd4403886710ad3f4611682ae85770aec7e7c6f50f0e20e442f4fcd89ea141c0684fcb8e023f264228fc790ce21927e2c6b50d9215b43734fc3822a064a7e0c5650abe2e7a7dfc6b50d961b9a7dec5250a4e00ba7ddc329074a0dda7dcc22d05f209d27dbc5a11f6b147c2c34fb386120aea371c6b50dc5) (ReplayFast.packedGroup 6 0x1bd43b487e90f6a12748c484df1116178c0fc81a8a347020c03e808112da17fc30083e90472095424f88a90fd61e2c15f47e38d1e25742d8808300fa1a9c34e86c30db216644c0851b0abe40c442387e30fee127429a84df0bc61be409081b3111546862af9030a33f157c8bf51998d1e25742d89199233b121c2cb5199890e1a3c4ae85b110e601ec2cd86a70e2207b438683030d4219a437c80d1070214048b4820d0bc52fe6347895d0b6225f4291859717f21b0c36c8981233a1b9442387e32332121c49a519d8c5a24bc4b6919b880a14fa8ccc08300fa127426f85de97f31a3c4ae85b10a4616642cb86bf00fe01f404087110e1a0e8c0f686350c721ac437c8387022624640c8837b03721ed45fc86f4a32f01fc04191838a3e1632605c3a307891a7e34f863c8ecf42043b046b3854e18fa347c07f0d1e25448c189190ece1be435986bf0d7624f44c0857122f645e44458187181545ee3b586f48ecf01f4040917b072e1d9c45491958f0e0afc11c896d232317b4300518380fe02048c186f923221a4435c837d11921ecc1ce8769232745e4445519180fe020442b86f521021dac1be91790646222c1ce88c8a21f1ae4887518380fe020436086b31192443e42b832321020df2371c8590dc51a3e887888b00fe020c347858d23062042347c68f0dea460e3b59178a21f460c03f8083232245cc2c5858d127a167c34786bf0e221be41d1910f2311464603f8081102240943da88570d221acc1be86f9231f0e6448c518d854e0e2a8c5c6b31081462603f808107320dec48c5187923223248c2c32306f9460e36c89810aca1ad48c0c6c322ff2164818517d8e120e328bcc07f00fa45e28bdc07f00fa0e644459179840606a28bbc849206145d6267850b01a145ce28e858c9ceb021407580d09bcf013c0534de586ea0ec20eec1dd03ae45ca0eec1dd1bca077c73a41dd83ba07640f08de6a27f03e489f517383b6076471347d3884e1f4c03850cf83d203e4867517188aa01c28b7c5f30c7945b62c98fc28ca319c43048650a2d7041c0f181af032145a60c88195022a165a8b3c0cf0a21459635f86f8a2c7079c10b5161a23e19b2878c5fb21e141be26785c48c2f00ac084810b0866184e30986170d611df611182e706ea0a6c3be877506c641ba8afc2f50639457632b8682a2b70f841ef86b0a2b306fc37c5157899a10b28aac6a50dd9454e25d881ea2a30bd48a7c1e7076d45362ee8216a297411c1e151498cd21c328a3c5ed0bfd451632b8640a1ab019486a51438196083a8a0c0cf0a1d44fe2ee8214a27b07d41db513b86ea07640bb513983ce083a89bc2f503ea43427f6c1f51fd944d633691338be6190a898c5d109d144be32c80d0a25b1ef43bc512b87b61062894c26b001e109a88ec4dd2239449e26c8432a24b0b8430586730ca13fb61818feca247136421851218bda190a88fc5f30c4544763859106a2370c8c1bb5119899a443288bc497012535be05d80b9076d35966b2860d1add445686d8738a2271334215511186520de4887d08110ad44361ea842aa21700b420b51098d761be2801c2e10c1619cc801826aa20f0c0c33651058052098a87cd0f9076d440e7fc833ea2030f5421950ff8db21baa87ec73100e143ee36086bb06e143e6181870ca1ef133421950d38a0a1a2a862c10b0f5142fe27d868aa11f1fb42745071837e02927ffc70b06060efa433c0ef095202a2431d0330f4121863e483c487b70f6c1ec86b090bf076c40f485b8f3e1e4a42ac81d0ba5214e07c850e90971fa4420426d84da210e8478426907f017c838471d85c21c7238bc0610e2d0a5e0408296907301a4869483180fa4312417c4591ffd01c602d807082ef01fc0bb426980be09a204ac07d01290a66040829882f301fc0bc417b80fe05ea213c061084d024603e809088fb020c23e426d80be09b223dc08308f5024e03e80928933139424c43438d720d0a1a0c6b906810d1635c83448a6f1adc29b453b8d6e14ea29cc6b70a7114d635b85348537020414d46e58d6a1b92374c6b50dd114ce35b85329053212c41f48039096200a3d1c84b0f451d3e425874e8fc7216c3f1478390b61e0a3b1c85b0ec500464218010904b210c412476f90861dba40fc853217d1f7642988288f97214c3ee47c98f961f223dac7cb0f691e763e5879c8f171f2c3c5476b8f961daa3a9c7cb0ea5207640f881c901f207c4074805903e20123fdc81f0ff51fa640f87e88ed3207c3b447e790721f9a3ecc8390fb11c6e433871a8f7b1ef441848278f7a209a3f9c7bd0fe51f463de87d0902b2054417471990aa1c623e6c8550f991db642a876c8deb218c37a484190c21bd241ec85f0de91a6e420869a8e3720f434d40118e36004238cc719002141be02f906ea1431ae485050178112405a378c6bb0de1402604490089fcf03e47f3448d81161232056c085015902a604280a88c031af4300435d8d820d721afc6c106bd09d60338274855f02241574fd181123f422a0c6bf0a8110b6034842c80f3018c03c40a7810a029a052c085014902ae04280aa82a301940a845ff8d7a17fa302c6bd0c09180e35e86028a8b1afc2a2453f8d7e14fa2a1c6bf0a850d6e360835a86c31b041b043598d820d627e1c0871f85064e04381928323021c0c84197810e065a217c069085d)) (q (ReplayFast.packedGroup 6 0x722914cd63056e3bba390c7210de9489e7fc909ea44b022c04284ff095d488e04580870b62166a424c84110ba1fec42452198116021c90c4dbba44605841b18dba9aef35dc66e819f1af1488e62881611b9140be36b902ea443146c2b08534a43f0d0490ec79d0ff9486e0428087038d4866291859c9b3f0e6c6cf4679907a1c9433c4903874a0e9c4815217907a1c9433e5203811602248a24d9f84a20b626c6cd8d2406367c0d08d2aa04340844354d8d9b1a392a90ad21506d148163ce9204a42b1ca442852138816098a908c515095d483e191903aa41b0e9481b520b804602fc0a852098e4a20f2903c7f90a651b8e35a86e2a40b21443724d8d9b1a068c68a5203833a067c6765201834234ca487c5a3121d47fe02780a8a3fb1ae481951fb846608d435851f990160e7c05351f781f6144a0f0c2eb03c21d128fac6cd0e0147ce07b91f183ce03428f7c0f723db07a406851eb89b610c2161c2f1058647a611382aea3cf011c03c51e58c4e18ac5b8486590ca211278bc62b1f5e3c5c3088f9ca3c73ee414651e1861209828efc67b23bb1c944265049a34a3efa2c4ccf702c233721b6d0490b110d961b2869506d942c615990b0a3b7161423d473d856a1cf2716c459089e38b28ecc051027d1cf6048873d2161475e0eb810102ed421601d9084a3ab022417d80d0a3a71f041e251d180aa00ba8e6c2df043e0acc14c508589260ae404a9085061946a60f59193821a0542497c4d3125d25b60f6838905f60eda4aec389202d22a607680a8911740743e147e98a36156c29a437d903a21ba15ec25106b1050e0838190827b050c00b813c84bb09743f4876906fa222c03f808300fa06a40fc82bd115225742f384df09f246a2454c7691151232620085fe91530df48c947898ec6206212ec8410f1201f404086b912da23242f686010472097415f88a8a32b1ae442b49818d5617fa347c3a70dea1ed41bd437d8d1e26041be9108a12f148c3d4500b85f60efa48cc5230a7d0df603f807d01020e7c1ce83991152232448c832306fa46543d8498585fa402249ec0ef0a2524be1ee842c8e431dac0d5441d8d6e20f215ec41d057a046449787210d4e14fc49e851b0aba1adc4a8c7f90a691c8634786eb1301107649783e9083a1c8449e89358d6e1fe480547eb8ff214ea390c40b12d9127e1b786f2883b0fa403e8083126a0af420e849f0fd61dac3f3811900fe01f40d5888b026a232435c883c883b24d41f4892f010601f4390893c8827104c00d841c91eb20f4392867e901b1e0c41a480b81de02a23f2c3d708291f8e37586a50c010af63478981125e0af449e86bb0df21adc28d855d0ff214d435b86f50f6a425c090888a8e431f9424f42bda2e6254415e89850a8214643f1880b0d9e16a4401856b0aaa053447a468fa39a1a3c2b4892e8d1f1a3c390893d010601f42a2854107d20ffc3f18935101a1f9c24f51a18b4617528b9c5230a811c863908847057a261436291a09fa73f4c8b951cf9096127a8e6c2bd130a472e39088472311472619683908b1f16a42c751c78a361fdc299518f8a46150a84bd097231d47161d3837aa387061c0e451c18a0a179a8dfc32107560da28dcc6ab0c0217fc02a83d90829465e20586028fab1ebc80e90a08d1f1f544a881190d6a01fc041807d10ae21744209025203a1da48b9858d035624f434c868f11151f568cb81190d6a21043b482bd130a1ad403f807d10ae06ac840888b212e24648dc81870faa167c2cc519782320af44c286c50a32148c49e855f232e14d28ded0290f5d46ee2f6863ca3730e8c1cc8187071a1a8c37c5097857a261403f909711e946de40c85d2a36b061c2cc51b38be200ba3f1c07f0106146429187e2a32f1fec4279030a31701fc04191730a3a202c8148534a3131b148185187880212ca424c8490a6a1a4c81850c984a20d7a4bec2070bb51a3e09a83411191126e2f885ef005d0af624d880d057a25f440887b50f0e203c03e808123161be434791a311511a3e03f8081072e0e6c8c3431980fa02048d142bd8cae0af2188c31121910af68c4849b057a1b644c086b51fa50af638783a30d1e25742da85b70936203440887b50f0e21cc03d807f00fa02041bd8919076645d4068868706320c1415e88a8a313195c24d88110f6a1dac347895d00fe01f438687130d3a0e8c37c9189111606a40fc85e097f30e5c37c47e38b1a254224dc7e30d1e25745fc849b0d4e46c224dd197127a1f8c347895d010601f48d984df0a0a13fc497893507d6126c3f2c7e52052402a8d9c68f12ba2fe42ef51b18cae1c328cbc68f12ba2fe48cb85dea34b42ac1e251978fc61a3c4ae8bf9234a1c3432f86610e2221cc03d850b01a207b42cc919712a146b6106820b01a1469636c898111ea1f8c347895d17f2469432b8713236214148d6892f0fca15a44248fbea363178c34381e7235f03dc10751ad810601f426f84ff2353127449a51a58d7e46948d486f8a35704d41af51a9873246241d28918a34b1ebc4248fc4a3470c2415e51998f0e1ec25fcc07f0106167c2d889510a3e163a3f1c68f12ba465c4a885b117f224f435b9199126a1f8c2cb86a10d4e1c441d1868f234a25723f1d199126a2fe449e868f12ba16c43f1870d0c6a468a8d2d1a50df1469e09381aaa34b01fc041807d1082) (ReplayFast.packedGroup 6 0x3242888bf32426310c66a92c706a6007400992c500ce018c6488069198a183496385dd1902035c03e806518ce074402c8c9b0d02188466b8281114e231c17684c7191608ec41f405980ce018c6488069198a183406b807d00ca319c0e880c7003e0c14170868500b20ad464c82af070a0e6432a8c71033e222202cc66f00b2108483652c780c62fcc37c5213816e004c8fc86f897e301a4031921317e24a6e6628cbf087633525f8d21300d2018c5f88cbb08a233225f8c06325352fbe034806317e62fc421c8beea53710e42228cc0a427403c21a8c690df20d4c94d801d0026007c965921302714a6e8078209086a31a437c835309fe031c05b801d00264a6c64d831d258b0e7c09c4c9b80d2018c64d529b80ce018c94d4c9b993e326c2228c9ca5831b2c902922c98d3008400986bf0d7a10624abc06900c6334c663844519b118961a986f88413189410489570886112421192c112b5255e1048df512c6018c4ab895b0c564b3c66a49579bea258c21a80c9018a02dc034806318d215a42e28cd5252614548024625841237d44b1806900c618944ab89390aea33147c392b588aa3e724abc6250192031403492cf1f364ad429f462584124b14312895709be37d44b1806900c624e42ba92c68c4b08246fa896325a224e42ba84351bea258c0348f9d0c4a18ac4ad52d184124b144abc40b12ad4b3e1048df50ad2258a962c435019202dc03480630a1e4b3c96292bd19854b3e21a80c9016e143c0348063258f4af466252c580d2018c41752bda57a116422d8f9ca57b3e5422e8f96a01f403c0318069257a314a807d00f256311242238de0a01f018c0328c470a96315a104c0630b92403c2b18c570ac61724807806900c633142b192b1201e082496392c4a59b10ec65e52c7886a032405b8063003a004c00f8ccf17e6322c66a850f06aa476421d8139197e1be4909c39f24254b1680780631951082680792b10412158c2ec8f1790361d3c0b842098472403c21a80c9016e019c03192c70a2a0824340828c90e717ac30042099bea019c034862100ca018c962857b1e2e335c6338c9110e6131c17681d1043a082441f52cb803a004c09f813b25931b0494752c7a562018c2b18ccea58b108c4bf52ad9ff248b2807d2b1086a403c95692c10ac61892960c435019202dc2238fa91f5a4b0428a52ad886a117422486258192031405b80691f363e543128514a01f01a480792ad08ba4b1478c8ec4a58b1174034806502ba38c2956c06900ca38d478c92aca01f111c6fa84492562108c807897ea5871e541a252c18192031431252bf80d24af66ea845d1ba5189694985c48c4318943528620a56f4adc22e92bb888e3d4295bcf4f08923d6a807d00f0dd1393e95b8e4f034234ba95bc1a3033a3462958d2b708b6116495880691f394ae6243863ca56f158c03492b100c6331295ac5230b7d4ace10e928ca563018c2208443087e3352949c6dd25253f5e1d38fd6a55f211c3ca833e987730e46258c37033e312261ccc39187606846364c398346067461c47d38f2e4282001c00f00061f4a956c15d1d8d4a7e1cc929ea55705346f945338a3614ca71ec06900c6335c3088cc49beb37d471e86eaa553159c2b5892a9c7b032406292a89beb37d40328e3d18d2031405b821702ba3b526fad2ab18d2019406280b7042e05a46fa52ab82c231a6034806500c6334c634854b198d4aa636c85c49f6332a40af8c5e9f47055c62f4f1b803a004c09d839d027d36766ce815d02c635fa6cecd9d02b237aa632cc6502ae3152759c15d1d653c6606280b7042d3c567d18f191e2a182478d4fa39f623e843058fa29f6318343088fb0a54f1c0c437c85510dd4a961d5904d25470f0c950c7c910e14a7e0c381c4a53b1e541a0529b860a0a3294cc20712554a5e0ae81631b054a562118e34a52701a4033865d0c494a461ca86f8a51f0e7437c528d85c220fa38bc71704d54a2e82383c4a5130e5c1c65287843a4a16176826aa50714fc09f50fd89d243f43f85281808603a403c527f80360084013802d0ebb3ef42a1473d89b610b239dc5f30c89164e06680bd042d129e33285f30c390dd6253829787ae1232006c59320d100061ba82b5052e05dc000800d0e790a5e3ae907f0f021cec14b8003012149f6052927b87321be293cc58502f51cf616f873ca4ef01740ef8748a4eb0f943585273816e02d41eb8053005d49c60298475082d49be0888150a4db40a43e1526ba35a178a934d269023e04944e95269933e0484546508780ca421a403c8070351499e32e92658dba1c3287bc47321ee11da931c5230bba16648b59172a4c3079c8ea49858bda44844c2863ca4bf121c258525d8bd617fa3f2c6010bfe01543f244a1811e20f43f384a090970cc4097835e8933212c24c525b873e028c16b525987ee102401750d9802e436292bc3ab0789495602780aca267022c0449132a44f1ae4913525384a20d82928c08b01124482927c6dd0cc61c3a926c08b010a12ba925c08b01121a94321524982424882833c6dd20cd491e04580870b3549162729062a4871ae4920d0570ba948fe27c85e6a47b1ad48bf523b82ea42d291cc6b5246f40cc42386c9206148d632a8684a46740c48fe8846a33f1ad48cf52318cf6191c387522f8642047c1a0522d86420d02915c085010e))) (q (q (ReplayFast.packedGroup 6 0x3427e7c08f1f9d473e04791cea73301340534dad864236b29cbc647272b0c143425393875640da9c8c30505a54d5e1d593568a7321047fc83410ff61a6429c4dad84720cfa6cbcd971b5a067c67e533d89964cf29c7c52b031e16629c6d17b034d41462d29050a69b146c9a6538b8d724e2628d8950a70f2f9c1d58b12a70b1694920486190c221c2992c3d726494e0e57683ab173524ae02c892aa7031d8c3e052af86424aba9bfd1a70ece4bf2961d2c320614df60458fbd0a7e15041eb812d005d4d661019358a6f71b3c2d4905ca6f303341df50d7811614fc2a083d721ad4dde0838138a6eb1ad4558516ba2d617829b9c6bf17f14dc602c8932a6df0164498536d875641228dbc809236d4dae1908342a6d307e41e250b7a16e40c29b3c4ff0bbd4d9618b82daa6c71b441d58700a6ab13fc341534189fe4d0281ed03d2235483e35c920e87cb0f949aa5335846a4cd25b4c5710aea2da29b0c3a320d54d7e81f8700a6bb100492e535b8d3214d29acc5a124814d5e3cb922ca6ab0f5c2ff535389f2178a9a2c5eb26894d4610181aca69f45ec0d6534d8ff214e29a5c6cd0c921bfa9a4c275051d4d1e35d8bf8a68b1b6c30e5343875629329a0c3170d0d4b0e961884699373fac358482f993620ba618cc310a714cfe916888b07954cf626b8686878f40d41e346e98196085a28bc5db0a2e1ba28c2d185207a427a91bc565246d21964329030a6770e9c5a3533989f2177a99bc4ff0d154cd61138600a667157c91b533189f212ca997c0550965097e12f8602a65b1ad435b8a92a65719248fa532983c60342853d033108e429a993c6b7024e4c7a992c2550c054c8e1d3908ca643016445a531f9ff20d1298ec2550c094c6e12a860090fb016443e5319986214ea98bc059124d4c5610181a6a2ef1b248bb47898406176c3c481a6a6271b643885311820e0502987c6b707d24c3628d9206a6170c5c3455309905a1c02983c5350d320d02390c6b7024e1c8287ec20320ad3d6607090fc80030b8c000409181c602420f0c05f03c137961748de48ca3131c328461789b6185a04ac03b01292fce2248f58841308245f9527983b649e288bc0db222d47ce17a91f28b1f147c2c752e5896e4b92970c1ef25c14aa601c92a8a4030eac8264fff83ea3ffa8fcc0ef23f144fe0f4913e90630354418516d865a4802006c1ef0019347e17d8d1e9fa307bc8b642f985f23f427e7cfcf057d4c160268262a60718440015301830e166a97fc5990d5e0e4297ec07f0102461297dc4dd05fa034297cc4e50ba50c667e78318a5ef00b413a52f58d921b8a979c12524414bc636786fea5df14fc95ec6a70dd548061ca838aa0e303ac8384e55865a0e541c6471781de02aa001c0030e2d2fc63138b4297d72fc49008e548da71b4c36486cf17d54796314862d17bd40162f5861c9937326c802482f993633444178cd49937326c95e411596e647945b7400d822a0032976c21d05d609a2975c04504314ba62918598a5cf07bc0a145f78bee00ba972c3d1092211ea875c1e521d54b8e020844d07dd4b8626a85950b854b7e2fc84850c794b760f883bea5b7089413a52d9854e0b4a7f1c2e301ce19dc7f15285809e02925d0c5610ace15b45d04c2d8c224a1202cc065185a016496c8447089238fa96cc06500c6319c2228c6a8123068c04852d7a59e213a96ac6ff1f9240c282bd0570bb54b4e32a8620a5a316540c94d1f86fe40225f8c1a3033a347a02ccbf102b20162967c81d0bb52fc65f8854b18594b3635a9034a5970f2c2ed900f903a1f1a5f8cc2d00b2018c0ab8c8117e2018c78c85dd0aa2334a616c059201e056403480651859024615c8090a58b0c241e552b785021802954c1a301ae024a807c06300d2403c661882f1989403e954806300d201946318059256e403a95fc6a70a814ade031806900ca318c2ee8cc70a92331295ac6ab0a854ac620589810a854aa60318069086a4aa4662500f82ae31f27acc4412599025615c80949eab06cc1074f4d843a09a264cc649075647d2618c7fd0f3a0d12616ce3108ba38d24abc44508a232ea02cc06900c601644ab8c5318ae2fbe2228c5892af016495892be80b301645f78069185a4adc0328957186211242238c698aa238fa618c06900ca326422e92c4985b01a40328063185a33142a48c62985b019403185470aa2319a615c4591e992fc6034806319362fc25f9cbf31f0e11747c44bf388a64ad25f7c43500d21be46348bef041230c42298c2a841310f422484471f1d016602c8bf3088e110c8078209185a3d647aa89570bcd3d66807820900b22fcc2238c2d1eb211240328ed7258f057471f4f598bba255c7ac4c2d886a10f422386f918d230b264dc4470892110c7d44bf380b201a495e820900b22fcc03480650bba326c962ce3102ba3b12909c60b250d1dc617387709937016422e820917e6177464cc0691d8e0194034815d1c69322e184893e97e701a47cd845d1f410166034806300b24014664806900c62fc68028cd500d2018c802843f19a1255e00e801306a606f409c405980d201940318059194a317c2a58ca880b3082480789570bba01a4032806317e201645f9844518c6057c63e4bf380b201a40318bf319911e3e3b6878e97e70194031854b18d5108666484391981016603180b7086a) (ReplayFast.packedGroup 6 0x61497f550d8b8a166aa85c2f105ee18faa84c5ed10e61954161863eaa0354048c855078032541617882aea8ab02e4a2a5117807a445aa81c32d06b554062f687e529d953fe1eb802ea9fb0f5c99e848ca9f7033c15754f9a65a369c62b815d1b0953de2f6863f0c861964a4cc3e509194cb66408c6702c637ca640c15702b232021f1c3e3091915d62d485a5177115c62ba857b0ae11e5e3cb833ea27702e4a4c4de58d724cb23ddc0ff22761eec6f252c79dae4b1c66a54f582fa07140f28116a9e71b448df54f196a60e9459054ef874e0f12a76c5ed2376190c11394e4a9d7455c39e868890b74e9c42d91bea82b04b40c194148ae32b4c56b857115bd485636292152311534ea698dc8a9d30e9c56054e7874e2ccaa72c6430cb60abaa71c32f066200ba433c04f10cd5386267850ea9bf31ac2a88cc89f971b147e552d58d8a4b52a6ec30104e920b61d38703105a0deaa6dcfbd005e04b42a05309874e4c241bd456f8ade2bdaa6cc5711585534ea698e24a9af3d0c79583c11d6153561d38376a9a7056465a54d18dbe1ac2a67c3ab074e2b3a0c0c1810b395336084810b0d61532e0f383bca993427c1d3903ca98f0c8c1908ac6a98b085c0e154c38bda4c6a81fd03f0dfd4c961d3932aa5ff14ac2cc438f873e17b4153863f264a061c97f8fff071d53060fa83bea64b53049924a85950a138453b54c1854e0e7c051825505b14c9615385ed0c8618fc26b9325091952fe2b0856b16b952f6009802100c601a420d8472a977136423a54b989be485aa5bc561175d2d6e2b0856b16b552d62b08a32a96710f40b654b1830e1672a57c6a70a7d52b605d80b9077d52ae03c8288a9530f5421754a78a0a11d280cc5a9203152960a68e1aa9470bd41df51d787560f0a80cc51f20311d563aa91d6a9434ed454f549f8d9e429437f549da5421c02a4dc3ab10c24d8a1b6c6cf0b52147c1b686fea93302f42e3549787561cae395932aa92b0eac8f054938766198438754138766504c1c554918a0213c4068548fa066211c7e252378d6a48daa46c6ab0bef1494a0245f58bea17da86fc3ff21bd522e1fc8542a8ef1b3c0a69201214b42942aa50b5a8ee42d2432c6c510c95226103814d1bd5521e1238257005d52163c187c0a4cf4f3457b50ada15a13a232ec65d24ce1a1489b8682a907039c33a82e520d950ee0b9943aa903053471f53f386824fcc2aa547f8d9e147c2d4836d0e0551f63fb922097772bec1d58bbaa8f70c840928340a8f3167c82e547782e60712a3ac4e520ad4d6e2b9812510ba40ec814935aa8e7049498f545f8612517aa38d0330f824b12a37c861213951b63e492c4a8d7480481f93a6a8d3046481d483b907619faa33c81b1006406aa32d04b28c7222c1a054618f2a1d32a2fc2072069517626a85bea8b70dbc37754598b421752a2bd15b0865487e092921e9f973f2c81847c58e4a1f12a2ac0cd0a1d29c62bb8a70a3ef47dc07d80cf06394cce35a9332a8a704440a954518dba1c3aa27c0f9042e51360668512a897169483152178612485aa20c87328821bb2a24c04f0391406e28f85a12035511e190943ea88b0fac903544384724f32a20c0550bd610541ea82790c45402e1c8900b071919ee184867aa20708e4881543f824a40eaa1ec0bd0b8950ee08c81c4a873137c2cf85d28cbf197c27b8682a86f167c3885435840e0f2aa19c1c5039203ac0545431803200b420a542f84b618122b7cb0b0ade2b7aa16c3210d960d9a2bacaef0aea2b5a908c085011602d40619210a857146c9035429a82e0e2a535c4e509ce29aaa13c4d509ae4eaaa12c62d0c522adaa11c5a50b422a82a0ac399282a0e34a10c1e70389507e1c6838f0112505aa0ec08701120e3a90dc0b5017e085c90d4f778d7240da75aceb51eee174475c4eb58b9a172c75a541b9d6e3dd42e78f7aa8330c8481d541786660cd40175415838a07240758216a8270bf43875411819e16faa07c2790dd946de2d091b71f6d4efe2be93be90ab21042d2856310a950362d286cf28171cac37f54098d7a1be2951d2a30e01501e42b8fc725e316a497854058c46187c26d842aa807189c8535401881649729ffc6bd24f54ff610193fba7e206b29fcc30927f141462ad9050a7f3080c35c9035a06a0f2a9fbc5a520bd4fd615c8344a7e71e5440053f18d7245ea9f7c40b0bfd40ee35c903aa6af047c0ff9356a7db012c07680a4a7d701e414953e988ae11442228f84a7cf1ab41c553e589661c7c23853e38a4614fc8b993e187ae014c20b53df8be2092430053dd9fee18829edc20324ad4f66291805527af01442a153d587560982391c7230dc94f4e35b9032a7a3049429a53cf80aa10629e6c32127971ae488145398d6e14e29a6c1270d6e4d329e4c5a50dfd4f1e0c683b521c216629e2c3210daa1c6a9e1c31b0d1546ce3028601081e46ca9e0c565173942e685c868aa77f081c82b53bd8da20eac2d2905ca77708e430053898d6e4e22903c6b7240d4ed635b93b510814ee61cc9108a76f0eac84e52afa55e3efa9dac7fb25e54ece27f85e2a7631ff43a98170a75f05343fe875302d5433618d90cca75b13ec34153ab8db21c329d4c04d01594e9e190833ea4eb0f8c93a53a58a0a177a9d1c55f0a694e86376827b0d094e7e2828682a73b1a8437c539b89ae)) (q (ReplayFast.packedGroup 6 0x36240cf8d9aaaff33bc6728cf1098e0874421c3cf0872210a88ac4390a62270a441c8830cfd3ec601d82b9222a025264ed57f1f61317662e816902ba384262ecc5d02be3272abfc16902ba386aabec0290271009e0138416aaf317b4abc557b820205e2abcd50b21a147ee8fd82aea2d307b41c49168aaef135414b4c4782be311aabac1f30a82149c0a855738b06064aab8d1fb202d361e0ae8d86aadf105c015813880071834001511988ce4462ab6c0b9019a14425aaca2b011e2d52ab3c0172acd0de61948378aa3707bc0c84d7d83e64222626cd7d2a363132ab5c08100fe3442ab4c14d15d5559e0158416aacb08d432055639fb6179aab0c39f221127ae10389eaa837079410b4eb59d6a506aaafc045027d557684481530172005c03c528789a60f74219462f8c164a1c3bc88270c5d556e10381ff13e144c621f91308a43148400855598b62166294ec1252539555e25b84eaaaab0154131515586de09648aa8600aaa70e541af53b1a76214eaaa8c4d50919553e5198573147d28c62bf8579146152d62b694b4aa9b03c4108554b8d72440aa80c5ff29ca128ca8055498be6187aaa3cfbd0a7d551628a84810961550e14a911aa67b4cf432c863caa83122c2cb49d18abe2742a9fc0551ab124f6252893c90b71b4442d553d8c22182c7a850218da2408482650cb81ce432a3a0c05b0e8108d615782350c7954ee1e784390a620fb26bec16302ba35f2754cea91d4615446f440918cc60242a9cc5ed0c7d54de32b86848baf13942eb55358cae18faa1bc3a3286d52263e783eea55708e41474eb38be61aca47fceb311fd477695094ee9d67159c2d748ff9d6623fc6fa91dca36b1aa43538187236a0e648be51dd91f616bc06280b700ca477247fceb30b5e031405b806511fe23ec8eec21706e2522247fc5af0b4a1b6447f80c5016e019410b820725553ace91b85ae995738747598caa9e330e641c64967824e48b24b1c32306f1256e02c85a5126524e6034806700ca38ac70186111c4523ae0a688fa918310142ff4883a3ba1b92422c157078916be4ad85ae902705640ab8c848b5f23044b1806900ca16bc2b68e308b5f54d402c89671182258c364806500c615b46338f19265a37cca7c80dd2a6e0d544758dff1f8a07fc0fd821d006a211444180711f8e1ffc09a872d127241f4409851b0dce30b42aa9363098a16baa9bc8c106e254d64608963237f01942b68e1a92cf019403388c112c615b470348c180d2019c0328df51182256c70285471c0d256e0a688ea918323ac0a6896711820dbc03480651c3e386430686f112b5259e87f80b7018a085c4758321018e01940318967077e1b441d591bf18c237b43d081632539447e36d911eaa670ca41d28366aa63195c8dd52d380d2019c969518d872e4632048c06900ce188201cc0390121540e05184b0a5b30e5c96c409581b202529fac3952a054dd635c93749b7705646dd48438c22210c61643cba06621743e0901d27ea0f2a3f5c6b70fd5487e9798323243d54be0908950a05707fc815552d8db21c341819312aa57011403c548f8d6a523aa94c56d0dc50af61cd82bca98b17fc9ef9258a8c70e6c37c53ff8b6e178a84ac0f921294fae82d9371a03e42828d2d1a50dc940ae28e81210a6a40ac82d536585ee47ba382d46329dd15c66e28ca902b2386a0bec6bd251e1c140be839f014609549b2417d8e0a1af40be927b09fe1a2c34183050c8e15c49b780591266241436283a7254515c6382817d09fe4894345831b0bbe179c1058fee82fb1c14a9093df02fa102ca8e86050bfe08e43558543025a4c5c2b8802ea62f021404584b082fb1c14a90817d003a018c03280b7018a04fc10b931726de157ca7c417d82fa451a94dc08701161672795c209253517f60dc86f882fb1c14a9093df02fa17ac2fe83711e5602ec18993ea9e570dc413a937106360a2a791c4870b391df67d68f9b0892334a0bec17d0c024f7c38293ff1e5653b425190b9055e2e8438293df2a420feca6286bd0efa044408794d08efb4f7c1b883b904ea39c47918f431c361df4780417da7be1c14a9093ff07f653140be8601004653b4251848121724f0c06854c5805e54540438085016a02fca625527874a0f0aa92c287105d548e35386a9022d5486207942e8e0b1af47ea8704aa3f03a4054551d8bde0ff42ff400181b20002a8dc16302ae31729eec411285d4dc61b88079051d309e613905c8e0b546c9ff85ed0bfe18041fe8411047209249ee85232a3a4c8402c93710e0a2412a8ed21929b5546e9ff9500aa3302fc2e254158c321ac2495c59f0bc11056009802108291e5ea0b94148ae34c849b780591266236449583ab28d60c8495785cd0f2d15be2b8856ea82b5054017549f8a36527aa8bc0bb0dd141a60f19068aa2b014c09f5513805e060ca0f54ff89c2512a9afc3a726be427a7d1c567147d36766ce8c771f46313aa4cc2b3078549fe1fe927ea647195431f4705874e5324991909f052a05cc3c9863f0b323f1c323859f0e094f76a7694f72932089ca7d4f2b8bda21cc32a94ed0c7e3c7e17c93dc9dd33c8c79582b51ab93b8e8dd84a30fc9356604594fe9aa307d41c64d3b9a763c7c6ac82b71dd134ee69d82b30572354269dcd3b056a3b8a508c3ab074e2842a88c3a706f1543e1d28a5ca5ff) (ReplayFast.packedGroup 6 0x16cc0f781f30bba13fc36d91230d4e1bfc2678fb916ba0afc34082c50c7a55dc246836f050e0a04016802b0036541494183990f322fac5aa8bf310851e6661394f8857f1054352892721fe241427f8b5d0db6492c009917503de07cc37985dd22461bfc2cf879903860afc11c919112b6309c209836f139627244e189ab0a3651da4e5d26913a6272c1f58dce984f15ac2b089c292b72fac61f841312b6048468b843916b1256e2a58d76857f492c20a801321fe2414352892722ea07bc3cc85dd09fe2d740e186850c8e0a5437985b303e6142c36d91230d861bfc2cf8b5523ce0d44163895b29f20afc5f9c16718712d568c8841316aa37fc6da81571d212d565aa815f02ca35ea4add1e706a253e4a5f895b135a15744d5495ba8d6256c4ca4b5da3f20b2c00c82af07321c5a5aac1c31d163a346cc8d2722292c8e1d594e892532be41d28b348f331bcc37f83530f320e7c09e47998dfe105487f89050de61a1436d8fb90d4a249c28586bb06a618e409e927b20125394adb828c8dff1bac88490ff082a241492580130d4a249c8ba85b30bba13fc36d91230d861a9c2cf853f1fb218f432186470d0214fc2a080530de60d4c37f959d058e4644ab746ff9f720a5429f854106a643bc08c8fdb051a08e48048399057f24a45ae82bf14f62c8c4ca42bf868a1e643c987871f8e1bfc4e48a2b16aa0afa5aecae1149a40fc1a2492992b624a41a28a57132615ac21181ff1d8924a63c987ff207e2c144948b1a964707fca4d495b829a15ac71f8c67089238c2494c51f0ad6410a493d50b124b196c34249058d4e133c7fa85c528aa07bc7914415802643fc34586832172196437586f30d4e492c8f784150bce3fd42e281ef0b3a3c8c9f18281232122d65f58d8d116a0ebc2b08ad2916b1584591441580261a0c32c90b90d161bac92591ef0d861aa435384150c8e0c142cf90ff0bce3ffc7fa85c503de167431c8393116a1f0443486ff15c2549c59648b5916a4f4c5ae48b58dfe22d4ae48870916b4a945604899823e4cfa43ec20124851f9e07984c3809201e220ac6830d1619548918414893b2fcc24e8f8d087a334224ec443086e330220ad5250de50ef62268f9484db055c63140218fca104a009c05921fe24cc009868b12520c1495288d88027256c06480c521fe1aec13685c70bba1be402c80131232249c03280631e361584a7c401392b61bac379805911b243fc49986a70d761be427f89290042004c20a84170a8246441a9823928d622d2136c05912b643fc49986cf09fe249426f8929018e0314034806700ca018c009801f0d7644248fc826d10fa0e7c93d82af077a241499183a7125a32dc78690351f0109b6499806900ce309c1ca8bf9116a226435c84a1011e40cc41e905d1ae635a46a388690fce0eac1e786ff093a130c1364c279266031c06283bd120a0e9c61349298dd6167c87f8df500b224cc2d489289beb1a9c4ad91090b32178406280b71ea9256e87f8df512b616baae3c1352b8d572e35a8260ab931f2485755c7873a48aa9d1c51b274557160458089010e0e4c357859ca047147409085349b3f3efc8118fba9b1f02140448d9e97d72fac6c755c388164c5a644d48f191157062b6923cab7f005401295be90931ad42bc88489b2b365490055bf862e098a831c5a120c5543606180bf0116021ca864db1856e0ad46d85519862e1a12378c36f0de11cee04580890e75209e01986331c9a209c399549d9d5e057470b4e4582b2370a382c3230e09349e6938e450342366281ac60b0c1a52740ae8e229c9f080c81a4d918c1a332a694c1a11a513226928951898831ae41304c3f9c9e364261ecc3f191230f41598c4099130ad415b8c88ab7b0a143005519aa3225da3bcc8270ef156ee1598ce8aa33492c37551c9811602243214c9781865462643c089010e0e548e44c3f987e321c15c8c96ab2f1b742f99596a2af24bc8ab84aeab7300b40158336ab6f006403c52b588164ad48cb551b8b3a546c2cb4411805e063ca0f425f8822097aadac2a7072e4b6416c80ed014d56ce1cd825105a552761d3949d29dd56c607891e6ab5f2ab43138aaea40b1b2c90293a6ab5b129407784cb0a2156ae10e8de785c209aa254c4a91bcd56a613a8288ab4f124c7ac51a58d964692ad2c9d9024a2692330c6610d09568e9b28682aa7700fca9d55a18be618fa9c8c3a51f760f0c14a9390ab3f0e94130559d8d7e3f52acdc5910b7d566633185f30dba187a973c59d25ce165aacbc6630c39442e00c910aab2b012c0565593881614fa9b2c4dd26c9564624393009aa307bc6a8558d80b65632ac7c3250681563602e806118c5547e1cc839106920cd409f50a58d9e429438140438086547aac5c0530a7d56261d7832906ed4c8e2f99322800b0ae400780052b0f1dcc3b68240ab0b1294025880aab07041c0858598ab0313fc255557f8caa45ba981c1a3033a343a829cf410c1a3bda136c60d05d609b2733c08100fe399a263c4c72605393606a80709b4713342184da19f760e948294d9b8f46200c6cbc3690d32155a6cad2a124ad34b62ef80f90bc1345e68b81a1033a34b268bcd17034639326c8cd9119e136266c48ce49087365c4218d8f99ee36540cf8da6908755fc6c4821d1b22210c6c7819f1b4136466d1819f1b21210e26388429b13)))) (q (q (q (ReplayFast.packedGroup 6 0x5740af8c42a0c7158c83151a58a46121c973854299e317b4679860524be01341648cf09c1710043024dfb811a28c46fd82b91c15454e8ad842aa2870064014813aa25f0bfc89e512d8176450a894c029005a50c48d98418a22b04c409585f4a207014c89548439086048408f8a8ea1f303ac05550cf81e24982860c6dd0e21424687c8710a10f132c24650798982476a821c051009a07220c9c107032540fe08381e3032540d6075804b014d400608f816b28c248b27fac14d16193f8e2958529049d3d5636094e30d610dd632182d909ae0dd2790c57517b5045608a91e51e4218ac5ee4f21a3ca2f8a41dc4e310753c3601682af05fa4b7a775c48722893b962fd8cf29d630a9c1cb82d89d23464402a91469d17195c3874dff874a07fc8d24661862619826fed4c527be126c92c942e9beb196c8974deb881a150a4a8c1ff206d1a4e34989509b9f047c81d4db589c619e26ccc02b003604e24ebc9d7024204944d149d793ae047c54849cf9b32273c08f8a889b330484092899a9ab7022c0338301273534f604584d523d933a66748d5b1a7a0acc6aa4d7f93f2047c55d4d7b8b4a2ed262fc1e32a99313e0f7945c8ae315c46278d7f02ce317a627c16102b6313a61ccc39089e33126bccbf7269d2fbe64e8bee8d2f1b04a31433d8d2e17a42059197067a150a6bbc3ff0a8935ce1ce91aa9a8f191c14a95389a4f0c8488191909a2f038c8364d0786d21524826475b8eb605e2681c3af065205342b6921499fb4224a914cfb83ea171267cc017025650ca67bc2a70c8533d609b93d919b933ce243864299e30294077901299df03bc0524ced87324592675c30323e11dd6071877499d333a479082b71dd533a615c82b51dc9339e17b868106393396072915299c719b426b864299c312048b74cdd865a554a070c037089e038261bc4a30a211dd617287448e970b8425c84410c1a1f743f890910eea44a22c4c3df0a850bce179827480171d2c66e8589001630dc670426986c609a266fd279098241e23a5c74b2111185630a94148faf1c34352863c8f7b07543de474b8e9633b40f881f50fad32de00d8078986f057c67b4bf586c64bb24d0c6e106e120ae3408514902b00ac0a9478f8be618e430f45898b1230da3b8c4a328a91d2e3a58c37001633846758287078233a23a5ccf70b1205a40f28ce08ca7186c328c4db08650b9e07b90d4844712dc1e8847c8017002c13f8cea8017002c67b40318cee2682005c03119e220ac0058cf5191203c403182230196152c3284031801633d423580308447134486790d505cd002e5fa882b19f632240788063001633c426d881519ce088c06890d503d20b9e66e854919f1088e4158ce519f60bdc67480e70cee194c11182e719de338c02082b30e961e3c120403199ca20ac40a8ce7044603c48f3807919c6006c018873d0c0e1dc43b9876d19d6090414395ba905720ac5faccf7009233ec07880791fb611a467a800b19e120ae67d8ce519fa33bc4158cf708a2194c5fa482b99f619cc4154bf58c5e338a40ac4db01e2018c04482fd01a243540f487d799ba33e42a48cf68f7b12ec860442780c603cc06842dd81020ba43a241fd87b64742070c0e100e1002e64480f10f7a018c25c806105ba002c00783d319e607f426b84270c1a339418080d1039a07a40f38cf919da172c7f1882a884f03c403184b90a96151c66e8cf903ca46a484393651fda337c1808ce919da076467280e725190b7616e81fd99fa07f441542dd81e21ef425c82dd084e18342a5854719ca337467c830103ca137484342dd991203c43de806309721f5c84890730fe22fd440a8ce905ba1f725fad0910fe21ef425c84dd19f2172c3ee882b99d220561438cea8fbb039c33b84ec85bb172c67c81e901a20b7417e830119ce3394111826b8c1a09aa3dec43f19ed1d2e159830c8ca70a146754651a11233722d3c39903950eb6896826a83fb182422082e5097207f421387d7102a19420fec00b0cea0b940738609088212e40308bf503fa1fc4415874509da194c2d386cf075a41720fec00b0cea0b940738609088212e40308bf5104a18c432887bd0fba1d2c3f684ed03fa169c2b2924098ef1f544b14c6386361a2c07a8292987330e465f84431f1530e621b843d199d309e2bc93c0969b0c5cad94acb944e2b2a58dcb4d074a2c6a565cb15074a2d22513c3ab074e2b22511c3ab074e2b2a508ca1114460e945134b5d96ba24a42b9857917b52fce96d829297df3ac463b81611bd52faea6794f096bb533c1d386ff075653625aac16102ce05a46bc48b5872e22d2518ca31056e0acc6834a319a060ad46fe49d59462553a24ac61b09b60c0497b8432892312446eb849519e9124624b849119e5274e01682310c02106a4e5c4b90ba210fc2764141809605024d0c4912aad256eadf82d8920b1b6c32a9548916b40040f6838a9087275409289a080271aec00986f88f33049409089a68dff0e9c1d58ac6882b170ca8680d08027004c37541918226064215fc0f52a55004e37f8415099e004c87f86a70d521a9436d924b120a249c891850b09fe17748ba86f303e607d40f785b3057e190c1c99577091a00ac00d91f90f320d4c9414799838601e43cc8c3f17d601e4a5f8bf3116a08245f742bf882a43fc48286f32496004c352892722ea) (ReplayFast.packedGroup 6 0x4ca2540ca73151a0fac5404a97a84657f454b4b6997ae2da45cf561188d252a21eac3d508d202f421543bd88760ef2a3fcf8f1f3a10dc7d44f6d81ce3db268dc07d0106346a2c8c59109aa0f8a7b6c0e51d453cce0ba947e9c730e5c1c54e338d6e2e9a717c54b0a923cca260c4c10aa215247b544c19eda152c7bd44bf897e38bc2608e32897f131425f8e38ac1f1ac4b06c52b0a5200bab05cb1d074a2d3ab04c70f0b8d13b625e867509d9581e76e8ec70c223a72b02c5e703d2177ab01c5ed2c0356ec99f4feb8a7a3faa855c7110bc242ac2ef46b399ee135c3594fd7968a3f5c5f24fc19f8257fe5eb855b175d537ea6f8cd8a5f717ec152863ea4a73ee431f4e459c8a32824e0c39b24a5217e0c7852b022d00c6073844d0061131e04492fa870f01fc42f419183da0e1c0c840d581aa131a4ddc0b9019a14524d4c9a913762702afec5a9155557ee2d48bd0a873404ca1c919c9f933efc7e49362abf3012420d55f78ac215b457b4fab8a4614ac09d4db19b62002a79ccfab0ce63ce2afacbb10ae62f6aaf9c3b9282e402aaf8c54b1df557be38793650e211d1604082df0e8957b62b6856716d557ae040807d1a9957a627f95e78d1612bc076871aabaf1abc2928527290e35caa34c86126554c762a385491c454a1635486ad0c3d1c6e2579285095503fe1cf80ff13b20e6c9da89a481ff03fc1cf839b134a0e5c4df832328d2151207fc39f01fe26e22f4c0bd019a083a07fc39f01fe147c2c1931d073626941cb89bf06461ae436b95d721021c6c7dd85e9052a18fc32195dd89ae0a5aaebc39f073646544d240ff872e0e7c4df95dd07360e7caeb89e50a4626941cb89bf064657a43c987bf21420cfc4dc902f0f421eb4aab80ff02e6579aaf4d0811f8e148c4b181732ab24ba44fe859f0d9e1c0aaf3d55913f9579618b9336a63b0e7c98e89f4abc714fc2a295e18a4e04e2aefd5930d56465aaebc39f0736269435c86f5073e575c1cb87c9078a26fcaeec3a51371576e32392b8abb30a942fd8236abaf0e7cab555d58472489a3adc75b0789574e0ba95d094e3574c5388a8aaba715f42b98a6caba30e943d59556a86f10048a3504b96462cb2013c015004d175640c87c1040e412ca1b85d48a2f18b428b55cf87d218126c0c4d70919314662881611b010eee26683ba93b70e9c81b47998f32276c08f8a94ab9b008c09c55bf8bc20794ad955bb8cce45ba4d4c9bb135156de1228253005d4dc621a8070834f05d408f9371034d56ce696820f0bc156960fc892aab475694090811f1525292e1d583a71495543ea878a68aa9f047caa7556b840e27baaabc3a506f126ee1d383a5137503fe1d380feaaa7080ca774ed39b56204c6fb4ead9d5a3a943398ed29d5b19dc3388eacaa9f07fc382499f9546080c4cf554d968a0bac5f255499b863abc0ab8e16a533016494c546ba98e0d024e2c207138948767dc8275060254e207fd3c9215e53bc0e780fe833b0674a774343a43a0d0a9e4c3a712c5453608981968aeb15d45e450ab81f251aa175c207215509a61758268939703944e550cf8d9e4f22865c1e92299419e25e90ca8cbb1974833400183b2000208ec0fb023940fe03190ce99cf03ec6734e4d8066393249ec4cb127940d60dd9034895306bc81f41eb80fa55aa0ccc1eb033103be07784a8aa270e64a895483897a520aa97c6db0c3d36ee0358dbaa10b036484247bb83b21eea80cc6cf20311976949865c9903056c6404b5b8ada2d6a9e3c5bb278d16261ea858896bf2d942d28b5eaa4f2fcc14850b38d6a1ae454f4c4f8b2a313a82ac05120a93e1609c813d00a62462661c2e104d532ee1cc839f2a0930e6028802f23b2098c1fe9546986f132c61b449d893a30e465d84530896330a65dcf8508b232ea61ccc391f0d0e061c090b2a15753bc85591eca597080c965552587723d1a953c5a5254d54461d2940eaa1b4af43d4531d88164c721b3c7a306cd53c62d294bea9d30e8c81754d98c9219e2a67c5a3254d531623b910108e952fe1018d94a81f0ca481752a18d9e0e9c85792a10e05041608281110a8149be93790750a81477e8ef86e4a0230e9c9bd45eb8db617ac439940f280919f638090110cf95296324949aa93b146ca39c6b72a5d1fe609087f9244151ae2688ceaa8c315b4a524849824221227cac301052130e661c8f94a8bb34b428885dea8670d5c09e542fa0b63ee41c5482b824e069a38cc4130832013c2574327a93a328208ec4d11055001610e805f057200ec03e8773000a1cdc3b6871921ba08fc193811d207550562dd859b0b2e07b43538714a7b303442dc86690b36165c35386ab0e2a25b432253c18cc645ba9cdc6b716b10cde0878336a6b717b4464817ca69f121c973852b0276014c025925ea67f190c31e92f785fa19b2976d5a30d152d5e2b385610ad62d5a6fdc1bd042528c66fd8a311a094b7e07b821686d705341b552db829a4002946c2ad046d4a0e0a68e24a4f33a54700815d1919416e17f82748ecf05d40ff83a520b61d9c1bc52438d761a9c31286ec980305346005047823e50623add04706cd0cee365952881ff0ceca8880ff223654443ad91cca42b33cc3558f22a3e3017402d816ea3db15fc8c451e58d7251ca8edc6b926b547461d3909ca36743c432151ab8c32185483283369887)) (q (ReplayFast.packedGroup 6 0x1dfc353953512da55623e9c1ff023e1f4a6ddc3091c9d35ce36e893286870d0c9e84d3b8f4240ba64ec6a90d5a0cbc74590172a690de60ba9023237a0de2648c04f20e131d619d8ad485b3028c16c4c138d821be25b0c2fb046a260cab848f3a28a23cca9a47d7803a195c341953724061f5c31e91370d4a3a2a4c5c3172a6d261eaa8863c93071a9c1f1859122911056b0f8fac881f00742f684870c860ab420795212c19103e00e84870bda190c1568f2312fe10541c2840f07f6104220ac01d1e4606348ce84872b02404c28184151bea0aac320497f803a3c8c0c7919d090e0e248d986411fda140c04bc097095d25ee15393e719ed25e605692550096150a4b9c0ad24aa01343024971aa1603b418e496b92d60e24791496b890e33cc32085f32239253e8ce95910d56121c67991690b35251600e960d2a8200ba4a1c5b10d561a942cb8635125924fe1cc91c292771ac449cc01d21e124ce00e85b1244642ac49649318cc63aca496c5b10e1923fe24493d891f7313c31e47c5a58a1f1433d48f796c2198cacb8ff722dd23ce2fc955091df16c42f048eb9afa46a497448e3a09e176a46cc66324c9235683481ca9197078c0d7820e87f30fe429f48c7a06a06ec09c90c50279229e1c48194913b0f3c1f648898bb20d6a3fcc09106bd02de09a80b68eab17641af4727829a0c849f946e78ac214ca2ecc6af0a8116be63a8de902c23a9a2b8cc3d1a76058451840d5a57e1baa064c2392321031e2c1848c818b1adc3fc40b79ae60246357854280d31ae442e40678152070a032c3210da20eac9b1886910d6526c3ca87a300c7428c1b4405984a235ca00fc2070bb1007600f801d012201a402c80c7018a02dc0328063223e0efc0338931131623ec23a83ab029a3894630931d02d2389c8658dec80cf15c488f80c700d2019c31080c922c20dc42b686a701aa25e410bc2592321035606380c5077e019c03486210c8e4b547e48fcb0b3e0e9c2d488d511c645b431c8596803b007c00e805900d2018c496847307d2085c4c185af01aa25fc8c488470fee25ac20285331275035600e801f12f601a4031857100b224b423982170b5e260c06380c90cda0314033806506de231c1df88f326ae0eac4448f7f1e1638947b58cb50c9605746dd80d51d6e06ec6b045af8b5e158449d45af80b224b4202896a842f43fc4bf856d00c643fc10b897f00ca16bc0fc81ff29f24cb444485e10b621b244a786e7246624ec09a88c68b5f43fc10b8059125a018c034847509f225fc4bd80c5016e16bc1078fc510a21f2496288a7073e5024ace94bc8b5f01a40318059125a11cc03294f9182625ac2028f1b0df1085e031806900b224b423a8473019202dc289840112d5007e00e805900d2018c00f929321fe24b44bf84750eaa137c2d782070afe176c8bb881a803f00742b8801f042e4b4c4c14217803a016410b875526de24b42b6806700d2188432380591f92236210bc01d00b2031405b806900ce01942d782170e4e4dbc94c892d0afe18846f98ec50c8e154496a47278b5e0074034806308ea137c969897f0afe081c96b91ec803f016487a889d125900762b88059003e43fc00e8727126622763aa88fe8e4f031c062801f21fe00741df857100b201a4033806511fe1d5446c83ab029a380c711860d1c51007600f90ff003a181c06480c7018a19b44bc897111de0efc1d594691272057c0ae88ea803f007464e8972803b327403480631c2a11cc202801d12861adc1f485612619007664e8e1500d2018c23984051922232c031806908e61bac35290ff080a4c6c00e80b7018e0c743038945113a1c9a00ec56100c602dc063806908e6032437586a52636101400e857106de545430390ff0cda1af40628065003e53e410786f907320abca9c48cb8ae2261c49f836f1196511c47b4c919c2a01a40318473080a32742b8875511fe031405b82170b5e01a40338943040e15cc64848ff8dd60dbc47f4e15993a15c402c936f21fe0dbc499932111b21f8c11c95fc9abb3e0c788860d1ee1327636395c099233a6c762860d1dad322e1d294991f7523ae03380631c7a32420e2c1c523f2070a457c39f05a513062608e26913b322c44e43c9a01e0f223aac06900c6529a393c0c9018e01a403286fb0c9219b470a457191d61c9c06280b700ca018c5f78571041e06ec0d7819b28c2019403185710232327470c8373115e1b242b68e1b1aba39c485b92c30eaa437270cc8af2136428446a48eb8de623ec05b806500c62fbc79b8069029a386470d85471c3a432c23a47278e4e3cf246ed04524411c9e37991bf0e4e250c9d1811911d615840fc816b28fa1d32393d3a3023207e4393856d0d9640c44278751029a05aa393d3a3023246fc37986c911ba57dc3939030a74701940318570a37f031405b806500c63cf410781350ae11c9e39393a29e7b01940318bee9e6f016446c814d0de646fc9b74e159c2a3cdc2a58f3ca23f01a4033911eac4b10148a356238d8e189ca9456218aa23902b0fce3f0aa23e72b0ec4c11c49586e357960d2c330ab41c8544980a651227e1c5231f853f867f0863eac2f18f432182fd23f55856194832314a5105627985030829584e7fb91baabfb053442d4f5d8d4e466a70fcf5d1ea2154470f542393ba16a44f853298ce219dc79e4b9f810e) (ReplayFast.packedGroup 6 0x274a898c0e5226106463548190914f07b44534feb89fe12ca4bdc39712f50f661ec8fea85eb0bd47f250cb81f2432a2f7c5ef2a29346e03f8d1a9c671ad47194d078a4a522a290c6cf1a0d040e081852087971ae41e5437586ea18fa349c68d0d25366e36b8d9aa1d3087487440038892000a86bc01921ad33960ea8ce493a700644e94cf9873a33e2208d5c508214f1635c93c4a26312e489850a3a4a2428a84ad41d212958b610389e8ac57081c4ce49d1823e26ca2b2c56513a158a67b78cb9087a3d9a0c8c6af032255622fbc6a70bed17d636e85f4ac4f1abc293852520460d72b0fd3290a7d50f61f984031ea91b1e37086c68beb17d4a1e561b848e095c1aa9258a7271abca459392a5eb15a497a560fa6fa408c1b05393865e4df46f590349b2f05346cb5329880e0fd49be92589e734ca479c40b784e20a2c147823705e201dc18e405980b202dc425832f080e4e4ab06c31d2a4d22a60c3900a859f0b3c45455fd8bea507a082c10502a5157e2b2855f151557ee1ff84b2a7cb0ee410981f6a607188430f9119295d391e09c802f07ea1d72214c47508ee10a420d4d89831a34a42cd86af1aa134a60c6859c96370e5c0158017212a3fbc14f818901a1288e5118b1a987f30fc3068d89260634a47234d7b8b5235ea86fc4fb07fe4f9486f485f866a217aaf9c40707ea40d2af7c5b32199575e2cf8d94a9231c5ca4855c9a8aa41c234ac40b0d292e261f58b88ab8f2b6c3138adcab834b9c8b941918b62064438855b98b422f0a175cb07162a0bac56455b78746413c5915591a5fe52f29b6c62d17c93f267df88510f923f24264936d23ae075468b4b8b87d62e2aac5d47b14e550460659410aaf301dca62555f8bd21792aa3c39f2811550605e831caa7f1944893870caa2b0fec2ff5513aa724484a71c66909194ac6026805103951a569588605025a1a52a6dc53f2132149429394bca58704942bc92c2a97b096c8e5c249005d426630186ab0a7d41562f785f126f90cfe91e91cb067d2da605d80cf0a251b1e2bd8b688d2b547435e8c890bfe1aac3529054867f426434a86c70f3a0cfc55c54a78cb20a5a598c565166127ae0ff89eaa0b3515482c498188162604ac954998b422f52279c50309e60342a48d255008611da9f2d28727c9521e1fa9044a8fb57ec5d954798bf618fa973c52325cd5186a8a955f08ed50f670e86b0a85302e4a1e54218caa1a0aa0fc6bf0a461ac2a0bc4f70a1203428e3d1c710d1505615182d29fdb4f9c7f6537d826e4df29f9c5c503de16729f3d58b0a814f66644936789fe4d9c878930ca0ab41542a153d18b8e178a9e3c31721a54e8e0fa80d0a7270fd40174197820e065a430c8610e014df6097802e9117427c44590aea53340cc130886925314dbe096875ca6cb19cc1e143438a36049c1a1532d820e04ea1fcce1d07f14c860ff9392a5b74b6c81b52cda59a0f1296dc1f925b54c3627f85e6a5db16a45af52dba8f217820e3c39f0146071a96bc14d0b524082969cd952ba2167c0b992e8a53319cc3805293861257225bad26516e9199e332866701a1412e20c83d7095d134e33284a709a645ba591d04b074a2c8c570528b9c4a32d40ae8eb69cab46a472a4d79811e35e2800c1ff200123ce32b88f31d152d860f692e88b7f16fc84848fb8cae3a2c3bf86a90d4a23ec1c6480789fe45722c6c8070b1923ce5b088f2a4d708042b392daa4cb43fc8ea5261a78e16c4ad952599c3a1502855d0ab0e1948865b9857f16cd45ae29191732ab216c48b54f85ab063e128f9c1ff258946f60ff91bca2cf045c6f5802e862b02ec8b3430f861e0c5406851efa29e1c4a864c39b2191235600c82ae839323540e451d596e6475491c51ed8b4249128eac56d16e52de6a478b788e4f1b5c39351c38db242ac9d551bf874a081c8ded28b281d0b661cf82d8a3670a3c8d9828a8fcf0a3c3f3828aa36703cc03c51ad8d7e09c470e91aaa2ef56e48a9517585ee3e52213c28b084e0a3a8b4c1ed284144a6ae38135225215028b0c0ed0155007600e961a8ebb00743ae44c7803a131a5cfc01d173d452600e960ea26f0074b0650ab803a42aa82ac01d20a944a600e95d6a23f0074af7511d803a56da88ac01d2be543c600e92ec9873007461c50cd803a433286ec01d23653f8e00e8fe29a7b007469e50d7803a44a2868c01d24d517d600e85f4a18b007488a4f55803a3d526fac01d1be9420e00e908283fb00740fe50b7803a54fa675c01d19d5104600e84108937007424d50a3803a55e284dc01d2a8d425600e9428a0e3007484a5069803a4d926fec01d1bf9413e00e95128f2f00743cb4d59803a3562822c01d29b540d600e94e2a05b0074a485023803a521a807c01d282d3fbe00e941e9fdb007486b4fcd803a4df27e2c01d24b13ef600e92609ee300748f74f3d803a475279bc01d23e50c4600e83109ceb007473a4f1b803a46b2788c01d22e93bae00e8fec9d67007489b4e9b803a4342738c01d1fdd093e00e824e81a300740684e3d803a3f32017c01d005d387600e8fbc9c330e546094e15840651d247fc01d0cae480c2438eeb11fe08d4a0a82a1062240b49ec42358cae121c77592b9046a1a94701c2fb1d1523fe00e80cf017a033447f4de98cae1dfc38686a70d4a16644b695349287195c2d8892d1286))) (q (q (ReplayFast.packedGroup 6 0x91c1ab92588677304c1cd807304b2143412b824706ae0e541dc833b08ae385c5658cff0de6550267fd47d0bf233fa70bd6370a85115e20b95671ab217e48ba433b84b2095c1238357072a0ee437891330be64754565833b0eba559c6ac86432b764022039c45706ba0cbc3568c132b5248441cd839d072a385c03996452c8f3b4c6bd863f2a163912b22cc132b52484422b835d27260e548c883b90de258fe565963880e71c7c02480732a89115e22b963f182656a41ca839b073a084c87792bb22862fbc02280792c8202ec97685ed1af5115eb1f95a9026e04bc22b91b2ac87542c9f656418e3e0afc25944579f72115cb1583012c5d58fe37888732c7d5516aa284b2ac7f304c1ca83b91b222b2c7a153eda7da0c7407d84b2ab531bccad44cd192723344044962aab5356a41ae86af18260e541dc919123aa2b2c2a0833b97420ceaad4d19118260e541dc91d52b522e84565833b88260cec2b78f64ab53304c1ca839d026e084c6c890ef17de01e407993e8aa8347542098436845b033c05e962f063a08b41444ffb8a0a11d48ad8ffb28ad53767c594dd05153b4e7cb8f8b1da60c04144436185e646ccad48360a9af0afc2f3547f8ada2faa9f4c3b929ad4de691c8bea9ef31bcc5d04f63819e4de2784c60b0c123c221f3c6a70d4a0f9a21bc4371ec63d842268f68886f3dbc21b8f789e1b17e45e9cf0d17a54d265a083a5161945d699f80cf1af53e5e05d80bd0cd9334649c8637018233427c6c5f926913e2e17b831c999b11bc2688ccc9f1345d433695412a4d3336289807708e50d9e368870106ce21aa660cccd19813e1e3158ba2877b0ef49f48f971f1a10fc7c44b6f96de2dc45ba949715b10ef6a3f83bd1f1611047c34f97889610e47cb562d81f60c727c1c1151f05583e5d085bd0aea3dea2b7c56f174d3f5e5a38be317ce4c945ef4929925233561d383ab15852e2e19782f385260bcc14749578d4a4d2219dc50d08260cec7b28f751716139c4ab46c78c8658b431e456f87d62e3219dc56f0d8e18b419d4ccfa4323354b0746e38d921ad43719033199e18b44348fd6ab87570c2f3563da3c252daa4ecbaf293a27e2affcbb1293a27f23a5cf7d1e5a3c2c7ba874b1ed5361e6c38be6a7cb44b47f28292981f084c6074bad975a57d439595fe981f2c6c6074197a1de065c2de93e4ac77339c238563997423d0ab0fce1d2c3d58de35591c91c39534649c865529a1389e2de857506b2389a193c3b924320c9a21bc4371ecd3d8e220843b1ec5444e0a68b1c9957032c7af952698572d6c7a14923a226082248acf65196a11547be490fab722732481cc2b1eea32d42218f6a8b87045465c8f6f088e3df2193d20b018602fc10985c3064e32ac4818915121e248ab18d20b1b3956e65978aeb0ece2e02ad4c0bb04e953961dc821329c953ee0679540a9cb2c8c1934e17865a40d47868e16a8fb10b439e892f019e559278fd3232afe195478f5349a9ca18f266ac02b19a93ea61098bee9ebf032c05c831c9e5732d421e8f6a9e43032c157932326913b4e18e95a89c8b0be41444cff886253ecb184b7f93b22ccc5198b7f17323d7c047817519fd38b62b38bd69c2f1ab45e990349b0f2f943138be09af70abcb174cd58916546a668c5f92c563fec3364bd3890a190a5d6cbad0ae62f4a667d47d0b4a56e2666cd7b0b422f12660cd7b17a915d679085a10ae90d868f38079008a0d8265ece451c2d2e2e5c58ba492af2e741f58b8288af484449c44518b0a3332227ced302c6361a210ccc1089e1174228845719790826795820912ae1082660c44f1982114c2258cd09983330422c8f8c997f38ec7168c669887342c6218d32889f32fc667844d089e3352667cccf08aa3ea2409c81318d512a625481932ada179a681cb4517ca340c58856358d5e14949be835e83fb1b7c0fe4d098a923422b18cff72c6158ce7fb91eb237557b608a8e1e9b2315acaf64c959e0205847004c8f9b22323c3048c94ac6347ac322562f99c618fa72ad08b1ca958b617e82aeac5718fc320808b127132fe7c78f8b08b632fa976c053083136463058d90a57700ac00d813a9e9702ec065821096bf4bb45af85a116d9108610484209e93133c2f04ca7a57632b2651cf49194e116c2268ca2994f32b42278f4a985730ac653843f194930ae2238c2a9f5f102c2864de7843a00146f34f399e723ebc79d86751f5157160a68b129ebf053457b435ba11635f43884359829a2c2a10cc35906b6014410c4f539ea63c1c3068f5e9e933d5c65384551e9146be28291c12c0a46baa6dc40529b550562c08b74977f27cc0ba8bbea793499453d419da79206748504837906e029428085e6a6530c04387495b811202144ad82d68307413c0c1802ea56b43343435169805a0c5c88e8397282941ee2ca81ef20f5092e2a2932904961d5288ac23902324ad24f6c1ff13d9126e099812d0935060e0c191692229570eb02820ea96752cc2ab555d824204944ca4e0b84b2382aa8ad4170d1552cea5985369c7f38fc84490ef2aba0794a7acde119aa058c76b4067a11246a487780b903ca019aa45d0891afa07942f1541d83fe58aa087c1532112043ca7a5055a32e570c82a92b493db081c4f64b1b83fe58b21efc42f07be14fa276c0231635039e07384eca1af009486b49d3844a) (ReplayFast.packedGroup 6 0x4747ed8079016a0c6ca688686823b065c60991d500a60d5c0f2807307360e7463182f305261f9c052802d22163ee41189157105e047431f4197982601cc1ce8477045a304c1ab8073032e01146318078832f304c1ab839d032e450c0f282f288ef304c0cb8357072a1814379883888e3309c91c419798260d5c039860503ca0e7409b8197045a490c8ea8c6300f20bcc0168427885e08220cbcc13073a04dc1cd807306ae318c052812f069a07941ca86c1084e11c40cb86f308ed065e341868508d60c4c0cb44778dbe196432d9457032f14fc48c846f0d56065c8e4941688e30c9c149828f12723ee4321962b250e58ea213d1b300f23ee4193829305e658ac86e811d005a196449784b3093a123447594e483cb304c03981e507360e5432a9323084e1a14161832f06b907960f28c1300e60e6c1ce83952286109e32a93232a0a1a120f2cc1300e60e541cd81e4845b46bc86941e58be61954991942105f24c0a0a8c0491fb64f0c03c411183ca49ba05bc10b05e501ce05b8c13073a01cc116847102160e6c1ca821708ee01cc10b8111016e304c1ce822d08e2042c1cd8ccd00a64aec20d93e5247d04461168073080e304c0888357048e1b8a088c22d00e6101c05b8c130de61b0430d8ccc816f11c4609839d00e608b4085839b072a085c05b83570221042e03b8fdb2b8502de10b85f3182644cc23880b700e608b41ca839b073a1b04085835d0d5e1aa41989617287a0f5cafc829327ca3d7c0a88d9c8217085c2f9913307360e741ca86c1069a014c95d91430276106c08584f9269e1b1c2408b8d055e18fc30a828b1ebe109a238c6f30d2611c460983950772085c5658f431c66309c5d6469398260e541ce822d00e61014565821307721a4caa4920b22e91a4e609822d08e201cc20386c10c370d34097853d19fd11c6609822d016e0fa42388395077258e2238c39d072a26a44948beb16ba048429d87fb109e1a4c81840b798260e6c116807307ea44cc2f995f3016e0d5c8ba40b786ba02dc9be422d8de6304c7ee839507720e6c11683570ca62b2c23882831b8511c6609839507363f74238822d08ef0d5c5658e16845b11c4666847108ee01cc6098fdd072a0ee41cd839d045a1c7c03b93310c3638cc56586f1206621a47eb46f18ada3d0a30dc53f12321aac29295c309ea421c99f422d982611c41ce94ab18260d34238839b073a0e5409b812f0a7e246466886ab0a4a08b499f8ed328f21232238c47700e6304c7ee839507720e6c89985f30c361bc423880770dda2b2c6e1cf43296a370c79f8f290a620c242b68bae997b32f471992390e8e57fa65ec9a9125221245f54471982601cc23b861b1fba0e6c1ca847102232dbc5658111077232f2088d1a902a635f4844802b0222166406681e526a6123230dc5f322660e6c1ce83950d820d341ab80b71af611c403a807702761bb4722810b0c2a0a2a238c5f322660a3c149827305f23d7c71e863f0c3611c26bdc1372c3d11de60984770ca63f741ca8838999b35ec1ae46538122150c12382572c6d11de6098fdd072a0ee4b1f8c1306ae0d3423b8073072a0e6c1ce81370a7e084c87786ab0a4a58dc5f7871f00ee1bb4722828b0ca64fb42588ccc99a33344b234e458dda18fc17c828a99ff1b7c35885fb19a111de609839508ee15147ee8839877258fa23bcc1306ae0d34039839b073a0e5489985f3016e10dc23b807704261bb45d093e88ddb542c18e447788ee0a4c2398f5f2a1620e221bc13721350cee91e8bea80e7304c039833b19fe10dc8aa839b072a1b0472286ed0d4e1aa42a0835d04ae44aa722c3571c8910de67f843723aa09647c44e17877232f4655908899ff1bcc21b8fdd23a910e61dd8430886f385c60984390696095c12c824706760e541cd86c119fe44ac379843688a7535c2298f2a886f0ee45658115086d44ae8959541082510de21b962901ea479a70bcc131c2e10e2929d2bb25d939168aa839b072a391492984129c8b45541cd839d072a30ac37686a529ba44b4b178fe51c8953762f385e1099e4cfc7ec84a327c5535e7b08caf088e3d92a55d14305e510e63798438a8fb24bc21b54798c7e0be4b2182889da718d49f68ed2a487490c29f443988723e268c88f88a7db18e4671cce304de08da7c4cf890676304c1cd8395082635ec1ae92539e1a4bb27c4c33b00e6304c1cd8d7b06ba04dc61591b305e63e247dc947888730cec609839b072a3f7408a843928fa00b467f4d7b98260e6c1ca86ad065e35ec05d950b29ba494c145443987722b2c7b38f6f08723df2615cffd29ad0246048835c8de3589c2a1445388a610e4658433b842e0cec60983950de22b2c1dc8c2aa5eb4fb4149433ba2660cec8bad6270a812e36065912d27a12dbe2f995bb23d2190a19dcc1306ae04dc360839507360d3419d8271236520ee5c689f517c629140ff83091075115e97a8bea867717cc8998e1d067618fc17c82af2a0a02eca55433b8c2a46ca039c33b182601cc1a5825704b2091c1cd839d072a1b0422b917516de44acaa0c4190d4a2f4a5b7d54127362dbaaa0cacb19fe0ee421b8cef2a8a02ec07d80f52a4d484635b9496a2eb304c0398e17848e095c1ab86e3ac6e150222bc259048e0e541dc839b0de217cc8ea86c7090e115c5d08acb0dc6583a22bd21104ae)) (q (ReplayFast.packedGroup 6 0x42e7bf8f7d1dda18bc785405797ce1d1c3488bc125ae2c4a01cce330ada158401c8bb0807f52d42b6963c807327649908af6800b009c1b78057022a0ce41ed91d502164a04143828504fe33741dc8039009252a456580791ede3bbc6b18f2f1e1e3e5c10e8005185a3e0a01cc3b908ae3bbc6148dcb1ac63cbc7878f67007e0ae410e823f0ede1ce401c90368217009c1b7805707b6042c08e802702870d44609411da3aa33741dc8acb2952170a085c02706de475402b84211b46082202bc10b004e015c142827f023a0e749408c2b03960d7c915820b041a199c942411d804e015c13f8285050e042c1b79281023a0e6c16d411d8d8204741a38cdd25021b040a1804902a244aa0a1c5f3028617dc2a14143a3aa0ee45658b5b1efa3cb46b08eed08060ae4522411d8d8201147fe834906a60afc03c80b5017252b408e8143067644ac29e85e522764b9c79193e28677475405e80b9067624649e8433ba57610ac1de411d8be61724360928d20164cb40c981071f8625142cf833b0c42191c1bc8b7307760fcc2b5811c87e727d40ff8ecc877715ac3a54379a3aa0de42b492d526da04721bcc5690e95015e964805684e729149c384a680af1b04a31805707760fcc0138e1906f2176402b83bb07e6009c70c827306f317cc3608355069204dc097853d06760de435843bb80ae042c1f9841b004e0dbc5b98437077511de5188159187910de1a486c10a7a0cec417405787e6009c1b786c1086e47543128056886f17cc1f98027190e0cb42a2961b086e09c494643f39c321b0423b83f30826128ca3185f30d8e2dbc86b43f39c320ee4013836f07e6475223bc0270d8211dc1a3c3470df111de23b90c9004e0dbc8ea8e190be610842098bd30e323fdc41744a7a3c22f8a23bc02706de475495d92531246009c929836f08424752227c95113e909ce88c85f30a8245cc0a886a71fb209e4139861d094e0d7c1cd82f922690eee3608541105e1a9c35783bb22a5015e2f9918f0a861a9c292940504e209e413987f9073644cc26982f90eba10ac31f913500ae127425283e28837009c1b791d51c320ee456585691efa100e3168d0287e72b2c5ad891487b70794013437987b60de414643db8be609c417c86191ab219121bccce70c410cee7fb861322dd0c9e5a789f9163a2ebc1bc8bc685132e9c5e08b47205627d20fec1ff1b29042e013836f0216386408a83b91b222b2c7be41e58d821892085d2c90215047676b83c11e75042e013836f021609fc70c81e5023a0d4c0a8c5410d4e523208ec02706de042c1428e1903ca1d5470c81e5042647541dc8045057e01e405c811d20ea3644a1492e902a22fac75a8e2682a30ee40a886c906763df20f2c21307722e845658b1b1d6d04768b2932c82170474894810a832f113c4098c5882a318b4aa68bcc8217009c1b7811d042605441a9810a82a3459408ec02706de1b0470c928f174247541dc82131596245465a8eb724a6058c6e4410b8a823644293815329f102968f58da30d0501ce6fa92b4804f01cc609839b073a079408e80a50216009c0a884fb217e100c1f9831b0e36022c81a835d050613ec34184d729890546379815100e604740858027014a304c1cd839d032e13fc0fe871f0092412a0fec073023a042c013819709fe48946098395073607940a880a5073a4c3489685e9192212bc1eb84190032095c13a82891e4243320cbcc13072a054408e810b1071054637980a500e604740858027081a341c0f28c1307360e743608151244a13fc36f9627206a1ac434186352bd10546609839500e60474052839d032d042e12c86010d5a0d72013c6f3014a054486c8073004e04740f28c13073a1b040fe810b064e091c12b834b0dbe3fea0fec151014a43640398c1307360e540fe95f9005a0f5c7c641fd98260e7410980a5023a07943609631064e091c0fe432797160d720a8c11d0a823224b134027814a07940398151004e104ca18825905e5009e609807303ca02940a8841b07360e5419380272216559c179950504ae42dc86e41fd869607f2193c25927ba08c20cbc151064e45d2052c1e500e6304c1cd839d07b60294379819688371a147ca9526814b13ec85f84b306361c7c3bd80a500320bca0cbc19700e60f6c7ee811d03ca304c1cd839d072a106c11683b9159638cc7a3847117be215c7e3879f042655247a195f5028a46a48fa8d8d0c160d944dc441ba752318c05543db9fba1bcc1ed4417882e32bc2248f60882f115421d8cb087b7065c0f2807318260e541dc91d510722b2c1ed84ff28fa56021edd1d515960ee4a928f3f0ade3e1c3158b88832f194c08ecc1306ae4644609839d032e014c1cd807306ae047463180a50de607941ca83b907b64aec8a1841b05e642fc234810b04fa54145658f4313aa105c9148f2687b7304c1ce819700e604740f28395077208b456583db1fb611a4345827d1e8e105e109905313d63aba1edcc1303ca065c379853d06ae1b0414782f30dbe419208ec6f318260e740cb807303ca0d5c029823124a604746158c1300e607941ab819700a608c408e834d07360e741ca91d500a60ee456583db005a442c27f883722ae240a1edc12f00a61b0436f83db082e48940174231a7be318c03c82f2823b065c609839d24a6065c0298c13069a01cc360812f0a7a) (q (ReplayFast.packedGroup 6 0x2ac056828d0176006413a411d823a40cc3c683a3106a0f0491848eb86de523c4bb88392c3633721c6c3db206640dc3a683a302d60e34ab4817328ea4e344f748e98b6e0eda432c9f9011e3402425c3db28e120e64fa81ff178227d45a395d31625204e0f3871084e733741968c870d8209ca08ed1e1023a40da3fcc2131636300458947ad969e2c748df8bd68e2b0abc80b80cb019e19ac38a47ab87b61e3238ad6090e291d564fc8755169d0c9eb0594b7064d1e3e719878d8dea40dc3e492c5144a0e9451047679122247c47e876712a51dee5128a2113221d9c51d42eb85d62f3a3aacb1d0ece2f1a3a5c01b003219ac33482af091a190a2fcc63f0c8217e42464747832a07b40f787108e7756d40258eb08e5744f438647199b6236ba37fc6af0d52585c1eb8191091a55dc06690908de3517406695b28dc71c1c4c343f9826e0fe49be46b588e60824932469392722f4c01746138c264722333c02f09164372329c657240611c6745870d0d063acca9b445788ae091c00286c1086e11c432946618cc247a2329c6570ca610dc34386a52a0a54d2238c6a51f1a11c4a9a4653886e421c4ab4645aa0a54da317c939005e49d431e86430cd60aba310d64125e9187e89d95c2873b081c1ce435fa4320d7a30dc6490cf5184e355929a8bef00142d888ef126634b489685e90d4e2e7caac45e58dba198c2f9861f0cc61b7446c912f0e1d17662bc8b308b872fc45a2457f800a195c36089430df24e7c9aa839506a610dc35386a50a8654d431e910b2a0a53f22b4c457000a480c32b86c109a645941a985450a82103435385271c3a58ac745870d055244f2269c657086e1a94253d5350c7a11c632b95370d065414016908688af0014201d2031bd216ec2dc8402889f49848b544378cae23cc38640578dba198c02b44298be6326a20dc2812a6d100e866953687e717e436e866322b6187200ed1b5030e0074358439d83fe263a0a4c2792b31001610b8e1915961b04947802706de001458980271c3200141b78b47237a27d2002c00502924b241ce8b1513ee07fc824822d28290e7600286c90d6a572c9cb906a84a3081ca374149804e0dbc70c839d000a09445a682950562009c1b78e190cde0fcc2018bdb167e2c2c4b089650da23eec1948da10f5e1ed43d687a310e21f04a998369209a4d8c1e282ed0292132468b440387e600141288b4d052a38642018b41161a1b2c20d8d9e880738640028251169a0a541f982b10cde15b4201441b9f760ca43d787ad0f461f041b4815f0789100e4328fcb2312132442388510f5a1f241e283c301c60b94186878d0806367c1bd88e9070d100e563891112263f221f9c02706de38641f9800504a22d3414a840316a62c8410387ab1f75100e5a38207078a1efc7e391d087e7081c966439d873a0eee37f9348873b48dc5f5438ba37e2892175cb13237e2d1a128d2c9004e0dbc70c83b904a20e2c1758acb077248e4a488213163634ac2bf8a3d13d2023c5c142eb87720bac1c5cbeb181e0e2a1bcd3e32b810bae36486b5073a45fa128c00504a213ec17584872bcd0bae013836f06f20eec002825121be11c2128c02706de0bac12843db83fe55aa175ce19004e0dbc58d839d1596412417543bb800a386432a93ad1e3d0e762c0922086f32f3c1bc8bc10b462f9a1c5d387089d0de658d8b131b2a2f9a1afc939283d09ce42581372c6a24ea11fc391047e064a128cb1b179e2c4c5f3824b8b4a365202cc20711c5001610b800480734f4c3e0400580720014013836f1c3209cc02c835f1b1e0e6c128884b04950d7e5f18be71fae2d1c522929310e101661398e1900720014013836f06be09441cd8d8f00b20de2125c24b069204dc6bd893925f60a94671437986f20e2c6c38b51163e37fc4fd438b968a2c444f981ff25a62efcae843798d921ad41ce86b528061ad458783bb16850d7e70c8d03004e0dbc01c96230d6a0e2c364835e84e7386401c802706de38cc139825107360de41ed83f316a60eec59043f397d60e6c71983f3163a0eec5a743f39c661caa1edce3316322d2c1ddd0330dea1f043da939084e7009c1b783791c6609ca1bcc0390d92009c1b78e3306f20e766c390a886f3009c1b7803926660de21c5ca4317ba525458743799c662bc45d2949717450d7e6c3952882a3014c0259330823b07fc4c8410b824228ca01fc03f02d2057c630403f98f205846f640398d824a3c34b802706de0f6c01c810b22e60d1c0a88647007e45cc08e403f807e0d1e5f5947f247105462f9815105f218fa0a8d2bf0c3d042e1ed803919ba091c643825724b1015e2f9863f05f2187a01fd23900ad00e601c8e19004e0dbc3238cbd1c6651fcafb856d02a100e62f98e1900720ee4013836f050209e4565861f0d8600fc7be8f2d1efe48f4339949c807f38cc01f4039807200142f98e19004e0dbc31f82f90c42042c235828d01f61bb2085c2f9086a0d1c03b82872b862e841dc8f3926f2042a1a3c2f9051a541c21440398e7638641ed85f317a64ae48b7863f05f21e3c310803923d2408c065819519f900e6002802706de0d7c01c834686bf11ac27e86ed05190d1e1a3871f08d212ca1a3c28d1ebe542c7f2908929f10cee1c583bf047f0e2c0f683908397084c5d094f882a340cc3a387a1281e2d4a08ec56d00ad) (ReplayFast.packedGroup 6 0x108c511404fab6a013c75842eb83de0342167c47904e50a861568385022e00ba139c647237509662b393f684af54e48dd82af019e0a5a123c0b9289908fe2b68fa2843313442678712842f19ac33480d082870134167413786521d6a098c29508f24482097c0ab0bbd04ae32b91450c7a1a94144402781f6143a00ec9ef0ab62762002c00528b6009c0028091065a0e5464386c1028604bc8628131003a1b040488027000a1b741968143190e04bc86286b1025604d42968091065a009c36083f2825f085ca478027000a1b740a18137025e08645d0821321de0f6cae28df2843335cc013412f81220cb4643802719ea04bcafe414984fe11d209bc091065a050c09b80270d82001436e92bb085104de36080270122321c1ca832d000a050c09b812f0bea0ab411f4143804e001404893f50292337208ec6632b422364a2882a111d1024600285e5004f127c3609291259200140138091023a08640a142318cae4eb2013c091100e009a10cc02704b2382ca90823081231b04a3180908287523c17540918122523c0a182ea8123523c0a18273004e024412b824722d60862123c2f31aed08660488247004e0474193832f07f2589c9c98218865f02d406091e72c190c9e05c91e7195508666839089032a459a048c143023a009ca478091023204dc179821924321d9a179c3ff106e4cc210cc09124ca04dc8d98027043252a461583f919560a4c417826f1d3656ca10cd6410c4209bc1794143804e382c12c905516b60474a478c2104310476360946302860472144ce03016d04768c8811d004e523c175880704e738cc10cc56f10ae1e7c1a4411d804e464408e90df22ca0d4c2a2854122e61034353835b0afe084c6c8827300f253e208ec0270d8204743128d76823b009c08e81cb890e570208ed191022a523c08e87ad11e61eaa08ed48f2322499408a86c1023a1d543bd83090c4a009c2a08dc108721a9c0e5411d820a523c8c89265022a009c08c854108721a9c10c81cb02390866889929517d1047652283090239072e1438f5f105e56cc278850119ce457cb04411d983e04720c8c8010aad02aea5d94c4804f4b243609291004d02a62029098804f02ac05480268277187c2ef410ba6762f9a05bc6570e563a2a056c6430c7a19ac8f4409186ba0244354832f016e113c3f340a9821602ac054834f065e0cc410c813a81530864085833102a60cbc35780ab291e270464e80a90322546c045848b204600bc8c8945b083601d40e540a981562704085832f0d521c5419380ad229a086419881530d5a523c31f82730e9602a4a2d8288864f3f7415ed51307ae4482056c0ab1382086405686ef064d02b6085832f0d5202ac4e08715229a086419881530d5a523c36086ff0c7e18143a580ad0dde0a267198b7f10ba12a43d188fc8433042c198832f0d521abc0558219199e48641a5834d0122113caf987e684e702e405e85be843302ac3778219291e042c08c8767065e0d3c1a68137015635ec19783608433042c19786ad0d521abc05589c10e2a08641a5888884331b04b0b863f012219a414b410b81561bbc1398289042e042c20180ab057a523c5f1835504ae0d5c7d5932d043255641098ba107b629145f7830905063a9a1aad48f01560bac8a185b12b0604ee09d804505e5042ea2d80ab057a0d749d482730512523c2fb810a84e70a2405582bd291e0dbc08c9595025e04dc1af86d922d6084c1c5838d04e60d521b7d17305130dbc10b80ab291e1bbc144436f81561bbc10b845701560af4360836f048e10dca4781190ece35ec08a883b24c90dbe22b812f026e523c08c8767127202ac15e836f0cae129a1b7d48f08ae04643b380ab057a1dec10b959506de02ac097813712720af436086610c5e1ac401683d9130615a4855863d1f720aa42db9127098e46cc71e90608cc304bc09b8939015619846bd82f32366045413e8fb919d1198601686e30ad23ee4154828b1fca17822b4d62b29c6190a144c2890ac22e9a22bc0ab057a0d743778327257e1d1c1ad8c890ad10c9e12c948f08ae38cc193885d0f4623f40ff878e8ad30d7412b8247057a1b04b1381170c5d10de21b86610ad115be81b878d2c1502ae96480aa89a74a5c632444f84ea416c99440ab8d2e02aa20dc11524ca104c5ad856f1f1d0796843868281570794055438b94420e2c51f436f921e084c1c6827387b635e2055c273000a02ac20d8cdc8157523c1b7827301560014360844f09a6250c085cba104260d541c683db1a66369c047810a8ad31a94a9a44a98242002c3bd808f2b71113e2b48272871b26e44df91bf13dd0d565c28b2f237e2baa1a4c1ff11f909ce0f2836f291e09cc10b8e3306922e84227821319ba395414294f88693085c139836f291e2f8c1a48cdd1caa0a14140835503fe3134184899086ab38cc81987c1258a29121a4c217291e0dbc2fb883884e723ac877834906a60d5408c80ab06de523c8c8827304261fe422783db071a401c254911310ca291a254c36f06aa4644a4790ef10950e361ed838d222637da1c6c3db20660e343e092c51f45113e3d587ac84e70014227800511d60d4c1aa9191026e0d241b7948f1072321c11f82ad2c3e09cc37884a922f923f64dc9511137d212e3fc884b148923ce1098b1b182d23ae8b9821711d502ae9d491610e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166429594bc80ab16548c8801b28121a0c31a82cd0c72022c04f85ff07ae0154002818b264643c40a186bd074252f414081c3299a1bcc36f418ba01e0e4a089c01b01161a2c34180cba172135c31a85ff0c020a5c02a80cb0b2a06fc2f140cbabde166412491368037022c26585ed228e464400d829707ae032c282850b0042249c9749083031652f2065c08b099617b48c89147052e0f5c02a822b03ba032c8a3919100aa17b408941dd9fc63d52089c1dd201e044a0eec6bd04924522089c229066d032e08991470456464400d84cb052e17b4460805504720f5c1f4809f01161af406581dd27be42dc89b836f2292217c7aa831f049a54e4323892913520eec2ad861f0686543a126c63904130b0c34241dd87ae17b404586bd299a093c8ec40cba28e08ac8c885ed00aa0f5c04586bd019653348e540cba28e464400d84cb052e044c28480cb00aa47fc9cc824d06dd032e8a381130036132c14b822b0bda464402a808b0d7a092485b91370412032c0ee86390d0a217c16141dd83ba451c23684672a7207ac34084c104c73c2c65a8f6b1ef63df438e8f2c8457044c2f691472322006c12486a709960a5c04590b70b32062c112c927282d082613b8225246a4872089d147099617b48c882970042148c00d811325d1079678985491c09044e1248fec81971ac41158113216d006e04585ed0036027c83789271e21006e2659147052e16548c8805504720f5c1f485ed0b22027c04586bd019607a40f985b328aa11b4460801b0d0a191c32a8639281247e40f286eb0de61aa41a88393041200fc494855b0775082637084350cde4b1c62182090386046413188271969098e49483bb0c3e4c64a874209827a22a20f2c6df045642dca6688a88037451c8c880550bda1af434086f90c7e0b1c804801b201e50cc150409f8efe195c26a91470d061a1414b85bb2145014602a840504c501360bf801b09f6027ca1b8262803708241318051009a0abc49f817f0036011c02a81e52afe43da155c1e50fad089e002837084131af442741c982be0584642417f82fe0abc1cc940904c6006c02a8051009a4ac449f8feb041a082c04486f903ca37d434f417f855e0e64a048227000a4c140e4893f04c6011c00d890326ea5554155817f073208e404492b1208607e40f1895d11f6082437f86550e7a12742a28ba120660cfc40c8b6316fa46845b546ff844e098c023800512060a5434483050502555411c8ca326ea40cc15d87c11426475c515420983f200149ba955509be421c42990710c7a133435586ff04122e8482b8b6682ff0e6448182270112243c279891102fe410c131491182fa502465d9536921f027c8ae935b04c5079631c81e492071aec427d27b055f089c15782c312491d56427843b08aa31f2131c227000a098a27ec4fd090e540c3aa48ff90e247421afd12106be47a247ecc0d21f22fea479d3bb057523ae8bb842a91d31ae498f474589f257ea06fc0d90e89000e06f82e10005231e7178e130a8e383a374c5931f2e1ba433648a9a9f22d544548c8102ca316a454cb55188e312a444c8a90b8d21968ad953e807f00fc94544c1a63a1302427cebd089231ea2b8c5711421212e89184311b46557a421d4d318a2059c0ad8c60907707fca524839a57a150a403c0bb22811fe66d28c7f02b237c23dec1ff13891eb6218842f017a32da3d5c589085d1e3e268866c8f1b275c3cc8649108517c67568ed11dba19d4755410b97ce042c7998b4684bf17c412f853e8663101419885fe8be317c4126860284bf1aac12f8e1c8ef7447416a4767847218123aac5ed0c0a121c056474ba7be54842f7802e8e8f158ca7f472b8bda54022e9c4791f690ade15b8f1c86fb174c1be934a8e2b167c97f8a968dff098caaa93d68de313cc25946ef8d6e1ae454646e39bea1a0a1e3c305078d1ab680f81ac8cc3002c6d882b91b7916266cc85888c5f36646834625826651242a146218a0a470487893a48c3f471c86745f7809a33ba29bc7fb0a6d17d6554857315250fde1fb802e83930144131409d813a07222f2d5a10c8619941f145bf8d5e4f9a242d487213512063d495e11aed0a2635386ab051106fe07b8b9e80e7082c10681bf095e022c2408072813f027c9974253890a00ba122c24504a64dbc88e44fd87324e742df436fa5fe0dba04cc4fd013116fe24394b08aff4284a1d89628a0314048274289851254d22b7cd490c2235aa2b4cf6f0c223c3a290c23124c90d86901865711fe4ae435586a506c23a2a280c2ad212913c61d1924e89531f2c84744a7890e33dc4bd86ab06c1127e08f834489370144882813887f30ccc1fc43498d560d2222bc479052a190a227cfc70f3e148208ec931023910de431900c8853213c2bd92ce88371aac2cc440f855208da204c54127ce55bc29f4403a4a2103a1fcc5fb25190fde012916887e71aac31f43d99eba1baa048c09123590e3636b8d96820700148d5405d80ba040a1c5c0e50f790dd602588c686df491c4a2436192fe25ac4a7435f819e580a1aec6cf254d0d6e0cd89ce86af3e148b9435599ee1acc2464353803643da1a7c3310c050d367a485e6869717b432194a72a710d264c1863c86631aac24d85428393005c09981c8865f10241fb904e865b195ca9c432996da138c5c34327872e0a9c1ba42f39646) (ReplayFast.packedGroup 6 0x3bd417182df1dee3bcc03887ef0fbe18e477e83d3092641e423d85511cae160c700838903310b9603581f901721cf2073cf0701ce3bd407b8e9501e60b9464643878b060a5a172c0b90aa21c7470040e780fa018407a8eff0976112c06982e501ce1fb440f838703be1eb2075c6771e0902d607680e90521001e7818007016a3bf40758d4101da11f2075cf03000e02d477e80eb191a03cc23ecef505ca0b7c3d38f0681d703d477f84bb08fa3bd407b8e9501d6058c6db447d889601c43f882e78e623932075c06b01720b9a05ac0f51dfe12ec05c80b50fe21fbc39887df0e6e03ac77a80ed01ee03cc6a08e9509264aa438c42e7a0ea49e2075c44b01ea3bfc17182df1dee3bcc0758d4105ce3be472683d519190b9e97291170b0616140cd88a71cad03ae07480eb191a3a540b19279212636da05ac44b01ea3bfc06984e909263504076847d1de9001e07a8eff1e0612ec22580071a8203a407680eb1dea11f4646805b01ea3bfc25d80d30fda0e1c93c91a91cad01c622580f508fa3bfa003cf03000e38042a48f00800f03d477f8f030976112c06980bd017602d40038e9501e20b9c6468ef5006601c439987f308fb1f747824077991a00cc07a8eff0976112cad3400780fa03d477f8f03097620143e58ce5000e01dc77e849308f901de02d8c8d00ee3fda402c44b01ea3bfc06987ed09d2125c2498ef91dfa3fdc780846902d23232225c0f51dfe02f421a8f01089610fc77c910d1df51eb672b91a91c011ea60cd819f1cae041c96847a78c723bca07ac0f501f60a4238cc71924f11cf693c871d82c61c6683a8db68d131a248c846ad89e612ba34fc6d5075619249514689890e0d7a333c0c92409187e06492ae8c03001454645bf9e7a131cb04457383fe0f2c9fd4571a6b653da28ec3231b9d142635c86f50f6a489c11c8c4122360c1414a88ae833b067437a44c1831e199a24ac11f245e0804356448597be001455b86b91a4e2c6223bc0c9274d10be2d088412482203c0fc90b4882f0134991435389463f6461b910b0826559c9399172869f523cad1433b867626540908a6c8677557408f89c285ab0a04379426f8a3a049c618422fa68629ea0a9c4c12c3905262d2886f219d05162ca9550826f133c9d140a9886a1eb4a54842f1b4600ac0a98cbe814f187c0a480a70d3e001455986ef0152295c55a86d107564a62054c00515661bbc81988690ae5029e00281450c0209e405480a7028a187c6448fb9026e0e6411784850b7e50ba117c26f045e0cea09bc0051f721bac06a86a70d524f9c09c8029020e416c1c940a78292051430f860104f609fc13c8265000a0d3c1a983d91f7204dc37580d5025e0414353850709f24f9c053813905aa00a4284912d04e904de5598aad0d9a105c52c8a6513da0eac09b4417933e2b2ca344353800a02a60548ab0869f0514644860104f200141a98ab1080a0d3a1a9c27f191205140a4861f1f72035480a8133090a09bc31f878f082d05260a2861f04f609fc13c81490d7642fc7dc8353115e125437584770d4e4f9c28285411016019c67688af0df237ec284c3b90ae200fa24ac14504fe09ec85f8685060209d401689d321ed0d4e0028149092a051413d90bf04fe1bac23b86a50a0a0d4c4e9850886a7084c09e90f7102a22a2053c0ef06a6029a24ac149028a09ec13f80050dd61a9c352847709ee125423984070a8204e40148509924e09d224ac5c10866366441c44778d12105e24a847482930014300869f028a4dd430f8abf0292137c2828aa907ef159ca254149828a09ec34484950291051613c85090c3e09ec13c8005028a0fdc34f86af155d0fde13280050fc60fdc9e48a75149a0eac0a683650e5221c420b43f787ee2acc52a83ab0ad6108c0a68d9b10d6105e8fa86470d090fde52b8ab90da20eac2b5814d06ca1e9c394880510e24064381909d1536167c55285230b2e4cdc9f141458c3e09ec13f82790d3e00143578aaf0dfe1aec3428005156629541d586d11f723224132864706024d8c13a886b003200a401690d70f4604fca75953306ca105c5318145295a0fdc93e847714111bfe0028a728d5f29cc3148aac8d3f09e48c8461f84f2464430f4661954e0c24503461f8c02001487f8ab08c0300144d0457394aa3264557447788ee198438c4565803255f2284d48f000a4644558449d8ce213aa1f9d48f16390e3e2c185bc86df01343004351a3763f7c80242c385862de21a1d03d21410cfe9e991d285870b0c5b84337829a40bc81087a3064f167c3e193690bc1013e2f6838f054e18141938cf3009d0b4619083ab28c90b0e87f8b7b15ba001453b814d0192216a157c1250ae61754150c7950fee4c1a13bd1dd23a1093e0ff8898849b46ec2f68683228e004c34284cb09463f6486687e5031a4ba2115d613268908a62a38c6883bb1ae453941c3837a0e820a8c6bf07fe1ea427c85e71aee1be499886af2c0a054425581bd074203ac16882cb1c3a0fcc6ad95d8833b1f243ce87b50339050e5be83a716550156045801b07ca015424680bd019a1b8a02ac01b0d16050c02a8113013e4b841f2808b2b220c5c0e186bd000a0e8437c41c382860154089809f25c20f94045938f2979050e00d86010c6a1a0a02ac5ed0c020f940458055028500762b2801c837f26c40478a188287)) (q (ReplayFast.packedGroup 6 0x32a0a2c1410bda46442ff81130042459468f95352a720d2c1c08fff25d1050692891bb0cb243348dd86812c0903b61049538816b542491a409ba8322c4a04bc09706c2100a04bc09b090e184c90a8ee50c8213040c6865b1bea13cc04b409b890e02d493d86f907060e142cd859d0d4e148c294809b095e12c427d8503227e440c20c80490289026e04d80b524f61be41c2859b0b3a14ac29183950e3e0504076871b227e05160a284c703e622a20a2c59d0d564ae2076c0ed0a061a2a05ac0890d421bdc351869d1a52165c05a8145095d02d635085971a521a7435186f7011202d40a2c4ff09e6504c83740b58d4252c404d90c30e35026e1cb814f016a3624a04869712b60c5c0a282db05a6026c14f84c709e61a1a0a2c0b5072e1be4a04869712b636240a78145053e0b243564145862e1a8c1cb895b05ae38e404d8eeb0d0902d60a783970b2a11fc05a86f9072e1a8c18b8d5125120e4479e809b0a06051205ac14f090611fc2ca808b072e00a400b8335082235441c88f3d06220a7c04d82db0de2502485f80b4829f491c2534145872e0b5c16d84b3054642da09fd0ef28a6150a087d0ef28a6043a086c1bf15c903d60028a5881e71adc35c8a4e81d737548f58de281d3048408f8a4e809f095402740e789fa33c2070c04b020e06d409c40dfab5e2ac205cc9b70c9226d205ad165279d02ce36d944124b90256aea919080ef510c8c8407195de001454586b90dea1e749d3823923222e72035c3ab25450006000953d1ea5011e2ee94e0807b4fcc2de4031abba095a007c5831fb1001e2af85f4800302d474a8001001e3232000c0011dfe02d474a803d0bba3c0c78080471e02000477f80b51d2a001c15f80791b6e005c0ad8030808f11ac2a38efa807b000477f8fdb007a36dc15f846b1df6011c7bc8f00808f02d474a8f0100023bfc48c8fe90a8e3c0a01ec0b51d2a3c040ad8e01000e506a011d48f0c61000600080b51d2a008c94080051e020dd46db815b0079008e00080b51d2a011c6db90eb0045011e05a8e95191a056401ec1551c01008e64a8c8c800300f470080011df202d474a8f01192a056c6468db700463ff201ec0b502aa3a52011c4692be1003e7808c9502ce43cc6db40018002113478240019a82125c01e83e909be0004007804700d6022c77e84ad07a20fb4002852f0046005445d813f024a36da035c305191a016c24b803d01b602d474a8c1900ee03847ac872f0e661cc42e487370fe6445c41884eb03360ac433790c705ea073477b82dd25560aea023c001191a35043e880b2801f00046468ef51a820b9c24b87390fc21fc44189067056a3c1c779863904463bf2000cd41092e00f40008015008e011476f8db700d63bd404a8fb10e72003ca44406b892e00f405a8e9500ee01ac3e783f10a623c02035c49701b602d474a87390fe2445c274819b0342172462f8e568063053c70040019a82125c01e80db1e0a0004783867100e21fc43e7882507e218cc2bc8f00800302d474a8f051912001c03c800100ee35041418edf0062395c002806b092e00f426f8c1b183241a478180b90ede1f3c97183f1001e0f3c29782431df604946db861728c102e624b80db0e721fc488b84e9034240cc2e5874d02e101de25e84bb1e0e41a47814031991202d474a800703c600c425a84bd061e43347c58f06806302d474a81e31e0a125c01e80db006201dc88b85c90e72431c3b787cf035e4b8c1f88db7001e04941214031816a3a540f1800507d2001c0cd82110b92578c27493110fe236dc3e7812107e1000678280051a82125c1f480db09be3bd433b80011cae00c427587ef0e6e445c0cd95e326221a2c4eb8db68063137c25c84b709763bec77e8f0307ba12cc0a240018cee322424b80db016a3a5400380b90062419c27784eb1dfa3c1c2e484b5097633ac7818ef71a7a3d2c17e819b00023bca05cc497007a1fc43f787cf0e6e445c0cd81a11b6e04f429783f0816b02d4700815f1e0102d68778db702ca3c02059c7331c9901de24b90ad222d001e0038c8d1e0232540b38db7017241d2003cf01000e112c07a8eff01a602e407480f11a823a542e880771df2125c059819b0346067c6db8e570f52064c77e8583096e12a497240b381d2350407a8eff00ee3be424b8f0101e23a542e880f31dea112c06991170e7e1fcc07584ee80ef01dc1ea8efa80ef03a46a0807d01e23a540798ef51e02001c07a8eff01a601dc77c80b5091e124c77e83d72aee05142c18e57033e073c059817901fa040485d8e00816712e4030875f20fe1fcc0598307139502d607a8eff01e23a540748d411e0202e489887ef0e6e4aa46db854b20ea380203bc0f11d2a03a46a0844b01ea3bfc0698497007a44c43f887ef0f9e1cdc2a5889d2a76024c700852f1b6e066c9754071897a1272003c00701ea3bfc78185cf1d2a03c407b8290800f3c0c0038efb016a35040388e9501e2037c03b8efc81bf03c4646803301ce03d477f84bb08963d6407b8ef501e2323403e806101ea3bfc25d844b01a602e424b86391df23bcc16f80df0eee1e043a1927703b638048c98e5681bf0ad416f80610532473410d8edf216e0b9c06f81db03be395c0868e0080e301f403080f51dfe112c038838b05ca323407980eb1de901c607380f51dfe12ec1728c8d01e6) (ReplayFast.packedGroup 6 0xa4c7fe80f100f201242a14073a3aa0d1c03942f5800a095a173c00500350b962d089e6838b07142f342dfa91e2e9a16ec5b710264ffa16bc81912f90b4e09285388593523c51042a3800a4dd214fc69110ad0a669e9881904b1087e16f821f21610a0e1138f5a83971ae49de41458d761be48b98523028a072a137d0d30a0a1bcc87a8287025d09b68c8901d1b59098e35c8c41244e1bd418282390f6a550c16940eda06621a43e0885d0f460eac9ea83c5061603b20cfc755033d097e0a68d84845f19541174235880a097a04ec39f0139025e04b8234808f03e402341d783ae55ea12bd48f157509363328ce08487012c41b422b85724ff20eed539052a3eca0c1c6b9281905fe10182768043018c01082c315c205fc4d581831582000c56b91910472427c3ca87c12aa5060e4d586b9232217b48a3823904aa0fa4509820915a2025c9f78ad504de2b4a0bfcae10d7a4644a61823902fe105ca9c8adb0c8e1b3493d935f1581008603188db0d72060c0108ad10bde1d2ca618029002e284c18495b704c1008603181830042236c8c8825b04925474822402180c6008424781830cde46442f694c30fca4ee41af4183a3221ae44d5885d203a08e424f402183ba19bc35c8adf2322571c8a3823904aa17b41f48a13004226ac993820915a65004568402195be464412a91470492096c11c8ae10d8a0084568869525862b4a010c5ed047219bc247818306be3f34010418395be236c35c839910ba40741a281192666060c93f8ad283bb2b8435c81dd214e2b7a0eed4c315c21ae48198835142619ec323864904562b6a031cad900c64e6c5ac885d203a0014ac5406396ea2b641d586d100c6271c0ee94f116cd077696d800503b9018e0318ced1651018e37f8ad916ea1ae437a83af0da20c8c3e4879d0e52018ca7740ed86424d8c90093cd201a13240ea92b2816b03b48c8401b8036530c551401b80362a9c05a8aa50cc2090c555869f14a5006e55185ed049a523c55490ff04ae006c95b86f28037451c2f6868b267a128c28794ad0035095ea478aa914a62a8c8c885ed049a43fc55591210c7a05fc323941d29350936a478aa921fe294c555824d07562674a0e92570f861e8c817869112a10936a478aa90d762aac529814d049a230c38a8dfd1545093652983ab1b2a4084a0e961524f6076a05ac0b50487523c87f8aa8845f1b6c9d08904816b2a8c55585f3140e451c8c883e9047202d49ae840514fe01c435b841d206608243c38869133a105c5538fb3052a54e4323936314a502d6a478aa9118608bc5538655049a02d2117d48f15522aac503830914a61b44115864700d5088e31386e5108e21343c1872504373ecc6a3867a842f0cc40be4211a6c20cba104cfcf08ae473a0dac523231e497c8d281b51e45077ea23807083b72cec0028a61298e076c10481df167d08260ed9625158e001453091911b5a1e7442885d91f7d076e0028a6103b601c4a238ac683b7076c59f820916762b1c002861f14c1076e0ed8b3a841315ac59341df87b250fc03841db964e15aca8e8ac70bd62cf4211800514c2076c3c9847683b72b1c0a686d70f3e1ffc1c685590746167c98983ba81a316c446c80d0839f15bc6ba40d181a223ba0dfca0d024a28ca068c943244616c406887110e261a9caac81e3042e16c407c85de81a316c469681e7244616c40688ceb0606135c0ef83b681a3079c1d181cf037e034417f83b30b624eac0028371125a1a9caac91a902e6165c943828b0002387c11c848501be42342e140d18b6224b435395592446076c06841bfa44603dc0df915103ce3cdc104892d236a083a104c1e70b62135c0efd301041d06fe07b85b10e221c4c35382f70b2e135c0df41cf8b62073c2cd85970d4e1c444b69120839f16c40e78713125a1a9caac896d2a71076e06785e9030e47ba0e7c5b109ae19ac69681bfa44616c45cf8ceb21c255620dbc6270c560b0a0d0c14d159d067e7638ebf087a32120ccd46728b1064e80d8a5a82f30f2c0d6415f823e27ba0acd1fd1031053e35c8840828b06dc79141419c523dbc2a58f7c826f09b463e41139a6a34bc2a88d0082032e642bb8b628197001453c40739e863d042238ca08007000c27f868b062e032c07b80030d7a17b427f86f924a200142ff95210d0601cc1fd86e32bce0e840f381e30201032e2f6800311921af437c84ff24a24ecc0658005062e17fca90868306360fec8ae80130dc63bac9ad81ef2bce0e84080c6390315032e99b80039d22032c34292510d16142c6fa81cd2a6e17b48c890d3246a4cf421886bd0df247e40898643130a4cd468f837324f638641c18385026e1ac40a081591f721b8468d90d30cde1bccadf85e1050a07e400181010ad65634463815305c60364117814529be18cc4118825103e1e4425f830d02b60f2a0a2c03302c212fc3a04101820231140b08d0c8203151c68440039a36098c20a80031a1605146b840038006053c6694003ab1a040426285511c0e319c0018e1082033cc47188f911cf60b8c06c810119bd0566a9b86de829f1df441341458aa2359a0a0c6bd0bda1be40898643232226141c180cb21a648d4a9b9335026e1ac400986de826f58dc8dc411381961a14928868b0a1637d42f689270bfe434c089802129fa04dc5b040cba4a205040a2939f0a0a))) (q (q (ReplayFast.packedGroup 6 0xb2a183c4a5099617e420d863e85ff07ac03f80810b9e456472442cb80fe02044b4868f03b508ce03f80811cca191c0f5800d2ac21aec03f808122b239240e185cf1cc61294ac280431b16058c63741c380fe01f4040896903b6228c98491c50d9a1ec412e8787045e468c4af400daac201ec03f8081001a509c0e1823326264eac31a86391cca35bc6758e4903d601fc0408657127a25c47318e5b0b9e228c184895e8467070c00695610db21aec11982cb204e020403f8e5d03d63a2c31a915912e239241e08e5a85970034ab081c304661c2c040807f1cd218fc03f80810be609749438e5f0c12399a119d4270db21aec31c902703ea566cab841c3801a313c989952d03da0eda006d5610d7600342fe81c32ac201fc04180811cc20becab2808300fe020473095610386405c11982f91cb2198c12e86d90d7601fc04188651cf2183473f41c3aac2003436c86bb00fe020c04090270386398473986371d1645644b88e51078239aa0e1d561001a070635d85fc801b1b6435d808300fa02046a78d1b03824c4c813800d0c6e585a0e0c07d010602046a7896d1a3506e63398e828367558400281c3037243d403d91090c420b2c27a81b30bc207040f786eb21fe171c3528595267d07062f0839921ea0bfc0e080431016005c85d88a885ff097403f807d0102344468d82f90c720b366878d250c16348a0d9c4f500f6188488486bb00fe01f404085dd22b206cc78d91c31a42344468d82fb05e218e468a8d131a4a1bf4456830913110b2e884839904ba1aec03f807d0102179c2ef9605041a45640d98d111a36131c17c8d251a1e18449438d18838706e403d84f9247e4ce4b02820d1ce20b2c0dc923f041a13e4b02933921ea097435d807f00fa0204884927b22b206cc0e18745095e344400584d5098e3cf409290271a4a251c3248940859706e491f820d09f2581499c86bb00fe01f40408895221245640d987451a2222f426382cd275a23320dcc07d010206e445b889522120e6445982cb11720bfc46691a30f0a1e8ca8888b085ff01ec9b342cb918a01f4040800321ea233412e84e323460c24314880d0cfd06e60dc9108858f1b4441641b9873206e40928293120e15dc16341b987320b2c17f81b90ad6241a0dcc2ff21ea0e64483807f00fa097421c84231ace06e473d42ff85260bde08c80d4858f0b1c44a82cd05cb233400188c4859b1adc18c42c7824a462c149890d120e0344163851b0006511434489088597242c97e87af0f46544446f42c7824a0a4c48b42c5a346521496242938faa4bf20e7c25d00fa02040e782c51a7e350c31c86091a95073e12e829300fa02046aa8639039d0b1603e860b0c1a35b431c95ea8527020c03e8d651a890a4603f8081221d0a3e00288ce8393443c48e409d8d56149c291852503920d5404e802e85170afc7ed8542802b0054ae640a9820a02a47184283a2f221da13ed46b003509c626987f884a7523c1ed41c9805a17ec0e44089811205120e4c2a50289069e0458252828b18fc6c0864282074b1c0e481028277523c5234115a846169417240458a8a0114af1410b9fa24f9c9bb8540821305546be85e0820731ac0b48df681ff023c24a40e981d226b40928992814320bca54842081230534211856b015238c48778dd280e7159c1ae40498d2e567410985e900e6012404881e92c0a0d5c7ec92ee8123567410986970bd201cc024820f01f20e5cace90ff02760514a61837880e71624215404980e64c2c039959d072e0124109800324c6523c07f810b1781012602480732b3a084c32b9341020501cea618091009201cc9e0959d042644b42f49265022a028425782cb1cea042416e40a1ab3a1a5c0508fdb044e329c1414091809201ccace85e9072e438c04895b1130a20bc9324091809201cc08186472b3a4f0410980d1072e1a5c15881f9291e03fc04891911562069c5e38ff11afe4faa0d3d37524ca04546da4103ab3a084c068869723760d242044091950e2e040d38b2e80e70124ace8213072e01ccae0813a80e756748968397299601242f4869721c602440508fdb00e50286af180a1096102464c295de80f3523c07f4049a9865674896839701220124a65810300f201ce113807280f33ff40788deb00f1040eace86970811012604880492b3a084c2f4869701a24994138810302123ee411382c7058a0a2a081d59d225a17a41098397020618e48f7870f0bba40fc4174271852e12346cc854282131a9431f953502aa089c38395ec8207567434b862f0426022c89685e9072e050c084914f0d7e1c3c31a94cd0a810246024808b2b3a44b42f482130d4e148c292852707c60244081810902873cdc88f4109811654dc3bd8e752b5a0b72081c52307c61a9c04582a50c723874387840d207e1ad2048c5250a461aacace912d0bd2084c1cb94cb21ce024499b962f022a0a941658e1d081a12cc07c854521aa3ff421381530da654a40a14091858a0c5c7f040498116567489685e9072e17ccacb94cb009218e408480f71ee20b345cf92e902061a9c29385e50c46024413e91d5068e103422941038206089c14787e71ffa150a084c0490c720e5c2f9808b021209c408185230a4a149c70e85e501421dea084c227051656c414841038d7e185408181090a8101262f9863f0c3a0b1c16286a7044e) (ReplayFast.packedGroup 6 0x49451784050eb900c687f81c3291e00c45e041c383822c94aea919124c900c68c88249228e17b405684010061070600290ff153e29bc0e180050c4e070454c8a9b26ba1b741a841c3a1fe001454f86c9000a43fca948a9e838300143138663153502a6a478bc901522d940e083d9178507065cd8005276a2a82054c0a917920014550856b038208e49578b04838346445e140a9815200145508b9b024a146c2b58b0506421b5c0a6947b253a1e6c3a688010ff652ca054d0f5178a108c2b58b05029a02a20dcc125054106ce15a82b91dc106c630c8274835700dc8b841a9800a2aba0d2c6992149020e6498cc90c22336a040c4cf05d501fe32b80b480fb1af437c832d2a620dfc04f407b950e26940478a0c8013523c03d800900fa001444a407d8012020403d807f00fa07fc08f81a50eca407491788968013020c0028081036200240ff81a900360a0c3b488b10f8e495c87f88d2835302040ff808300fe01f408f81a50eca1da480e87c7245e0d14476822b2869020e041808100fe01f40ff811f058a06943b2901d245e23e400188f08107001404081ff058a0b92040c00910f20024002887700f621d403e8081010643b49d3408384724644443407b8012020c0d5800500f6070c0d48881110a21dc7db88110f6a4bf49b9887a835301ec00281ab00fa06a40e0894b092a23920d4c07f010601f445f81b9003501ee0d881b30db200140d586bb001201ec03f808317f242ac2cf81a91022162c44088bf121a047c14941a9800a06c435d8bf9001201fc03e876b0f6a072497e81a910ed072603f807d035221ea0e1c07f0106070c3b28761203a40948c180050356002444088bf126e049c91688e4838700140d5800900fe01f40e18881117e469c49b41c3801201fc03e81a9000a21dc43f81250ac2462a0d9c1b30012224c0d581c112a906ce0d981ab03860a3c1cd8397117e553c48641c38366070603f80830a3e01f40ff858c8367070440781b2838306ac00481c1110106ce0d887b3268e06ca0e0c07f0106163a0dcc2030a3e16320d5c1b90356070c0d581c10362002400280d110ee22cc00d839722f2080c8b28769039e1f1c60581ea835708bc0d581b104ba070435d91790eca40749168967023245cc5fc890a8357072412e822f00fe01f4148879b0ed208cc0d54291846648b212ec25d039307040dc81c912410a3e88481b084bb034447681b10db208bc8bc87630ace1752117c1c1001221ec1cb9165001206e444980d1110a06c436c82af10fd070600481c1000a0a4443b41c1837206c435d81c1045e09748b981190526518c469425d800a034400d829304670344002811f003508be0e0807f00fa08bc00280d100364dfc038422f837201fc03e8947045e1ecc3b491a7038508be0dc92fd0385070603f808122f21d8484092fd06f60e8c0e041eba2f21dac41093130b3e156c82f41cf800a22f20e0c1b9036207040e1c00511a507068bc876b10424c4c2cf856720bd06e60dc81c1038607269a381b0838700240dc887b03661ed447f41c1a2f21dac4108258837306c49a38009037221ec34b88b30d7201fc03e88410e421da448581ab023245ca0dcc07f01020e9c8e281b900fe02048e287b510e24c9412e90f5036106e60e087b30ed21a5c0dc41c1801207043e9888c838300243e988850006221a0dcc009119a0a0c4628003003506ce004807f0102471443d41b183621ae414741b1a2f60024447807f00fa06a60ff81a880130024147800900fe02040e48399001250244ba400983660022058c3090d3d02be09282d0801b04940384009a7720024006807f010601f41dc80af1242235c1d58e730382357a057c00d00120ee435d807f010601f40578901074a39cc2fe8d5e815f003400483b901060e9c612807f01021a3a004c005015e00242cf807f010202c445982c7116102c6004859f015e02c40ed88d7040e3652058c07f010220b48c286cd0da208e412e887311e102be006800925c225a449086bb00fe01f41dc8901074a34548ac82071c95002635d807d0102002405780b10bfa354a058c1b104ba02bc006956101624c8c11940b1aac2003405781b104ba02c42d2807f00fa0204456892106f61ec43c391a326462622058c00d2ac202c42d286fd038506c630380af00120034ab0807d01024a1c0dc81c30b4a06c40e795ea836306c405883b90102081c74f41b98c0e4a1c057800d03d606e40408f250c123c9a0f5c00d0771073e2a891a91a0906e637e80b192420e9448040afaac202bc31d863905f254bc17c9287039d02be0e0800983d618e40f5800d2ac201fc03e80810c7600246908e89015e3a0434189711cde19d44c4891b0d9e20b2057c63b127a02bc49388d4801307acab082f900fe01f40dc80092a0a0bc407d8019063a08bc12e82cd015f1294405400980121a1449e4009801202c4057807f00fa343c6928d231a26449430583ac837307ac31d800d2ac201fc03e82ff1a3a302474282cb0d060c1c4b881b91cd90b2e00682ca85ff07ac31d9561001a0bfc11980b512b10bfe17f8683060f16944c442ff8b9e1394162889b115a4ae42d1889e858b01f404082c4846701fc03e8081061507ae03f808103d63994119830705fe398a185c96903b6228c4af91c52332468a17fc08100fe301400686bb05fe)) (q (ReplayFast.packedGroup 6 0x1dc87a802100ee43fc5bb427580ee008487a8a74849f07fc924926d24ad018e002827504f229ec031827904ea2b84190824f2a9621ca13ac2a704ea008415782bc85870eac69d42bd84b60b9a157c6b905cd0a9e13a824b840e092a13ac279000a0aba127c24f00c5096e81986f510d209d2127c021049e001453a424f804209e45bb8adb00ee005c12d40218042530c031402180ee018c00b82c300420c2413c8005055e1a7c53d824f0d7227249dc959f165900860318279145601dc00b82c3000a00845004279a1fe01da010c0090041093e184824e84b70024161424987560cda0f5c1eb003508ce64c827480ef523c03b40098d72525c00440cba32e102c12d824926de52f203bc077019508ae089817c80ef2b7c03b80628437523c87f8ba683eb0cccb0c41e7a05a43442f184d722b212ba0c0c18102be034400286d903ce07d46f286a51562000c12b931b141a0c248c882390576451c14a82bc83eb079c0af80050db237940c086d9000a2ac436c86dd0d4a000c904800504ae530c4648a0d14f220f4a1291910f0e08e410d41818d86467c0c041e7a76a06060c086d9291e2bdc00281e71525060636c82de82bf06040af80050db237948c041898c523e720c0c1810db2057c0c48af70db22c4c352942b07d2180c11c91e4831306040fa9447031107d636c8181000a079e6f28d2683131b645d341818db20014549815f0d4a2ac498785fe82ef1a9435492d9054e22d4359830e82bf1b645d0414982be006a08bcfa71f5a16147434115932e048453e4055845623a2026c36f0ae1005e00290ff009a000c00b8c97285241bc7384017809a004c02681f503e607bc05f93df00060f64a1b8dfd0b7a015400b9137030204f4a9186ea8107323c041410d8a8e588204fc2a11ab9019e2c990d4809b019c026409183ce528a033c2d50fc5013634590f50dd61a942ff85c12986219c37990ff0d0a49443f1825b050a08e49ef800509be191c0018927009a027c08a811921de30e4083802b00ce260482292e92b92040c08b8a97068a1e6c40e856b188602440a485da81233304048810c822f1df4222845d198d045602686eb0d4a249c345868524a21f8c3798285000604544c08116822b013437586a5124e1a2c379868524a21f8c1428003022e027c37987e3050a1a2c87a86eb0d4a17fc2e08003009a2d5c3be93df0d0a530c395892710ce1a9c87f925104f21af43a5919d09e649ec6608189042653d461f8114813f013437586a5124e1a9c87f868524a21bcc3f1828527be001434594c30006027c08b959322124674395839916be084c19d87bd1b51045ea2a95c901fb4224454409f809a1a2c87a86eb0d4a17fc2e094c310ce43fc34292510fc6096c379828527be001437080030cde43bc61c81070056019c82292e916be027a033d4c30d7a1cac93d813c809b1bac352892721fe49443f1825b0de60014a618435217e0f64a8a8dfd058a07340c48067027a0134a8f406786e603f434586eb0d4a17fca6188670de61aa435387e304b60a1487f80050d0a191c370866f022e422c0aa8067046630ec16381770eb220943198c9f190a0f0465c42c798da31c40b28c48846708cc413800b0f3203a40b1949a846753d40b48232858b530c1dc805529d905260a4955a855f0084526407dab3a01f2155c2392bbd09d69b1920109920eac19087c90f3a1ca41e183c5274e403407181d504e90a86784856885370e6428042978c5a199a0f8cf810b9a3aea089d4c300f902d6190922d0e4e1e4c2cf879f29d21c4204fc2130f7a320c76d8827022501f605a953107ca0cb48a3840b05560cb4a98809f12da0bec974807d227902d6002832d016a4644026813c816b54c41f286572a6217b492891910bfe1a0c14b80b52a6e52f425184cb10be43340f88054852f17fc7ec86828527001454a40ed847200149338a9280130024076429180121dd202ec00900b90a3e004907685070024a41427580124aca0f0c00903c109b6004874880230024008425d801220fa11dc00920d908ce0b38daa845f3e5c3c784d1186e5802111cc5d0b5d07ae5358a8483bb16d42df41cf89ca485c41e91910c8e1e1c11c81dc8393568424241c39ec633ea0dbc2071469039637d8031a1fe02a2000c0a90062523c00090ff178d0006054948f01ca499487f92030cba121432b852122ba1f5ca9b865f1fb23f7c2fc8fb900020a1c23941a39c9e2ee2072c0e521fe2d8a072c65f036e1f5a018d48f015243fc01894c3178100c605490ff00622d8c07281a314760c2400290b3038354e414a919104720aea0dbc5ed228e232414b41a3834617b48909147119257720d1c63714760a541848005216623ca072d0ff178100c605480310382070c0db81a303922bf433180e50c4e2ef20e4d191047217b48a3866311920af414a81c88347073c57e830901ca189c5de959904ca13c48a5942c81cb00243658309129a0dcc902872325821b948ef888304760bbc1d48119108e214425e87830f924b140fc80e50e921e0414d91a3011a068c2d389de839f46442f691bb2a7208e44648fdf052a565c0e4c1c915fe1b2411141c984da1e147d941b78cde31d40db88f6838702a40e08a29146e070c31391471472100436e866306a1070e8c8825b049208e436486e5108e1e541a281191142) (ReplayFast.packedGroup 6 0x6841ac885d241e200c0c94085826604b41ff8085034e12c2042c133025a02a404280a30d25031611383471e8902be16286f881530b1493d80af291e02a2057c2c507fe35dc37c9331072e090a054c00507fe451c5588b13179e49ac4fa4055823209f2026d0af05665352018c14d15cd0046324867c8003001402680111532005c54e800102b20082000c011153201341ec8a890d6e294421a80010756005c54e91e1028e2812008c04d00621bec00882b100aa172406280af01520402062c0c500aa072c01840c5818a015400886b9009a2bf40809401039e2b8a062c0550062072c02a82070b92004415880310df6013457e810115fe02a432483d90f8a02c6314802080ab0044018804d02ee015457e8afb02020f6401090f515fe043c324862910661f147e381f912564d2a02ac177002200c402680c50162015417b922c816301345d98bb5002e02c45db4177806201340bb866f002e04040318b9282ef03140088031276a2e5c5ca80b115d9043e026810115fe18a430d40c5a1ea0132008c0c502ee2524008817b073e00c437d8afb17760c84057814d205e40843d087290f46043c2d6879510e21f0c916936307860f1408c828303f205942a288a91fb638ea0bbc03102ee081c2d28d9515f905fe2be802082f703140188a35036e16946ca8a16818b03140bd41778022551c0bb817b8062285c1908249142d05de01894c3142e072c51a4031806201320a5c3a70a1102be0e581de81531ae405480af23c24e0c8ed8bba815f285c51780af1469051618290d282270b1493d40c5858a3f54008406d858a3f52026d48f1782530c0028a9f009a025459c404d9606013437d800100220e640878227029a15ac70d404d809a2f1c05481131702031401084e3000a42cc0368485058e5362036ca3b009a2f1c0028a9f015221cc11c806c818b00440898953018a0ab40a2925d2c4a0cbc7e28b99071233e4a5041458226013406282ad178e02a44a98011090a19243668005216608448a340c58bda44841f28144809b031400886fb0bda0132089cbc1286e2f048a38bc108162e641f48935004101b60368b390612222a072c6470c920722062c0a902262f02036c2c524f60042035c4e3004101561d587930f2a3f1c3e092012b4a0f12008d48f00aa0044035806d018a008202ac05500d607fc008806d21ea0004002935707560392062cafd07b20314576405580d607fc0368011000201549ab810195fa005c58040558022008402a8001000a2a742828a512bae177a035c10100da01544c6806b13c6000c4ef406b8022000487a89e10d9a1924184806b135d0406036814713be001402a801100424f1c87a800102022a6c54e81ff28d20eac528414784aa1f8a080c6eb023e483c4749419158a08e4473817680db0044000800513ca2a7c9ab8b0280230044a478bc100da0044a4781ff028e047c02a8003178e040411c83450f2a1f049628255147504061628011291e01b40ff8147023e0404aef8b81241e4fc459c81ad011e2fe451d4147800a004454f86c90b0205fc818410180da00440028101153e2124544410180da00141ad8011086a523c080938b173101b600889e50d9200142c092331335004600890f513c210d402a856b1096108c4ef80170312278a008c0550022068c21a800521ea1eac37586d901524d5c57f856b08463e743148b0100062bf2008c00504be15dc0d1811f03fe04f46d385e90aee06e43a6811f02e201b40b591f1086a492490f943f028e052c3fe83250ed620ac0bd875900220f3420f842b1ba5097e002813d0346047c0ff856b1b4e055412f8aec8347001402a81a300062a620d1c005153a00140acca51029a15ac21a86eb1c7e1b6c3148a9a81cb51a454d4055800a0a5c02a80171532015407280a902b227740e589ae82b302a40d1815915f5068e9ab80a880ab0154a478bb882ff42cc42c4055800a0a5ca4789e5153e080c16f8113015201545cc812720a1015600290b3291e27940d1817f16722a7c9b98a3b023e01520bfd48f1782279414b817f022602a214bc29705a20b541658005153a2cdc4f182030d72276c01842d585a20a5c00282d51336297c101817f0002139c2b188e3074a294216ac29705a20b544de91bf135d0b5616a800109ce080c35c856320ad0b5635c82030012276c56242d1852e001400d89dd0d72047c7fc827c852f0b4414b82d5176e001400d800900610b4616882d5052e53c401842d585a22bec0028a5116022bf435c804f1b76285a14bc2d105960014859829705aa0eaca47903917710b56a478b02852f000414b8afb1606080c273857b0a2d0a5e00082d5052e0b7ea478bc085ab001454f801b0d9618b4372820309ce10a214bc001052e0b543e0879508ed0b565dc8203009e4b1451d42d1935e00144cd89e30012278c002899b0d72277400084e7277d0b361628bf88597523c5e3415982b2096211dc005156507563c987951f8e1f049b2870081c7038c0ea823a858f18a43168484858b43ec61186bd0d761afc360856d174e4ed45584023886a008a15ed22703b50abea47848484f3523c2ba4275962a19245884077a7b64e0498a4021800a0082031c12500c5008601090f500ed018e1d583210a360d043c9879b089e1fec29a402184f209d4031802115b60a9e190824884f3)))) (q (q (q (ReplayFast.packedGroup 6 0x53452b86b9161e0ff4205931b0062287425089b5025a52f48c84383865a05341a4ce310696319a099c377000a035437590ef02321aa487f85c101620d24ab6813303f2177407c88cb21c60decad98f631e320e0c5a88b1f074a054a1c1c38301ea1c1456643838b5236521a4c40b17ca2abc1538b1082670d3415f90ff0a223e5c09983490c120d2c66b438197ca2c441d5803e86f7177407c83799196068a099d0ef057e43fc2e0834d0a2203eca56813286ef089c7ed837706f232a41a591191e9d0de67ed8377065e0d2488c8ca486ef0ddc7ed8cad1eb60d5488c8f5086ef3d5c1bb8f5106b23d6a1bbd10d017a3d5c7ad8331098632b2063c4cb018d0dd62d485a104a90dc61c2831686df16940bf905e863302740d340e783be07fc18c80e704ad0c6603f8221063240dc1d582ca863307fc0ef40e7809e40cc3e092c503cd021615b8318809f077c02780df05a201fc12b837105e2215c81280e706ea006c70a808506ee0dbc0b9800086df013c1b782d081cf037c03f825706e20bc40ef804f05a2215c812859f01ce006c087817520810dde04e800686e30ddc0ef90331032006c1b8859f20be001c016817e86e30dc41bb8857204a077c04280010a320274163800728e50216027808486ef037c02782d103be0dd6087817506dd0dc602782d102e60dbe37a87b52aae0b2a1b5c43507dd0086230802086c3117c010435f88c600821aec46500410d6e220802086b310fc0104357888600821aac447004101be037802086a3116c010434b889200821a4c44500410cee2268020866f10ec010433588aa0082199c4e700410cc622c8020865f1174010432d8ad60082192c42300410c762c185c68637160c29641958b060652000c59900010c662cd8000862f167400042b7890e000215ac489000106360c680008567122c00042a98b66000210dc5b90001063e0c78000830f061c00041e58a560002008c6cd0021019ea8b806681db005c0764081810e02020d8c301036101f600b807c836b086c5d440e78406175a027c04f01350396a61809a81bf0b34072825704420b441d380df0c8e530c9ba939504c10396a6193750442215c84082cd05a2039406fc2cd05a20884a61937501bd039607282952b120b2a06fc3a703ca41aa02bc05704ae006c159884105521fec40e8001036a001c163853307d2039c809943901be137c35595db0cf10ace9ba89811bc90aa612b801b051200842739062851350dc04d40578562015a0dac1b50816026a114c4e505e1079636882ca836701fc7af800503be01ec1019161218e47dc698419f8d7201ec5fe414f829e1da40bc415f856a057c6a682b31aad057e0d982b6825700140ef410daa56150a05fcf7d0a9638a204bc0bf021a025c71b410d8c1208a205fc10d1c6e15247cf409783ca15243058f9c80ff025c03f40b7833e0082051c46f077a0082050c0a10041025e8ae8097076a02fc18b95370d0211c438985bb02561f5a04bc09729261a944934097aa6e1f5c07d908280ff262c05b807f0d4a194a03fd5350c8a195c31e84892a6a025c901807f062e0aa40518e8b0efe057c2dd90cd2a2a4f8a051d5350552195c31e80971bd21c242c880a282573f64353853f02bd02de8ae812b1fb20a2418b853f030202dca0891b0856b3b8469c82b51dcd012e025801a862f43fc188c00301350c3e2708020842b01c481c81c882fb000c07c941702fa0852186c855004106160c280008137523c04d4085a91e0212072d48f01c903b6a4780ec8617523c5a34149a91e052203dd48f00f506fea4781be860f523ca7342ffa91e234217dd48f11210be6a478aea85ef523c51642f1a91e2a1a177d48f171d0baea478b8485cb523c4e642dfa91e27ba16cd48f13f10b56a47899085a3523c53342cba91e296a163d48f15250b16a478af6854b523c51942a3a91e28fa14bd48f14910a3ea478bd68507523c5f64279a91e2e4212fd48f16a50956a478bda8493523c5904245a91e2ec2121d48f144908fea478b4e8463523c5674223a91e2cca110d48f157d085ea4789be8423523c4fe41e7a91e28320efd48f13490776a4789b88393523c4ec41b9a91e2eba0dbce771f0216147b9409d8a46000203ec07d042d022629185250d56022404e41a78b2e00020d1d2e9000106861d1829b1595064e1d1918d159506261f5802082f71574010417983fe047c0bc417787d20b4a09fc221051d026e0028ab1027e026c4fa41618546217204dc11f013505663a38020824304849248561275d04fe0898b47027e00145588113168e4dd41918261244e465437a903721021e740fc83770afe0acc1cf8a4482a340cc37a92270f821ed46454147a53e000209fc3a5162504d629b879a81a303442db81dc826700fc11183c11d8a37bc0b08c7c821f03440004101858a079a062c2c511d502a6162961681470b148fd4099858a4562016d50d0059012e63b81da808b1b5c1b5402d800a00b402583ff027e01141138fa8810b006c4d2923b14cd012e6bb8745009600b40028480805b02a41ff802d22524c5c0a8402d87fe15140549097005a16f413c83b9018900b61188085004a00b41ff8099054a091416c409987fe02640428025026604b449c8135023204fc054909700021bb4a478695044e4dd40518e1b1c1a38b4184823e8147) (ReplayFast.packedGroup 6 0x25607d80a9012a026a054c0ad000a37940d982f1011201b40e781e6811302b42e4800501f601fc12b86b906464f2c42e8239205202240dc8fc10a66573c04d40898112001403f825701f60c8c0d4903a811302b42e4800500fe095c07d83232076046435c8857204a48ec16c80a900f210bc7e080890a81047611c8274815b02b4036811d01f6001400d8149241d0476056811d015a01b408780fb06e601fc00282af0262013c17f81df26ea37940ba823502fa58cc1928c07185e55b40ca4131815a03ec057851d00f102b60028131003603ec1b9809b0bda043c8c89147015a0e1c00780cf0b6a19a48f785e28263026c04a80fb800a039418180fb021e044c098801b05460b7c0a48572826303ec08783030226094c03f80e50262067c2b381b328ea02a20cfc3030226039400286b9033e077a098c0fb021e0c0c08980e500fe001417782f705e20bac9fc82e481f703ec18180050262044c0ef4131843203ec072822905aa0b9435c883d01361bd43ce878705f61bec18491e107460c2c8c894db047207249d38fb311d21eec098422982260c0a10cc0fb060601fc08982d883670014073419f8b92066c03f80050d72079c12b807b04520c2410181b311f903ee00280e5033601fc18681e704ae0bfc03d830906364dd46f294db02fa03ec8b08717183903ee03f800517f6067c07d915f0432144218dc0050336039a186c0e5208e053c164430b861201ac90b88f50c8e02c4a2882ae8607001416886b90462349c18542dd8b525262161c005058d061e0c380008567023c16f42a9856e12aa0c9c19304890a3e62a8dd9065e3772080cc551bba0d2c6e840ff9d9e3b2c2c28e528197081c4ed40a9851e0bbc09d80cb01520b62065c09b0226025411f40a981fe0fca02bc1e706e6015c12b82ff0152167c0658de503021c3438886470606039c08094b905b9032e1b9940905fe3c342f680cb074102a60f3837300ae2604087851f030237941b98f0d0bda0aa423c86c7015200a418d42a98b0e043a14fc189240d085e10b8127044508a6114801a82631adc7e981310575001e110801b000e4e12114c22904ad022e045831684ef17841a6831c84eb464404d41cf839e026a132c3992436061c04e831703ea1894159879684b709140dc80090589091e08395728477060438741cb82f64e220d2d4530001065e0be8bfc81b704f45ad8dc481b3036c06c8dbe83270884093821083070694810417d84ae01ac17840a79fce029a0afccd908a231ca09bc1371d863b441a58c7e826f04dc1ab835b190904de63e83511d8d03be138819706a20d6c09b40a78a8a179c2f08fdb2aea22a2039c3fd080a17aa018cc3d0696057a008c01f21ea004200fc09b080a0dda008c011003e00c40c1809a803f0044644801f00fa026a00fc01f0022026c03f8211000a088435c84df07d2102ca61827909420a5a00fc01100e6007c00882af0062137c1f480b101360014147840b003608ac17594c30d720b7c25082a2803f004400f8073880a026a00fc011000a026c2058031030608aca2a8c890df6201c0be80ef2986007c02ac6b903be01ec1018bf6803f137c186401180224af400f8031002e01fc26f800500aa2acc00d83ab00e5015603f805517a246fc935819280ab0c840e59357058627a43ca8ced00aa1502010c011002e01fc00f803109be0fa400280a700fe0084559801b0ace0eac9db8325029a07566cd886a804301fc192814d065a00845e89001237e064e4fb8ced16910086196814d0642072c1d5935729e60b0c6cd89e90f4a1e543e18ced0fb209f41e281630041029e5f08bcb03962ab2008c031032626ec2e0801121fe075483780a6802300440188183003e0eac87f8be483ab52b47b18514832700c40c1801108da00b41238b6921fe0efc844944f0701060e2028fae803f004400f80f50d7200c458484df21fe0fdc58f401f8062060c0ea801700fe137c0028a55162a081c36685a50ace09dc00f8ac91032205c67687630f2a3f1c4d989d102f20d043818a1b063e064a0eac017160d060e0088b17002e2c3a008d0ff002219bc01881d5080a2c3c5838b1504ea00140c18a5483ab00443378031016214342058b0e802319bc01884df002202c4286840b179602c40028aad21fe2f8436883ab03aa48b408c8541013a05fca674011806217042368407080a0fd400841a9823204ce04e8540814f49bc0a94011a1fe19bc016824716d20efc00886b921fe029c12d8be0814f00b487f866f16d21e3c12383bf0642029c5e88c890266411c0d089f682671b54190809f04ca081c3ad40a78c920eac1b38265013d0046337878f09be001411d8aad075604cc00880a7060a2fca099c09f075608ea018c031080a04cc04d82a90352001487f8aad156632641d5886b1f8e1e8c14f902e835314140d442a981361ae406a8119255904ce01883f5080a101c236809b0a0a001428384f509be322487f86eb01aa43bc35486c3161e295435c8b11162a09d415481a102650aa609c92db242e0e8c51384ed143504ce9bd837b0bc200fc15483b91e7a0e640c38390806317041bb80d5057e43bc08c92bd000a00c400184ff08125584433800307060cb41a48b0f064a295450d8d67198a05741e5403186ee001406a90ef057e405409985c109be32241f4832d0692)) (q (ReplayFast.packedGroup 6 0x7e00186eb0db6028200ec09d062e564c1a9853e8013005c95e8408800f000c87f85e72ada09da001c0e5000a026c003801f013a013403e80550006466c00e817d0d720024035808d02750026026809b00aa000c0448007003e02748cd801d001205f200ec089009a026c02a8003003a0bc4004c2ef00120be200ec0990112013404d8055000601f404a801d011e034403d409981360154001807d05aa0b640ef83090d72043c90b40958112026c02a8003012a079c068813a812b026c02a800301320c2404a82f48133013404d80550006001c00f809d233601f44bc80b517fa2fec18a962c8113013404d8055000601f40448221052e084404ac6b901690156026807d0112025402a822104f2095410886b902fe0c3c87e4055803e013403e8095000e02744bc809905e2006c03d830f02b2015482c8bfc8133007c00381330d721bd43ce809b023203241a240958152001a03ec09b2322001c04d951d000e007c0998007003e027403e808b810e022a03ec007025a52f404d404d803e026c003840b0131007e04d8007012a322400f807d01ce013442b90251f8e022404d800306ea4bc406f8fb4809b022404d800306ea0e3c06d86b905e2088403d80ed17fe495492e401f812a013404d800701ae1ae40898973228e01ec00f8405032d035e04a80db01ae0c2408e809501b602240268113016a084208ed407021f026c32381c081af022404d82830a3e035a076c0890136000c1ba838f0136000c15780072c4a58cc4b98325186635a40ac82b281cf001c044809b0006088412a82110d724d64b12817e81bf11e4139809a81b7022404d81e7052e147c35c80d78b521b3ca0582cf0b0d025604d8981000d023605a82d8809b035c02682970486079c06d8088809b035c046804d04420254124404d8112013406b808d01b70c8c04d800720764454913408d8136001c12f82d100fe022428f86b9047e1bd442b91e10f161e7481283a3011a11e47da859f0e2243043538231055e0cf49e2408d8612026c003840b0962023415582c081af1bec06d80d705a21b3c2d486b9068e417206bc3a71e66404435c80d703bd036e12181e70d72404206bc09b000e0bfc2d4807d25420c2412b40d180120b22065c6cf0e06167c2d481a2816b07fc37a87c90ed64b140bc8256809b022403f8005009a0b42056c24d0127027415b803d009f0adc18c401d82760bbc04782d8800f0394003801d009e0b6417a814f0275013e04993b5009d015e35c86f50f3a427c9e680568127047402793cd0589013e161801d0256001435b801d009e079c9e987c123e501e609381ca80af074c41e878711d20aec160812905d2035c04983b10f6e1cd2026c00500ae026a00ec113003a001c03c825b003a487c02640958d72054203cc0950039013600e8007047e0254118800904bd007600e8113000a0b4200ec00505960e946f28857222242040b98fbb052a007406f8089038e496c0fc83c6803b0b2c00382571bca0e948f081e6800f01fc0028de506220074110801b206621a4003811323a20b42003c01b1bca077c1018006803b0014188801d016a01e46f28857210247f43e0832300fe489c0568245009a0a92056d2271bca21043fd8857210247f43e0832300fe14cc2ad89d5009a095200ec079003a044c1698222803b0c4403c807f015a4d3400e942a815b091403880ad039102d603c82d300fe0b3418880051bca091411183070196085203cc3e900f202d2065c07f0296091205ac09b01da181203cc079016a0344002811300fe088416883a71bca032c130814500350346115809a816b01e48ed8113016a026c00182bc816b0fa405a407980f20c441f480051bca03448ed80e681a3001400d82df264e02d63b3809a80f301e40028de5054a072416386f50ed605e203cc0051bca01fc166804f00f20914111819d039101e616680051bca013c05a885d205201e410b87e880f300146f2804f241e01fc0028de500f2013a05ac07f059a00146f2804f016a483c03cc193024e0e9c03c8262816b0c440ed40ada9e20b1204cc2b7237617b432182fd0c060aa425891e9022617da04ac6b900fe025404d93b500e206e4a61945f054902560448289000a02541a7822701b5025604a85e709be17842cf80ad00da0264087851f0e4e4e2416240998d7201fc0028125037e06e48f092170746191c11d409583021ae403f81f90132034405a8125012a06e2068cc89215502d605680b5041a0224036810f0a3e060403f859f0b6a3f9c0688727249a050c1138dc503763ba416440b5830201fc002834f027a02d47f38dd90262315c07895c282630d446f040b58e2234b489c409983f202b40028099069e02d497987fd20521d4c3b5816b029a077404481ad011a058427c9186816b043c28f8181016a0b1204cc099011102b60568b5a813313e404d8099230d02b61448088812b00141a7806d0dea51b41524089812a0224054d6250135022605680890152139404a85c900fe14340bf8131013a052423c8ff7032a206497c859f034614fc1f48499185e15448d48c02832b139461a90328293025405685c9011202a4098809d02fe01fc28684e5034e167c61a9244826305fc27291ed0b42147c8db868d25f211e440d93c110060abc192855281f70c940588360815303ec05691bf05f1) (ReplayFast.packedGroup 6 0x42c00f840b1ffa037c08780a1008e003c080410f81be068c86580a0821706bc9bb401f81be3ff400f80a08013084c00485de803f007c7fe853d01f2128c00890cb119603ec18b401f9ffa001429e93e1081206bc18b801f008e040600880fb822e057c1aa80fa803f3ff400f400b801602b6056835b06a2314a056cc5906ae3752018c03119d1026e04d85ef01590236099808d034503f6008847281f73e4c7d085851cf903ae0758bcc81ef0e5c80540ed95e6049452b40eb93e62c44a788be480e701cc3cc40e79ec610c206cd4ad22c500961dc802480530364014833106b232c206cccb31ed20d547ba40d39496543a014ccb506ae3daa012c1531446025c78a4019803200940148939055a58ba068c5a10b52001a067c049295a3d8ca608fbd0bc102ce26c801788664404292853e8007005c00140ad8bd6000a054c26f0005026e05980028027004c0014077a57a000a033d0150005010e375800280831b6c001400b9bba000c02080431ba2019c0058469107202246ec4067808637440208c5500ce0cd404d4067800601040338dbf01be43fca6285931ec636941e08dc68087010c6ec40419bb201046e880438a96151c6c18d7d1bb501060018077001643d402a827f1b720a146d9821d250e58446eb8dcd07a2010405487730f9a1db41b58241091e124415880428153000c03b90f500aa09fc6dc82851b6608746ee90ff00ce484c6ef865109b620546c182691b8e1a2c883400b80aa09fc6dc82851b6608740338dbf1bba4a0400580d90572400c6ef80a72b56330c30391eb1ba1029e01d82b92b0d01de03b800280cf000c02a828700ce01de14790f5025d019e02a828718aa01dc02a827b1b720a046d980670e5a41f410e82871b0609a46e3827101ee458a033c06700aa0a1c62a82811b6600d46ee93710356040404dcdcd221a03342c9908904e1019e0018055191209ec6dc82811b660a1c62a80d301ba369403392df0426164ca8b9163173e43fc6c181e90336371c6c98ddb06c62fd43b98757217a075a03bcdd902aa01da037c06f135901e678b85da80cf03dc033407782d2059c6d24073875603a2038d1a91afa069202cc14d01d1015e1dc8f6307322222027c06f133100ae015818f03ca3fbc0c582b506e100ce06680bd019e133c04d40218022007a003c003000e005c5e84007800a2f445ec800700361ae441e87d9228e0fa42058329065a03ec0398bd4800f001c0cd801b00e22f4401083e90312530c5208bd906121ae437a91e10f924b143b38056804301c400d86b910ba40a40bd8532800f006c4f8800700f201ba003c00713e10076a5483de800f001caad832d023e0074010879b0ea23fd40b54021a45e2c3200ec32d00420ccc00e4021823e176c02c92cb0f12206440d82e303b21d8c3ca874f26a248bc1a2958f214205c401983b10572436c3dc401da4d62c7a003c007004207fc0248abd01be2ae402780b1064a007455c8325157a02c419685e908623e72027c003000e01241ec8ab2809343fc0014021800e000c03f8017156500763d58ec6800f001c01093d9000e2604557804f0006001c010898100ee43d435780a7013a04cc068810b03fe007418b87c52936179c057804913fd029e978836d10da05d43928a630cf60b34504404f800e07fc053859f0b52013a053c0031b2a296432490f514ad00860038077003616940bf80ad06de206440b88091f8e433c3238021014e46ec55780a9155902b612c88171f8e433c32386830d0a137c18292ca814f11e47da82b68043191c00d85a50df645bc2e980ac801317a40f4831c800f000c06f807701ce03ac004956d2b6649bc053913f000e027415f853f0042040a004c009000503ae2f395c301e20282073c0df00ee039c0018017003616940fe8a5481cf006c10082130df614340f58ed11822023c05885a50bae2a0a03bc077000a000c1ec8a5480ef01dc002801b03fa167c06a85a901a1035606a800281a3177c1bd85e080ef52fc2cf85a3034604cc0b9811900ed01be037807101a253c40738005149d039e03885a5011221f2068c00321fe2be4037807124d60a4a037c00321fe01bc57c8005152a0c843cc903a80df000c002806f21ea08b406880e7149e20ec54740e780060014037822d01a21bac35290f50de604f435c81ff26ae047c3828af315861924a3483a301d6039c06685e901f903aeade8af081cf000c37586a921ea531426f938d242e05cc9448a1481cb000c87a80bd0a0e55e2037c0e500de000c00b935715e101be00286cf149e0eac0a681ff065a060c92b85ab0b5a1f0c3df874f0f46366c7e3816f06d20d94192806e81cb001436780d101ca293c1d5814d03fe0cb40c1925728d216ac2d687c30f7e1d3c3d18fc702de0da41b2806fa6c601bc19582ed04b9039600280d126ae047c002813d01be2bcc1928649016203aa06fd0f5000503460688a9081b70ccc02c40d78006180400b8005152103469ab8af4819306c434240b584020a640908a5c81530ccc1be400d801a006a011c779004501ce03980028137420c18c4099872e0e641ce409586a20b5a047cabd04962962046c1af042502262b3856100e101f603d8ea90ce637e476c854b1d9101ae0358bd880f73b1c76d85471dad01ae2b385a11da901563798002809b000c1ec80170a19))) (q (q (ReplayFast.packedGroup 6 0x2403b854101f2028c29f93e7002a001c0078017000a4ddc34580c3027200ac1c790ef2c22589400f80eb0106135c58d8ea901fe19dc03d4017809258940078009002e014c00a801901f2028c00f808301d5006603b853f07ea15049f38049000e19b497b80c106020fe40c5916d00bd005e07c80a30d15005600480f901461a2c03b853f00923d8c0e1854127ce003c004800526ee068c08083a321de03e4b08801f220e005478a89eb00fa01ac60a937a802b01247b19107001e070c03b854127ce002429f800526ee068c08090ef2c22025c16e400f99da001a004c005001201dc003804927ce15041c7800f19da4dda007c00f003a003c00480770a7e0284010802901f5003e0048077000e012429f93e70a820fd400794c508ea030c0668f630ca20a6c12386830029003e03b853f07ea15049f380490012001c00780c3019a13dc7b1829b048e005602480431ec6033435480770a7e001c07b839329f601448f1400f803e01dc2a0804321de14fc004800f00920e3c3528007002e0064676801503ee190c1bf80ae802b001c02186a90092402c1ca8007059a010c03b85412c4a159424d8015219a0324146401980ee14fc00780430d4a012401685131f2e18f200bc07727ce14fc1fa8541020e021c01780430012003c3528007055a190a004c077000e022c00b81a30632063c0c69287001200b4239840700923fb423a8939044a2da400c4009802e0c6494380070346063c00480230142035402a82b701aa001401480e1003e02dc00380270e7602bc1ce8385006100a6251804d27c1008e00b82b50631005e004801f002e1364019821b09ba02ac09b955b13d60c940098fa51f320d446654017803e0124a1485c503e6024c00b80ab00ce040a00bc50f0141002613280078092008c00b8023000e17242c990e502aa002406f83b90862054a004c05b000e159c01180df0b92164c88090e50012023417980d11f35008e01480a50052001c2e4804b071e04cc87783b9007e0274011853e8097001c1dc804b00520296b128aca80973ad4021804b0d4e004429f40a388da016a01ec0050079021607780ad04e100a600385c900861a9c0208541003a43bc01480a101f20404a9580bb017a50a4345866d004900a60218041003a1a9c29f80070b920ee4014801100960bcc0bf8f9c809707c47be4007800e0eec00f85e70096035415f90ef00861a9c29f80110205012e00383bb003e179c02180d50d4e43bc29f801108da040a00fc01701be007402180d50d4e007c29f40178012016a003c3b9000e005c082803f80861a9c29f84670022050200bc0070772005a01ec4cd018900a6267906f0ee200f200bc0430d4e010429f8541003a00447b790ef017d001e003801701be177c05980d50146002400f4017800e0ee406f8111002e002400e8153005250a4261401781be14fc04e8593071e005c0a940078bce0b9c2f383b9067200fc042804b000e16a40658f7b1d7221a43ca816504f9012e2f381730096046406a40858bce068c09981730232012a01fc38f0b3e0ce400386cf0e0621a43ca81a904f9001e003962517a1008e01f856700a603e408084690045020e58d85f080bf041c723404b9d6a012a02ec207079225f202dd4af0085004e009805d0c8e017c02d4067802e03f202fc0050006295435c8683273e137c1fb8b0680b7004c02e864901ea2c44b12914702ee2bd2009c05d0c92004c588805d0c92004c07a8647298654e48c89147143e0a5411c94c9159a0174324860700b6044c05c405b87d217b435c8209264e2ba42058af48027001402e800314aa0174323864d0c9e181c37d80130d061a1402f8305062603e406380831e2a1bf415083c329464b7404887c1039a1e5402d860b0c1238140ae8e9680b7016cb0380dd04da41cc0b1834502ba3d34704405d80ba001437d80cf07561924033808f0036053419683250306366c193406780ba001437d80cf0756181c32380130d061a1405280c705423c54a5181ed00ce006ca2a85a30109033e02e80050c92191c067939f0496006a067c0430d4e01a45489625155d01a637d808f003605341d5824f0ac2146c4d194770b3e16a408481870772389202fc4cd125e10b41f0863c80bb0c8435c86cd01c6183c07894f300d220a402e854f2549017606786cd0c9a038c034901d274e08f402f860f04ce03c4a7983210d7220a41d5903703a2017414840f18d72218a071c3210d7210da067c3210c9a192432786cd0c8e038c00183ab2a32229406740e38756038ca6188ab019d038e1d5896f019f40bc39487a310e21f0c38183c501c60f0a033c6070a0a368c02186a50c8e249c31f8fb9019e0a82023c32110d221ac43887950f461f241a0884529e5008e7858f751efa3bb47968f6b0c1a56ac33b8022801303541fa80df001210cc2e091270bbe164a004c53d080e011c23680530202012407888cb00ce00240de80ae80cf068c18b81e91a7a083c03380431f9a1aa420740559fe60152080c27f00a903e61438054818f09ec02a4053850a0152023c01f005a0fd4b12804724e203e48658378808f007c1fa802d008e031c23a4047803e00b41fa962500a649c407c80112196010c46586a5249604042f48046820301240de904503ea0ee40d081b6808f012406f8213045a4cfa00fc053000a) (ReplayFast.packedGroup 5 0x5540fc811900020cfc00380df009e2a3c10580130bbe015c71540018042010c35380e502aa037c2ee802302aa037c0d38001250e078c10781870772009408088428047001c2b085a9151e004c7214021800e158454a401f8092007c02186a7004e005c06f80211ec602448838022804f001c55e80691521008e0aa948102aa053470886731c81008600b801f02aa4a0a007c017003e055406f80490036008c06c86e9011e0084007814d1c5100860aa814d1c55005e003801f0012012400b801b0046008412587988047001c04440218232081c12591bf0332051c53440178012046402480df0042005c08488a88043001c3cc804f00b21e344958561293d005e00c80750202014c02186a50d5248fc07280df0092002408c85e10bce07141a6956320f607bc040846b010e0c741f38057030a00bc11b829d05fa027c00b8ab48033001c00f804900120464010832d0032053401489d7157a008c0c180410b3e16a42f18071028e009a014c007009200240148799000e2a5435b91e100da283a014c01f029a008419680191256060a013c3b9007a37b47148e2302c60cdc6308fdb1c41006600f815501be01240118019157202c40a683251c52039c71a4019800e012400f80df00460024013878d00da0062013c1f92935008e55e8ab500260c940a681d523e9008600d8207000e2d5c00d8049011e006c19988e2803f001c00f89ff14b203cc8f0401f800e002403680e8801f19cc338805c8013003c002800900da001c46e804e803b001c540401781be2ae400c8a56801f00140038009001e2374527400f802e002400780df0033001c00c8309140648445054019800e0eac34f83c300722a3a00bc0090092001c46e8a94802b001c02491470bda026c1178ee2801f002402480430d4e001c00280d701ea01a455e40098012003ca0c800700922bd403786cf0226001c4948ac30686428414a87931f8e1c0499586472b422bca008c007022601ba007c0072832012457c80098ac24e2a003c0df003e001c06a90ef0bce01dc29f80111fb6040a003c0150012003c07c8006801f01dc1454007801200540299281002e10c40078007003a27ac00c83251de235ac79a82b9073a026416d401d801200540299281002e10c400f802100463a3c7528ec31a62040400e4023801200540299281002e10c400f800706e60d6c6978e8d1d463db401d82b90cee040474b90e905c2087410f908520063a8476086391d910086004801500a64a0400b8431003e3b1c7558e931a6e040474e83251bcd007674c82e1043a029c1354019816227b40018b1a802f00540048077017a130c08640158092)) (q (ReplayFast.packedGroup 4 0x2e0038017027a0054000807f001e4d5427f93372bce191ca4580f91fee021400581f90f32526c074401780024f6408980070002000c007801d08260cb403f80d307723d9200ac06d000e000403f804f002a29744d381ff0241005600386cf000257940278003001e0074a8c864700fe1b9c3fa8fc70e020b34069400f801a001c000807f001e006c0088a9514ba02d48df89a7022629a2008c01b04962952007c0a90001003600180008013146c0bd829e8003001400080f1000e002400081250092003457c87992a22044c59a400d800e00040048125001e003457a800700120004092804726c6004c06f8baa801b003c0008009024a046c09186b9002e003400c81f902ae058c0fd8165040a0044190804726c61b44a79904d10b608cc32584c90f461f6c3e183c30ce619d41af835d00c215341e7813f0d35004600380111586001c037806d142a0c24950859f0bc6001c00a8af0803300040078f76801b001c0068b5701b5005e003800f0012005c128800c802f003c0008009024a037c07282a7000e2384076801328d204240fc815702ca17847128eeb1c81003e0038001001204940248073022624a2000c0070002012400480730226034a000c0490012006400b81f9001e010c361801f004200043238860800300840ad80430d52) (q (ReplayFast.packedGroup 3 0x4a743a687a1100205b40b5902f008a15542ab80dd084a07843989371006a00dc09a936a8013001c00485610369002e196800700020034001800b001f00240da400b8006000436a83210a360534192929d0321000600080030d72002c003807f15f2004c366806f20d6044c66a400ba76a000a004c01300c9000e0058113000e000403f800f14ba000c004801b040e1bbc9068a68801f002400080030021002e00380090036081c0078a71009e084c09e800b1b56005419a833b00f10056103853b27621fdc04a400b800e000400192688013001c0008003001e0cb400b804f0016007400a80090229005600387eb009d) (ReplayFast.packedGroup 1 0x1400680df0006000400340038092000c000800900c62c3a004c00117c1001e0038ba28003001c000800d0006002c004800f024a1b54190851b029a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28800 : (runProg 6 (evenMask 217) (s28800,get4 s28800 0) p28800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h32 h43 h46 h50 h54 h61 h64 h76 h84 h91 h96 h107 h108 h110 h116 h117 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28800 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u12 Z771 12),Z5196,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1750,Z6173,Z1750,Z1750⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7217 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5367 u50 50),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1900 117),(R Z6789 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2914,Z7389,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z398 1),(R Z4367 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5485 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z6902,Z2071,Z2071⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7593 u28 28) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z629,Z4703,Z629,Z629⟩,⟨Z1476,Z5730,Z1476,Z1476⟩,⟨(R u12 Z2262 12),Z7044,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3524,(R Z7794 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z821 1),(R Z5220 u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u43 Z1770 43),(R (R Z6553 u28 28) u108 108),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R Z2662 u116 116),Z7257,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z292,Z4224,Z292,Z292⟩,⟨(R u117 Z1053 117),Z5396,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6839 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7427,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4419,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1239 57),(R Z5508 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6929,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3331,(R Z7641 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z657,Z4947,Z657,Z657⟩,⟨(R Z1547 u96 96),Z5772,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u43 Z2402 43),Z7074,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3574,(R Z7830 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z5297,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1824,Z6720,Z1824,Z1824⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7289 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4286,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5419 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z6861 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7468,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z491,Z4579,Z491,Z491⟩,⟨(R (R Z1311 u28 28) u30 30),Z5571,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6961 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3382,(R Z7734 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z695,Z4978,Z695,Z695⟩,⟨(R u32 Z1614 32),(R Z5826 u50 50),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2450 u107 107),(R Z7126 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,Z5333,Z910,Z910⟩,⟨Z1840,Z6755,Z1840,Z1840⟩,⟨Z2860,Z7337,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z341 7),(R Z4332 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R Z5453 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z6886,Z2041,Z2041⟩,⟨Z3071,Z7505,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z555 12),Z4665,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1340,Z5682,Z1340,Z1340⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7005 u108 108),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3451,Z7769,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),Z5031,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5856 u50 50),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z7168 u108 108) u116 116),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z778 32),(R Z5202 u50 50),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1754,Z6273,Z1754,Z1754⟩,⟨Z2619,(R Z7225 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4102,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),Z5374,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1911 117),Z6795,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7396,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4379,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1197 32),(R Z5491 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2075,Z6910,Z2075,Z2075⟩,⟨Z3256,Z7598,Z3256,Z3256⟩⟩,⟨⟨Z637,Z4727,Z637,Z637⟩,⟨Z1487,(R Z5738 u50 50),Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z7055,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3533,(R Z7801 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z5250,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R Z6593 u116 116),Z1794,Z1794⟩,⟨Z2672,(R Z7263 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z296,Z4235,Z296,Z296⟩,⟨(R u117 Z1062 117),Z5401,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R (R Z6844 u28 28) u108 108),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7441,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,Z4482,Z460,Z460⟩,⟨(R u57 Z1248 57),(R Z5526 u50 50),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6933,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z7688 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4952 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1559 32),(R Z5778 u50 50),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u43 Z2413 43),Z7079,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3579,(R (R Z7844 u108 108) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z5312,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,Z6732,Z1828,Z1828⟩,⟨Z2830,Z7295,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),Z4295,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R (R Z5425 u50 50) u91 91),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z6867 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7473,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4621,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1317,(R Z5576 u50 50),Z1317,Z1317⟩,⟨(R u43 Z2196 43),(R Z6969 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3388,(R Z7743 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z703 u110 110),Z5001,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5837,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2454,(R Z7141 u108 108),Z2454,Z2454⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),Z5339,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,Z6761,Z1848,Z1848⟩,⟨(R u117 Z2865 117),Z7342,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4341 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5461 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,Z6890,Z2052,Z2052⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7518 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),Z4671,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1364 u28 28),Z5690,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2250 43),Z7019,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3456,Z7777,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),(R Z5036 u50 50),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨Z2507,Z7191,Z2507,Z2507⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u76 76),(R Z5208 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1758,Z6329,Z1758,Z1758⟩,⟨Z2632,(R Z7244 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z268,Z4116,Z268,Z268⟩,⟨(R (R u84 Z1021 84) u116 116),Z5379,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1925,(R Z6814 u108 108),Z1925,Z1925⟩,⟨(R u57 Z2937 57),(R Z7407 u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4393,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R (R Z5496 u50 50) u91 91),Z1212,Z1212⟩,⟨Z2079,Z6920,Z2079,Z2079⟩,⟨(R (R Z3260 u125 125) u128 128),Z7604,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z646,Z4935,Z646,Z646⟩,⟨(R Z1498 u125 125),Z5752,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2332,Z7061,Z2332,Z2332⟩,⟨Z3547,(R Z7819 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨(R u65 Z853 65),Z5270,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),(R Z6638 u108 108),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2691 u20 20),(R Z7274 u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4255 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,(R Z5406 u50 50),Z1076,Z1076⟩,⟨(R (R Z1975 u110 110) u118 118),Z6849,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7449 u28 28) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z483,Z4506,Z483,Z483⟩,⟨(R u121 Z1271 121),Z5544,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6941,Z2151,Z2151⟩,⟨Z3353,(R Z7714 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z680,(R Z4959 u91 91),Z680,Z680⟩,⟨Z1579,Z5788,Z1579,Z1579⟩,⟨Z2430,Z7084,Z2430,Z2430⟩,⟨Z3594,(R Z7852 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R Z5319 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,Z6739,Z1832,Z1832⟩,⟨(R Z2848 u53 53),Z7301,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z333 71),Z4308,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1119,(R Z5443 u91 91),Z1119,Z1119⟩,⟨(R u71 Z2013 71),(R Z6876 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R Z7481 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4631,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1325,Z5585,Z1325,Z1325⟩,⟨(R u43 Z2207 43),(R Z6978 u108 108),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3437,(R (R Z7752 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z710 7),Z5014,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5842 u50 50),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z7153,Z2472,Z2472⟩,Z3641⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z947 84),Z5356,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1867 u116 116),(R Z6775 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2884,(R (R Z7358 u28 28) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4347 u50 50) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R (R Z5467 u50 50) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z6894,Z2058,Z2058⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7550 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4682 u50 50),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5695 u50 50),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2254,(R Z7031 u108 108),Z2254,Z2254⟩,⟨Z3498,Z7781,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),Z5041,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1738 u50 50),Z6002,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u121 Z2542 121),Z7197,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5215 u91 91),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1762,(R Z6409 u28 28),Z1762,Z1762⟩,⟨Z2657,(R Z7250 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z288,Z4206,Z288,Z288⟩,⟨(R Z1046 u53 53),(R Z5391 u50 50),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6825 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z7418,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4403,Z440,Z440⟩,⟨Z1224,(R Z5501 u91 91),Z1224,Z1224⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,⟨Z3319,(R Z7630 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z651,Z4942,Z651,Z651⟩,⟨(R u126 Z1536 126),Z5766,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7068,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3568,Z7826,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z5287,Z864,Z864⟩,⟨Z1820,Z6715,Z1820,Z1820⟩,⟨(R u117 Z2761 117),Z7280,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4271,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5411,Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z6854 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7458,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z487 u76 76),Z4562,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1288,Z5564,Z1288,Z1288⟩,⟨(R Z2161 u46 46),Z6952,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3375,(R Z7723 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z686,(R Z4964 u91 91),Z686,Z686⟩,⟨(R (R Z1601 u91 91) u96 96),Z5821,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2441,Z7102,Z2441,Z2441⟩,Z3609⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u84 Z905 84),(R Z5324 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,(R Z6746 u116 116),Z1836,Z1836⟩,⟨(R u117 Z2854 117),Z7326,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4322 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u118 118),(R (R Z5448 u50 50) u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),(R Z6881 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3045 121),(R Z7485 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4651 u50 50),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1336,(R Z5666 u50 50),Z1336,Z1336⟩,⟨(R u43 Z2214 43),(R Z6988 u108 108),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3445,(R (R Z7763 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5851,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),(R Z7163 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3656⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4063 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z998 84),Z5361,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,Z6784,Z1871,Z1871⟩,⟨(R (R Z2899 u54 54) u64 64),Z7377,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4359 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5472 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,Z6898,Z2067,Z2067⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z7589 u28 28),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z621,(R Z4690 u50 50),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5705,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2258 12),Z7038,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3506,(R Z7789 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z758,Z5054,Z758,Z758⟩,⟨Z1743,Z6053,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7201,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z774 32),Z5198,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1751,Z6213,Z1751,Z1751⟩,⟨(R Z2611 u118 118),Z7218,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4094,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),Z5368,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1902,Z6790,Z1902,Z1902⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7390 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4368 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),(R Z5486 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2072,Z6903,Z2072,Z2072⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7594 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z631,Z4706,Z631,Z631⟩,⟨Z1478,(R Z5732 u50 50),Z1478,Z1478⟩,⟨Z2295,Z7048,Z2295,Z2295⟩,⟨Z3528,(R Z7796 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5221 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u43 Z1773 43),(R (R Z6554 u28 28) u108 108),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2663 u116 116),Z7258,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z293,Z4227,Z293,Z293⟩,⟨Z1054,(R Z5397 u50 50),Z1054,Z1054⟩,⟨Z1951,(R Z6840 u28 28),Z1951,Z1951⟩,⟨(R u121 Z2953 121),Z7437,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z454 12),Z4420,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u57 Z1242 57),Z5522,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R Z6930 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,(R (R Z7648 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z663,Z4949,Z663,Z663⟩,⟨Z1553,(R Z5774 u50 50),Z1553,Z1553⟩,⟨Z2404,Z7075,Z2404,Z2404⟩,⟨Z3575,Z7831,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z5298 u50 50),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1825,(R Z6727 u108 108),Z1825,Z1825⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7291,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4288,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5421 u91 91),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7469,Z3018,Z3018⟩⟩,⟨⟨(R Z492 u76 76),Z4582,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1312 u28 28),(R Z5572 u50 50),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2187 u110 110),Z6964,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3384,(R (R Z7737 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z700 u110 110),Z4992,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z5827 u50 50),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨Z2451,(R Z7128 u28 28),Z2451,Z2451⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,(R Z5334 u50 50),Z915,Z915⟩,⟨Z1843,Z6757,Z1843,Z1843⟩,⟨(R u117 Z2862 117),Z7338,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4338 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5456 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,Z6887,Z2042,Z2042⟩,⟨(R Z3092 u64 64),(R Z7508 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z4666,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1358,Z5685,Z1358,Z1358⟩,⟨(R u43 Z2247 43),(R Z7007 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3452,Z7771,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),Z5033,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z5860 u50 50),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7172 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z788,Z5203,Z788,Z788⟩,⟨Z1755,(R Z6278 u108 108),Z1755,Z1755⟩,⟨Z2620,Z7227,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4103,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5375,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u117 Z1914 117),(R Z6802 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7403,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4383,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1202 32),(R Z5492 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2076,(R Z6913 u108 108),Z2076,Z2076⟩,⟨Z3257,(R Z7601 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z638,Z4730,Z638,Z638⟩,⟨(R Z1495 u125 125),(R Z5740 u50 50),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7056,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3534,(R Z7808 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z5257,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),Z6602,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2674,Z7264,Z2674,Z2674⟩⟩,⟨⟨Z297,Z4241,Z297,Z297⟩,⟨(R u117 Z1064 117),Z5402,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6845 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R Z7442 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,Z4486,Z472,Z472⟩,⟨(R u57 Z1250 57),Z5530,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z6937,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R (R Z7693 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4954 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1560 32),Z5780,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u43 Z2418 43),(R Z7080 u116 116),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3589,(R Z7845 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,(R Z5313 u91 91),Z895,Z895⟩,⟨Z1829,Z6733,Z1829,Z1829⟩,⟨Z2834,Z7298,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z330 71),Z4302,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1110,(R Z5426 u91 91),Z1110,Z1110⟩,⟨(R u71 Z2007 71),Z6868,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z7474,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z4623,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1319,Z5579,Z1319,Z1319⟩,⟨(R u43 Z2198 43),Z6970,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3390,(R (R Z7746 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z704 u110 110),(R Z5006 u50 50),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z5838 u50 50),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2459,(R Z7143 u116 116),Z2459,Z2459⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R Z940 u20 20),Z5352,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1851,(R Z6762 u116 116),Z1851,Z1851⟩,⟨(R u117 Z2866 117),Z7347,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4342 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5462 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,(R Z6891 u28 28),Z2053,Z2053⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7520 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4674 u50 50),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1365 u28 28),Z5691,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7020 u116 116),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3458,(R Z7778 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5868,Z1723,Z1723⟩,⟨(R u121 Z2535 121),(R Z7192 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z5210 u91 91),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1759,(R Z6334 u108 108),Z1759,Z1759⟩,⟨Z2651,Z7245,Z2651,Z2651⟩⟩,⟨⟨Z269,Z4119,Z269,Z269⟩,⟨(R (R u84 Z1022 84) u116 116),Z5380,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1928,(R Z6816 u116 116),Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R Z7409 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4395,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),(R (R Z5497 u50 50) u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2080,Z6921,Z2080,Z2080⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7614 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z647,(R Z4937 u91 91),Z647,Z647⟩,⟨(R Z1499 u125 125),(R Z5762 u50 50),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z7063,Z2334,Z2334⟩,⟨Z3563,(R Z7821 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z5275,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),Z6641,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2692 u20 20) u50 50),Z7275,(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩⟩,⟨⟨(R u7 Z317 7),Z4259,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5407 u50 50),Z1077,Z1077⟩,⟨(R (R Z1976 u110 110) u118 118),Z6851,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2965,(R Z7450 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z484,Z4510,Z484,Z484⟩,⟨(R u121 Z1279 121),Z5549,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2157 u46 46),(R Z6942 u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3359,Z7715,Z3359,Z3359⟩⟩,⟨⟨Z681,(R (R Z4960 u50 50) u91 91),Z681,Z681⟩,⟨Z1594,(R Z5817 u50 50),Z1594,Z1594⟩,⟨Z2431,Z7090,Z2431,Z2431⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R Z5320 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z6741,Z1833,Z1833⟩,⟨Z2850,Z7302,Z2850,Z2850⟩⟩,⟨⟨Z334,Z4311,Z334,Z334⟩,⟨(R Z1124 u118 118),(R Z5444 u91 91),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),(R Z6878 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7482,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4644,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1326,Z5586,Z1326,Z1326⟩,⟨(R u43 Z2210 43),Z6979,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3439,(R Z7753 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z713 7),(R Z5015 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5845,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7154 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3955,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z950 84),(R Z5357 u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6777 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2885,Z7364,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z366 71),(R Z4350 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5468 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,Z6895,Z2059,Z2059⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7568 u28 28),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z599,(R Z4686 u50 50),Z599,Z599⟩,⟨Z1447,(R Z5696 u50 50),Z1447,Z1447⟩,⟨(R u12 Z2255 12),(R Z7034 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3500,(R Z7785 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),(R Z5044 u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,(R Z6014 u108 108),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7198 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z5216 u50 50) u91 91),Z811,Z811⟩,⟨Z1763,(R Z6410 u28 28),Z1763,Z1763⟩,⟨Z2658,(R (R Z7253 u28 28) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z289,Z4211,Z289,Z289⟩,⟨(R Z1049 u53 53),Z5392,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1946 u46 46),Z6832,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7419 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u12 Z443 12),Z4411,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1227 84),(R Z5502 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6926,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3321,Z7631,Z3321,Z3321⟩⟩,⟨⟨Z652,Z4944,Z652,Z652⟩,⟨(R u126 Z1544 126),Z5767,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7069,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3569,(R Z7827 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,Z5290,Z869,Z869⟩,⟨Z1821,Z6716,Z1821,Z1821⟩,⟨(R u117 Z2764 117),(R Z7283 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4272,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5415,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7459 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4570,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1296,(R Z5566 u50 50),Z1296,Z1296⟩,⟨(R Z2162 u46 46),(R Z6955 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3376,(R (R Z7728 u108 108) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z689,(R Z4965 u91 91),Z689,Z689⟩,⟨(R (R Z1602 u91 91) u96 96),Z5822,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2443,(R Z7103 u108 108),Z2443,Z2443⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R Z5325 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,Z6749,Z1837,Z1837⟩,⟨(R u117 Z2855 117),Z7332,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4324 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u118 118),(R Z5449 u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),(R Z6883 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),(R Z7486 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4654,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1337,Z5670,Z1337,Z1337⟩,⟨(R u43 Z2243 43),(R Z6990 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3446,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),Z5020,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5852,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7164,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3660⟩⟩,⟨⟨⟨Z194,Z4067,Z194,Z194⟩,⟨(R u84 Z1001 84),Z5362,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,Z6785,Z1893,Z1893⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7379 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4362 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5481 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2068,(R Z6899 u116 116),Z2068,Z2068⟩,⟨Z3211,(R Z7590 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z625,Z4698,Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),Z5706,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2259,Z7039,Z2259,Z2259⟩,⟨Z3519,(R Z7791 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u32 (R u12 Z764 12) 32),Z5055,(R u32 (R u12 Z764 12) 32),(R u32 (R u12 Z764 12) 32)⟩,⟨Z1744,Z6057,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7203,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 (R u12 Z775 12) 32),Z5200,(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨Z1752,Z6245,Z1752,Z1752⟩,⟨(R (R Z2612 u116 116) u118 118),Z7220,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4095,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),Z5370,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 Z1903 117),(R Z6791 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7391,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4374,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5487 u91 91),Z1182,Z1182⟩,⟨Z2073,Z6905,Z2073,Z2073⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7595 u28 28) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z632,Z4707,Z632,Z632⟩,⟨Z1481,Z5736,Z1481,Z1481⟩,⟨Z2310,(R Z7049 u108 108),Z2310,Z2310⟩,⟨Z3530,Z7798,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z5233,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z1782 43),Z6577,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R Z2664 u116 116),(R Z7261 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z294,(R Z4229 u50 50),Z294,Z294⟩,⟨(R u117 Z1056 117),Z5398,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,(R Z6841 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2955 121),Z7439,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4470,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u57 Z1244 57),Z5524,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),Z6931,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,Z7653,Z3335,Z3335⟩⟩,⟨⟨(R Z673 u30 30),Z4950,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u32 Z1554 32),(R Z5776 u50 50),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u43 Z2407 43),Z7077,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3577,(R Z7832 u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R Z5301 u50 50),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1826,Z6728,Z1826,Z1826⟩,⟨(R (R u117 Z2771 117) u125 125),Z7293,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4291 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,(R Z5423 u91 91),Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z6865 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z7470 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,Z4586,Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5574 u50 50),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6965,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3385,(R Z7738 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z701 u110 110),Z4995,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z5831,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨(R Z2452 u107 107),(R (R Z7133 u28 28) u108 108),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z5337,Z917,Z917⟩,⟨Z1844,Z6759,Z1844,Z1844⟩,⟨(R u117 Z2863 117),Z7340,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4339 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z5457 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z6888,Z2044,Z2044⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7510 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),Z4667,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1362 u28 28),Z5686,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u43 Z2248 43),Z7016,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3454,(R Z7772 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5861 u50 50),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7179,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,Z5206,Z799,Z799⟩,⟨Z1756,Z6305,Z1756,Z1756⟩,⟨Z2623,(R Z7238 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z247,Z4111,Z247,Z247⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5376 u50 50),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1919,(R Z6808 u28 28),Z1919,Z1919⟩,⟨(R u57 Z2933 57),Z7404,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4391,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R Z5493 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2077,Z6914,Z2077,Z2077⟩,⟨(R (R Z3258 u125 125) u128 128),Z7602,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z641,Z4929,Z641,Z641⟩,⟨(R Z1496 u125 125),(R Z5741 u50 50),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7059,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,(R Z7810 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z5266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z6614 u108 108),Z1814,Z1814⟩,⟨Z2683,(R Z7268 u108 108),Z2683,Z2683⟩⟩,⟨⟨Z298,Z4251,Z298,Z298⟩,⟨(R u117 Z1067 117),(R Z5403 u50 50),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),(R (R Z6846 u28 28) u116 116),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2962 121),Z7443,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,Z4494,Z473,Z473⟩,⟨(R u121 Z1268 121),Z5531,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u107 107),Z6938,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3351,(R Z7701 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4956 u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1563 32),Z5781,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u43 Z2420 43),Z7081,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3591,(R (R Z7849 u108 108) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R Z5315 u91 91),Z897,Z897⟩,⟨Z1830,Z6737,Z1830,Z1830⟩,⟨Z2842,Z7299,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z331 71),Z4303,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1113,(R Z5428 u91 91),Z1113,Z1113⟩,⟨(R u71 Z2010 71),(R Z6872 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),(R Z7479 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z4625 u50 50),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1320,Z5580,Z1320,Z1320⟩,⟨(R u43 Z2200 43),Z6975,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3433,(R Z7749 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨Z1659,(R Z5840 u50 50),Z1659,Z1659⟩,⟨Z2461,Z7147,Z2461,Z2461⟩,Z3633⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3884,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z942 u20 20),Z5353,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1857,Z6764,Z1857,Z1857⟩,⟨Z2876,Z7348,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z363 71),(R Z4343 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5465 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,Z6892,Z2055,Z2055⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7535 u108 108),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4675 u50 50),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1366 u28 28),Z5692,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7021,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3489,Z7779,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),Z5039,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5872,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7193,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z808 u96 96),(R Z5212 u91 91),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1760,Z6337,Z1760,Z1760⟩,⟨Z2652,Z7247,Z2652,Z2652⟩⟩,⟨⟨Z270,Z4191,Z270,Z270⟩,⟨Z1023,Z5381,Z1023,Z1023⟩,⟨Z1931,Z6817,Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z7413 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4396,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R (R Z5498 u50 50) u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2081,Z6923,Z2081,Z2081⟩,⟨(R Z3263 u125 125),Z7615,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z649,Z4940,Z649,Z649⟩,⟨(R u126 Z1533 126),Z5763,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2336,(R Z7064 u108 108),Z2336,Z2336⟩,⟨Z3564,(R Z7823 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z5285,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z6673 u108 108),Z1818,Z1818⟩,⟨(R u117 Z2757 117),(R Z7276 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4266,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,Z5409,Z1079,Z1079⟩,⟨Z1977,(R Z6852 u108 108),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7456,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z485,Z4535,Z485,Z485⟩,⟨(R u121 Z1280 121),Z5550,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),Z6943,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3372,(R Z7716 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z683,(R Z4961 u91 91),Z683,Z683⟩,⟨Z1595,Z5818,Z1595,Z1595⟩,⟨Z2435,(R Z7091 u108 108),Z2435,Z2435⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R Z5321 u50 50) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,Z6743,Z1834,Z1834⟩,⟨(R u117 Z2852 117),(R Z7303 u108 108),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4314 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),(R Z5446 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R (R Z6879 u108 108) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z7483 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4647,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1328,Z5662,Z1328,Z1328⟩,⟨(R u43 Z2212 43),(R Z6980 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3441,(R (R Z7759 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),Z5016,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5846,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7156 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4055,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z969 u91 91),Z5358,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6782,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2888,Z7367,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z367 71),(R Z4351 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5470 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z6896,Z2061,Z2061⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7578 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z609,(R Z4687 u50 50),Z609,Z609⟩,⟨Z1461,(R Z5697 u50 50),Z1461,Z1461⟩,⟨Z2256,(R Z7036 u116 116),Z2256,Z2256⟩,⟨Z3501,(R Z7787 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R Z5045 u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,Z6029,Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z7199,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z5217 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,Z6513,Z1764,Z1764⟩,⟨(R Z2660 u116 116),(R Z7254 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z290,Z4214,Z290,Z290⟩,⟨Z1050,Z5394,Z1050,Z1050⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6835 u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7421 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z446,Z4415,Z446,Z446⟩,⟨(R Z1232 u96 96),(R Z5506 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2089 57),Z6927,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z7636,Z3322,Z3322⟩⟩,⟨⟨Z653,Z4945,Z653,Z653⟩,⟨(R u126 Z1545 126),(R Z5768 u50 50),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7072 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3570,(R (R Z7828 u108 108) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z881,(R Z5292 u50 50),Z881,Z881⟩,⟨Z1822,Z6717,Z1822,Z1822⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7287 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4275,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5416,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7461,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4571,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1309 u28 28) u30 30),Z5567,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2171,(R Z6957 u116 116),Z2171,Z2171⟩,⟨Z3378,(R Z7729 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z690,Z4971,Z690,Z690⟩,⟨(R Z1603 u96 96),(R Z5823 u50 50),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2448 u107 107),Z7107,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,(R Z5326 u91 91),Z908,Z908⟩,⟨Z1838,Z6753,Z1838,Z1838⟩,⟨Z2856,Z7334,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z339 7),(R Z4330 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5451 u91 91),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6884,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),(R Z7488 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4655,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1338,Z5671,Z1338,Z1338⟩,⟨(R u43 Z2244 43),(R (R Z6997 u28 28) u108 108),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3447,(R (R Z7766 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),Z5029,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5854 u50 50),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R Z7165 u116 116),Z2489,Z2489⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4074,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),Z5363,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1894 u53 53),Z6786,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7381 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z387,(R Z4364 u91 91),Z387,Z387⟩,⟨(R u71 Z1171 71),(R (R Z5482 u50 50) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2069,Z6900,Z2069,Z2069⟩,⟨Z3231,(R Z7591 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z626,Z4699,Z626,Z626⟩,⟨(R (R Z1472 u30 30) u61 61),Z5707,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2260 12),Z7042,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3521,(R (R Z7792 u108 108) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u32 Z768 32),Z5056,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1746,Z6081,Z1746,Z1746⟩,⟨Z2596,Z7204,Z2596,Z2596⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u32 (R u12 Z777 12) 32),Z5201,(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨Z1753,Z6265,Z1753,Z1753⟩,⟨Z2613,(R Z7223 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4099 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),Z5371,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1905 117),Z6794,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7393 u108 108) u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4375,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1191 32),(R (R Z5488 u50 50) u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2074,Z6906,Z2074,Z2074⟩,⟨Z3254,(R Z7596 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z635,Z4722,Z635,Z635⟩,⟨Z1485,Z5737,Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7051 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3531,(R Z7799 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z5234,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z6589,Z1788,Z1788⟩,⟨Z2671,Z7262,Z2671,Z2671⟩⟩,⟨⟨Z295,Z4234,Z295,Z295⟩,⟨(R u117 Z1058 117),Z5400,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R Z6843 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z7440 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,Z4474,Z459,Z459⟩,⟨(R u57 Z1245 57),Z5525,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),Z6932,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R Z7658 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4951,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1557 32),(R Z5777 u50 50),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u43 Z2408 43),(R Z7078 u108 108),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3578,(R (R Z7838 u108 108) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z5310,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,Z6731,Z1827,Z1827⟩,⟨Z2825,Z7294,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),Z4294,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1107,(R Z5424 u91 91),Z1107,Z1107⟩,⟨(R u7 Z1996 7),Z6866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7472 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),Z4587,(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨Z1315,(R Z5575 u50 50),Z1315,Z1315⟩,⟨(R u43 Z2194 43),Z6968,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3386,(R (R Z7739 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z702 u110 110),(R Z4996 u50 50),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5835,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2453 u107 107),Z7140,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,Z5338,Z932,Z932⟩,⟨Z1845,(R Z6760 u108 108),Z1845,Z1845⟩,⟨(R u117 Z2864 117),(R Z7341 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4340 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R Z5459 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,Z6889,Z2047,Z2047⟩,⟨(R (R Z3094 u28 28) u64 64),Z7515,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4670,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1363 u28 28),(R Z5687 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7018 u108 108),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3455,(R Z7774 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z739 71),Z5035,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R Z5862 u50 50),Z1706,Z1706⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7185,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z5207,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1757,Z6313,Z1757,Z1757⟩,⟨Z2626,Z7241,Z2626,Z2626⟩⟩,⟨⟨Z267,Z4115,Z267,Z267⟩,⟨(R (R u84 Z1020 84) u116 116),Z5377,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1924,Z6811,Z1924,Z1924⟩,⟨(R u57 Z2936 57),Z7406,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R (R Z5494 u50 50) u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2078,Z6919,Z2078,Z2078⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7603 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z644,Z4930,Z644,Z644⟩,⟨(R Z1497 u125 125),Z5750,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2321 u61 61),Z7060,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3546,(R (R Z7813 u108 108) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z5269,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),Z6633,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2689 u20 20) u50 50),Z7272,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4254 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,(R Z5405 u50 50),Z1070,Z1070⟩,⟨(R (R Z1974 u110 110) u118 118),Z6848,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),(R Z7444 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z4495,Z476,Z476⟩,⟨(R u121 Z1270 121),Z5540,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z6939,Z2136,Z2136⟩,⟨Z3352,(R Z7703 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z679,(R Z4958 u91 91),Z679,Z679⟩,⟨Z1566,Z5786,Z1566,Z1566⟩,⟨Z2425,Z7083,Z2425,Z2425⟩,⟨Z3593,(R (R Z7851 u108 108) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R Z5317 u91 91),Z899,Z899⟩,⟨Z1831,(R Z6738 u28 28),Z1831,Z1831⟩,⟨Z2843,Z7300,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z332 71),Z4307,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R Z5429 u91 91),Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z6874 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7480,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4630,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1322,Z5584,Z1322,Z1322⟩,⟨(R u43 Z2202 43),Z6976,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3434,(R (R Z7750 u28 28) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z707 7),Z5013,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5841 u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z7148 u108 108),Z2463,Z2463⟩,Z3635⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3885,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u84 Z944 84),Z5355,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6767,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2878,Z7350,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4346 u50 50) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R Z5466 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2056,Z6893,Z2056,Z2056⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7537 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4681 u50 50),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u84 Z1435 84),(R Z5693 u50 50),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2253,(R Z7025 u116 116),Z2253,Z2253⟩,⟨Z3491,(R Z7780 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u50 50),Z5998,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 Z2541 121),Z7195,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z5214 u91 91),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1761,(R Z6341 u116 116),Z1761,Z1761⟩,⟨Z2656,(R Z7248 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z286,(R Z4195 u91 91),Z286,Z286⟩,⟨Z1044,Z5390,Z1044,Z1044⟩,⟨Z1937,Z6818,Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z7416,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R Z4399 u50 50),Z436,Z436⟩,⟨(R u84 Z1221 84),(R Z5500 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2082,Z6924,Z2082,Z2082⟩,⟨Z3318,(R (R Z7628 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z650,Z4941,Z650,Z650⟩,⟨(R u126 Z1535 126),Z5765,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7067,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3566,(R Z7825 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z5286 u50 50),Z859,Z859⟩,⟨Z1819,Z6713,Z1819,Z1819⟩,⟨(R u117 Z2758 117),Z7277,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4267,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5410,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6853,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7457 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z486,Z4559,Z486,Z486⟩,⟨(R Z1282 u91 91),Z5563,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2160,(R Z6944 u116 116),Z2160,Z2160⟩,⟨Z3373,Z7717,Z3373,Z3373⟩⟩,⟨⟨Z684,(R Z4963 u91 91),Z684,Z684⟩,⟨(R (R Z1600 u91 91) u96 96),Z5820,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2437,(R Z7097 u28 28),Z2437,Z2437⟩,Z3606⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,⟨(R u84 Z904 84),(R Z5322 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1835,(R Z6744 u108 108),Z1835,Z1835⟩,⟨(R u117 Z2853 117),(R Z7322 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4315 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u118 118),(R Z5447 u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),(R Z6880 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z7484 u108 108) u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4650 u50 50),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1331,Z5665,Z1331,Z1331⟩,⟨(R u43 Z2213 43),Z6985,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3443,(R (R Z7761 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),Z5018,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5850,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7158,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4059,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z997 84),Z5360,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6783 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2897,(R Z7368 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z368 71),(R Z4358 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5471 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2062,(R Z6897 u108 108),Z2062,Z2062⟩,⟨(R u126 Z3206 126),(R Z7588 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z620,(R Z4688 u50 50),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5701,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2257 12),Z7037,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3505,Z7788,Z3505,Z3505⟩⟩,⟨⟨Z754,(R Z5046 u50 50),Z754,Z754⟩,⟨Z1741,Z6041,Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z7200 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z5219 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u43 Z1767 43),(R Z6525 u116 116),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R Z2661 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z291,Z4223,Z291,Z291⟩,⟨Z1051,Z5395,Z1051,Z1051⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6837 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7425,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4416,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1235,(R Z5507 u91 91),Z1235,Z1235⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6928 u108 108),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3326,(R Z7639 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z654,(R Z4946 u50 50),Z654,Z654⟩,⟨(R u126 Z1546 126),Z5771,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z7073,Z2401,Z2401⟩,⟨Z3572,(R Z7829 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z5296,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1823,Z6719,Z1823,Z1823⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7288 u108 108) u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4283,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5417,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z6859 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7466 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4578,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5570,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6959,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3380,(R Z7733 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z692,Z4977,Z692,Z692⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5825 u50 50),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2449 u107 107),Z7123,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z5332,Z909,Z909⟩,⟨Z1839,(R Z6754 u28 28),Z1839,Z1839⟩,⟨Z2859,Z7336,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z340 7),(R Z4331 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z5452 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6885,Z2030,Z2030⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7491 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u12 Z553 12),Z4663,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1339,Z5680,Z1339,Z1339⟩,⟨(R u43 Z2245 43),Z7003,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3449,(R (R Z7768 u28 28) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R Z5030 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5855 u50 50),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7166,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4083,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),Z5366,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1899,Z6788,Z1899,Z1899⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7386 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4366 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5483 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2070,Z6901,Z2070,Z2070⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7592 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z628,Z4702,Z628,Z628⟩,⟨Z1475,Z5715,Z1475,Z1475⟩,⟨(R u12 Z2261 12),(R Z7043 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3522,(R Z7793 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R Z5193 u91 91),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨Z1749,Z6089,Z1749,Z1749⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7211 u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28800 ok28800)
