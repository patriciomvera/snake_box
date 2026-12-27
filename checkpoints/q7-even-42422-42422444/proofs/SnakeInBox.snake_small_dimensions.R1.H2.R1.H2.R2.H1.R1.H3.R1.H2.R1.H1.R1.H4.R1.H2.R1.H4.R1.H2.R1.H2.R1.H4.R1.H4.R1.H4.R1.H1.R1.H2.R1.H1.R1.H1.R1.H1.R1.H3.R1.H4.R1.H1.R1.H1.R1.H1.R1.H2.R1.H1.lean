import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36721 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053936880133685292) (lf 8191246166121964421146) (lf 90117)) (node (lf 99517413499043) (lf 112161729380396) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886871693) (lf 1008922871206690900) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 1103490773108179006) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 1080969471201902603) (lf 7674701312056231444522) (lf 1269899)) (node (lf 11611234445) (lf 8265006135112823734324) (lf 11611234445) (lf 11611234445)) (node (lf 103367511432038939215151174) (lf 1053968763756265572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 8781280757807751200776) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 131954281152576) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 1103496267310956556) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7674737322161552801800) (lf 3260743) (lf 3260743))) (node (node (lf 15944730714125) (lf 7527082322370501181480) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778626117) (lf 9150566947541339553850) (lf 6778626117) (lf 6778626117)) (node (lf 16175177933) (lf 137999715434528) (lf 16175177933) (lf 16175177933)) (node (lf 3359091) (lf 1044939576550342668) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597575) (lf 1080962874132037643) (lf 127556502716448) (lf 1597575)) (node (lf 783718705347707014) (lf 8633995055385167888428) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449731147) (lf 1053958868151599188) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 1103496271069052996) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552966797) (lf 1053958870097805396) (lf 7969930293024530235454) (lf 112711552966797)) (node (lf 1433771) (lf 8634031088580233429044) (lf 1433771) (lf 1433771)) (node (lf 16711950553) (lf 1103458883646619656) (lf 16711950553) (lf 16711950553)) (node (lf 3391773) (lf 7231817306008113594376) (lf 3391773) (lf 3391773))) (node (node (lf 14295408773) (lf 123155772080156) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371814629418) (lf 128657088397396) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808136231) (lf 1103489670777962516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 7010429357724455305228) (lf 3391829) (lf 3391829))) (node (node (lf 6375612447) (lf 126455112319016) (lf 6375612447) (lf 6375612447)) (node (lf 126457193447558) (lf 954868680830386240) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449927727) (lf 134705073340448) (lf 7449927727) (lf 7449927727)) (node (lf 3416479) (lf 1044949472155140108) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 14630871130) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 128104447385737) (lf 8486484153190006341676) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353681) (lf 1080987063388209238) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007277) (lf 1130517869235929162) (lf 2007277) (lf 2007277))) (node (node (lf 1187975) (lf 1053962168632688730) (lf 1044957172494745668) (lf 1187975)) (node (lf 12953428137) (lf 1008905279289163828) (lf 12953428137) (lf 12953428137)) (node (lf 1126021967331868826) (lf 1103489669972656136) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309863) (lf 7453223270889304653832) (lf 3309863) (lf 3309863))) (node (node (lf 14563860617) (lf 954848889621086236) (lf 14563860617) (lf 14563860617)) (node (lf 4228341807) (lf 15033204832) (lf 4228341807) (lf 4228341807)) (node (lf 9076843046387410583718) (lf 1130493676490096662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277151) (lf 8781343810401557757964) (lf 3277151) (lf 3277151))) (node (node (lf 10625612834976808796176) (lf 8265096200508301541416) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 9150666030031676768320) (lf 1663051) (lf 1663051)) (node (lf 24696987728) (lf 134705745002532) (lf 24696987728) (lf 24696987728)) (node (lf 981870486713761799) (lf 8191210135125922136086) (lf 981870486713761799) (lf 981870486713761799)))) (node (node (node (lf 1122439) (lf 954865381221548043) (lf 1044953871812329508) (lf 1122439)) (node (lf 129205167038635) (lf 112162266251316) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972369477) (lf 1053962166686482522) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293443) (lf 134705745428568) (lf 3293443) (lf 3293443))) (node (node (lf 9731940489) (lf 1080990361923141643) (lf 8781650092559614853200) (lf 9731940489)) (node (lf 1466419) (lf 12482953274) (lf 1466419) (lf 1466419)) (node (lf 15034212510) (lf 1103463281961631756) (lf 15034212510) (lf 15034212510)) (node (lf 3211577) (lf 7674611221371986198536) (lf 3211577) (lf 3211577))) (node (node (lf 87421711769747) (lf 9150593952646429409308) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 8633941019886220738618) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 134700509429786) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457383) (lf 7010510422517748121612) (lf 3457383) (lf 3457383))) (node (node (lf 12013854883) (lf 9150593959243499175976) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173263995018) (lf 8634058123372137234508) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 679987) (lf 855777395541000234) (lf 679987) (lf 679987)) (node (lf 1035920282332479528) (lf 7010510430214329516058) (lf 1035920282332479528) (lf 1035920282332479528))))) (node (node (node (node (lf 286731) (lf 918833285130780683) (lf 747687700647411744) (lf 286731)) (node (lf 99517413499013) (lf 123156845821996) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886822541) (lf 1080980466318360660) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 936853183950094398) (lf 958565) (lf 958565))) (node (node (lf 24740957921293) (lf 1008918473160097803) (lf 8781541985277836836906) (lf 24740957921293)) (node (lf 11611185293) (lf 8043699249423435006004) (lf 11611185293) (lf 11611185293)) (node (lf 5973401685) (lf 1117024657037197412) (lf 5973401685) (lf 5973401685)) (node (lf 3293455) (lf 6124994647185017716744) (lf 3293455) (lf 3293455))) (node (node (lf 14161240211) (lf 810733700605444124) (lf 14161240211) (lf 14161240211)) (node (lf 134152566636692) (lf 119860458373196) (lf 134152566636692) (lf 134152566636692)) (node (lf 15772475619) (lf 134705744805900) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 8781541966586139164680) (lf 3162443) (lf 3162443))) (node (node (lf 1279038238836817932) (lf 8264952085320225423400) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289221) (lf 1035930175722520634) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 138000118136864) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 8191237151226128269324) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335443) (lf 12885426183) (lf 972891874627551264) (lf 1335443)) (node (lf 1035923583015338118) (lf 954857685714108460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 8855473099850629562452) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583256) (lf 138004280148036) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980976582794) (lf 123151745466379) (lf 8781623061066245931070) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1008905279020646452) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 1130485978969063432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 1044919785072312328) (lf 3522845) (lf 3522845))) (node (node (lf 117110136348821) (lf 131951865233436) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276715) (lf 15033172054) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407277777095) (lf 1130514567077117972) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539285) (lf 8191029985643268849676) (lf 3539285) (lf 3539285))) (node (node (lf 4228112407) (lf 8043618178033072422952) (lf 4228112407) (lf 4228112407)) (node (lf 5973270597) (lf 105559827857472) (lf 5973270597) (lf 5973270597)) (node (lf 131407411994799) (lf 138004682096672) (lf 131407411994799) (lf 131407411994799)) (node (lf 3539325) (lf 7453250299084138692628) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221568645) (lf 1106020) (lf 7674701308757696561188) (lf 13221568645)) (node (lf 32438747504683) (lf 8634085127377715462188) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898653840) (lf 131948912345174) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986733119) (lf 138004280197194) (lf 7986733119) (lf 7986733119))) (node (node (lf 1433739) (lf 123152013983755) (lf 8191291226307494019142) (lf 1433739)) (node (lf 16174817453) (lf 1035926877187637300) (lf 16174817453) (lf 16174817453)) (node (lf 1826911) (lf 1103492968507588616) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 8781388844198808289288) (lf 3309867) (lf 3309867))) (node (node (lf 14496743572) (lf 981870486714236956) (lf 14496743572) (lf 14496743572)) (node (lf 864796144299262110) (lf 136354475212896) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 132506789404841) (lf 1130507970141470742) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440993) (lf 855760899175350284) (lf 3440993) (lf 3440993))) (node (node (lf 10625756967207516209168) (lf 981877083784003624) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 58829979639883) (lf 8486457149184428113996) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194321) (lf 1130507971215212582) (lf 16175194321) (lf 16175194321)) (node (lf 1053928083772227612) (lf 7674737329858134196246) (lf 1053928083772227612) (lf 1053928083772227612)))) (node (node (node (lf 1122313) (lf 1008908577555300359) (lf 7305793449980110340134) (lf 1122313)) (node (lf 8633859947400709554314) (lf 123157382692916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974708232082422267924) (lf 8855473103149164445786) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3383707) (lf 134706148212846) (lf 3383707) (lf 3383707))) (node (node (lf 14026940553) (lf 92369446043676) (lf 14026940553) (lf 14026940553)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (node (lf 53332690018337) (lf 137998104789004) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 7305766411889671651336) (lf 3359035) (lf 3359035))) (node (node (lf 120407060603027) (lf 1116978477548732444) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 954865382295502906) (lf 13356277955) (lf 13356277955)) (node (lf 130307900137643) (lf 1130496975293464602) (lf 130307900137643) (lf 130307900137643)) (node (lf 3457387) (lf 7231889365801174908940) (lf 3457387) (lf 3457387))) (node (node (lf 8338730055520019054755) (lf 9150638995239772962856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 8486511192379956658252) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 1103490771766001706) (lf 2007267) (lf 2007267)) (node (lf 11543085067) (lf 7305676349792728727578) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98961818288139) (lf 1071947978161569824) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 131952938975276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062962225558880396) (lf 8634058127770183745620) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 1130522266477199422) (lf 2007253) (lf 2007253))) (node (node (lf 81000834017446539126980612) (lf 1080976068271767563) (lf 7305793463174249873470) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 8633995059783214399540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901719) (lf 137998105485324) (lf 8120901719) (lf 8120901719)) (node (lf 3227927) (lf 7674521149379438624776) (lf 3227927) (lf 3227927))) (node (node (lf 10537312403) (lf 8633886960198017777692) (lf 10537312403) (lf 10537312403)) (node (lf 8120705065) (lf 128656551526476) (lf 8120705065) (lf 8120705065)) (node (lf 15772442787) (lf 1130488178797658132) (lf 15772442787) (lf 15772442787)) (node (lf 3375437) (lf 8191291192222633558024) (lf 3375437) (lf 3375437))) (node (node (lf 10537353364) (lf 102265856147496) (lf 10537353364) (lf 10537353364)) (node (lf 116561454579844) (lf 8855473085556978401338) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584211047) (lf 138001863180320) (lf 7584211047) (lf 7584211047)) (node (lf 3424633) (lf 7674737324360576057356) (lf 3424633) (lf 3424633)))) (node (node (node (lf 872488965) (lf 13691347020) (lf 130857453862944) (lf 872488965)) (node (lf 2751782921) (lf 9150539918246993887276) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192781) (lf 119853479051350) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905708437720) (lf 1103496271203270726) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 385041) (lf 136347495612427) (lf 8191246189211708604484) (lf 385041)) (node (lf 16040452263) (lf 1080962874132316212) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224209946) (lf 1103472077786349576) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 882780298318970888) (lf 3277089) (lf 3277089))) (node (node (lf 1252017190627065862) (lf 8633913981795782049820) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1126004372998078618) (lf 16107044950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407143526599) (lf 1130525562193559572) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473751) (lf 6272586616372495335436) (lf 3473751) (lf 3473751))) (node (node (lf 12819095707) (lf 9150449844055423057960) (lf 12819095707) (lf 12819095707)) (node (lf 5973270537) (lf 981890278594658368) (lf 5973270537) (lf 5973270537)) (node (lf 131957436268718) (lf 1103489671851704356) (lf 131957436268718) (lf 131957436268718)) (node (lf 3441023) (lf 693636808134836246) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074183301) (lf 15704342539) (lf 7305793448880598712356) (lf 11074183301)) (node (lf 58827831894059) (lf 1116987273641754668) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 1117021358502264918) (lf 6107603027) (lf 6107603027)) (node (lf 210014640521278) (lf 999913474338046032) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 783713206245867654) (lf 126450683117579) (lf 1044953874094030918) (lf 783713206245867654)) (node (lf 16174620817) (lf 8634112153373526245428) (lf 16174620817) (lf 16174620817)) (node (lf 6510338135) (lf 1103500665089097736) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 7453232278088559411208) (lf 3457325) (lf 3457325))) (node (node (lf 32437539397651) (lf 1116978477548617756) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935485086) (lf 16643981412) (lf 105565935485086) (lf 105565935485086)) (node (lf 131957033582760) (lf 1130514567211335702) (lf 131957033582760) (lf 131957033582760)) (node (lf 3391845) (lf 127552744325132) (lf 3391845) (lf 3391845))) (node (node (lf 2886000675) (lf 1080956277062549544) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 981896874993303628) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175145169) (lf 1130512369261789222) (lf 16175145169) (lf 16175145169)) (node (lf 810740301231980584) (lf 1071984264730230806) (lf 810740301231980584) (lf 810740301231980584)))) (node (node (node (lf 11342585993) (lf 1053944576715079738) (lf 7969885243834116915238) (lf 11342585993)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (node (lf 1098997070630109380) (lf 1035951066443448416) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260681) (lf 630578716770140168) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 756690506016423964) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 112163071557696) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401457315872) (lf 1130496974353940492) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506491) (lf 7305793433487435923464) (lf 3506491) (lf 3506491))) (node (node (lf 6862900449933387776138) (lf 8855491083462813499420) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 9150539925943575281722) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023324234498250) (lf 1130512368456482842) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3309935) (lf 8191120057635816423436) (lf 3309935) (lf 3309935))) (node (node (lf 55528894308389) (lf 810742496698466348) (lf 55528894308389) (lf 55528894308389)) (node (lf 12248998395249496195084) (lf 1053954470105088076) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023651) (lf 1130517867088445482) (lf 2023651) (lf 2023651)) (node (lf 954857688331354156) (lf 7305766421785276301338) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1335429) (lf 1035926877187244043) (lf 972881979022753824) (lf 1335429)) (node (lf 10847144904496058220550) (lf 7822338316140471222316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6376005711) (lf 8634085149367948017748) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 138004280098878) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 1008922871206674443) (lf 7674737351848366751806) (lf 112711552868493)) (node (lf 7449468971) (lf 8043735278220454035508) (lf 7449468971) (lf 7449468971)) (node (lf 8120967257) (lf 138000118751274) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 693629111553441800) (lf 3195163) (lf 3195163))) (node (node (lf 10537312389) (lf 112160655638556) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 13134604253569890156580) (lf 1130494775867523092) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539277) (lf 1044953869933281288) (lf 3539277) (lf 3539277))) (node (node (lf 1302559) (lf 11274993704) (lf 1302559) (lf 1302559)) (node (lf 5839052867) (lf 8043699256020504772672) (lf 5839052867) (lf 5839052867)) (node (lf 61030076833871) (lf 114357061681184) (lf 61030076833871) (lf 61030076833871)) (node (lf 3187075) (lf 8191264172823892541452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 1106006) (lf 7674593222366639472676) (lf 1409392645)) (node (lf 11342766217) (lf 1035922479141011500) (lf 11342766217) (lf 11342766217)) (node (lf 101553901350691461298487312) (lf 1117012562409111638) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056411) (lf 134705745281094) (lf 2056411) (lf 2056411))) (node (node (lf 385055) (lf 1035947770123173978) (lf 7969930296323065118788) (lf 385055)) (node (lf 16174669997) (lf 8486484157588052852788) (lf 16174669997) (lf 16174669997)) (node (lf 122610245066907) (lf 1103475376321282056) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 6125057697579801018376) (lf 3162407) (lf 3162407))) (node (node (lf 10256777031044682629126) (lf 8633941003393546321948) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244527) (lf 126458467762266) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805189808295) (lf 1130534358286712852) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 7453178237092054122508) (lf 3440987) (lf 3440987))) (node (node (lf 14966841503) (lf 8486421100596199784488) (lf 14966841503) (lf 14966841503)) (node (lf 5973352457) (lf 8634085138372831739968) (lf 5973352457) (lf 5973352457)) (node (lf 202317723713616) (lf 1130514568150859812) (lf 202317723713616) (lf 202317723713616)) (node (lf 126452897726475) (lf 855766396733489174) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 73735) (lf 16644104312) (lf 7674737337554715590692) (lf 73735)) (node (lf 90068884532267569981440010) (lf 9150638997438796218412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 8634085152666482901082) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 138004280246352) (lf 3219847) (lf 3219847))) (node (node (lf 5435957261) (lf 136347495727115) (lf 8191291228506517274698) (lf 5435957261)) (node (lf 1080959579624636560) (lf 9150666023434607001652) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 105784551419033653416149022) (lf 134705744773128) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 8781397851398063046664) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 9150566931048665137180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 131957099724906) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925227) (lf 1130525562327777302) (lf 1925227) (lf 1925227)) (node (lf 3539301) (lf 7305649320498383061004) (lf 3539301) (lf 3539301))) (node (node (lf 11476967587) (lf 8634058103580927934504) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 1117004865827684428) (lf 129207314784459) (lf 129207314784459)) (node (lf 974931) (lf 1130525563401519142) (lf 974931) (lf 974931)) (node (lf 92368037134376) (lf 882790193923620890) (lf 92368037134376) (lf 92368037134376)))) (node (node (node (lf 221195) (lf 981890277923356683) (lf 1044953871946547238) (lf 221195)) (node (lf 164929764409356) (lf 8855274923874838855732) (lf 164929764409356) (lf 164929764409356)) (node (lf 52232775721031) (lf 8634112177562782056544) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 7305541231908302716936) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 774704903586414620) (lf 10134659219) (lf 10134659219)) (node (lf 3557187621) (lf 123158187999296) (lf 3557187621) (lf 3557187621)) (node (lf 15101313240) (lf 1103490769752735756) (lf 15101313240) (lf 15101313240)) (node (lf 3522881) (lf 8191237149027105013768) (lf 3522881) (lf 3522881))) (node (node (lf 8043618172539877081226) (lf 8043555127638289121320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 8265123232001670463546) (lf 15235375299) (lf 15235375299)) (node (lf 9224444022773874507946) (lf 1130522264061280282) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457393) (lf 7453340366678639755276) (lf 3457393) (lf 3457393))) (node (node (lf 88255274414891845003001860) (lf 8633886968994110799916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082885) (lf 9150621000632472748108) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 138004279935018) (lf 2056403) (lf 2056403)) (node (lf 94564711235595) (lf 8781505947684724785178) (lf 94564711235595) (lf 94564711235595)))))) (node (node (node (node (node (lf 155653) (lf 1080958476085461003) (lf 7674755346455666966554) (lf 155653)) (node (lf 99517413531813) (lf 116559775957036) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323589) (lf 116554944135252) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 1130512370872401982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1400971) (lf 1116998268757737483) (lf 7969849217236121141290) (lf 1400971)) (node (lf 15906218155) (lf 8633941016587685855284) (lf 15906218155) (lf 15906218155)) (node (lf 103367511432038939215151126) (lf 1080990361923141732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 5682272789415183171592) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751396) (lf 136352327729216) (lf 134152566751396) (lf 134152566751396)) (node (lf 6913040483) (lf 1130517865075179532) (lf 6913040483) (lf 6913040483)) (node (lf 3408201) (lf 7969885227341442498568) (lf 3408201) (lf 3408201))) (node (node (lf 18143888187405) (lf 7822230227550390878248) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778691653) (lf 1008908577824047162) (lf 6778691653) (lf 6778691653)) (node (lf 16175177901) (lf 134701314785312) (lf 16175177901) (lf 16175177901)) (node (lf 3391859) (lf 8781505939988143390732) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1204363) (lf 1116991671687872523) (lf 972886377069330464) (lf 1204363)) (node (lf 8486285992611741450374) (lf 9150503889449974857772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 1080980466318475348) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 1130517868833275972) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 1117009264881107028) (lf 1044949475510583358) (lf 6346382602072256233604)) (node (lf 1433767) (lf 8855392017465150701620) (lf 1433767) (lf 1433767)) (node (lf 136354476007636) (lf 1130480481410842632) (lf 136354476007636) (lf 136354476007636)) (node (lf 3440925) (lf 7305604282303086018568) (lf 3440925) (lf 3440925))) (node (node (lf 14295670933) (lf 10469802012) (lf 14295670933) (lf 14295670933)) (node (lf 1414164371814629402) (lf 131955623329876) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219142) (lf 1130511268542185492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 6272568601973985820684) (lf 3424597) (lf 3424597))) (node (node (lf 2080595991) (lf 128654135607336) (lf 2080595991) (lf 2080595991)) (node (lf 15436669062) (lf 8634031095177303195712) (lf 15436669062) (lf 15436669062)) (node (lf 110620845065368920025317422) (lf 138003608223776) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3441021) (lf 8781650055176219508748) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9463472261) (lf 15033491552) (lf 7674611236765148987428) (lf 9463472261)) (node (lf 15637749897) (lf 8634058105779951190060) (lf 15637749897) (lf 15637749897)) (node (lf 131956429430988) (lf 1117015860944044118) (lf 131956429430988) (lf 131956429430988)) (node (lf 16779215084) (lf 999910175803162698) (lf 16779215084) (lf 16779215084))) (node (node (lf 1302673) (lf 1053962166686400523) (lf 1071984267817238596) (lf 1302673)) (node (lf 11611218065) (lf 8634085131775761973300) (lf 11611218065) (lf 11611218065)) (node (lf 1126021967331803290) (lf 1130511267736879112) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195179) (lf 7674584199774221926408) (lf 3195179) (lf 3195179))) (node (node (lf 14563844233) (lf 8634031075386093895708) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893935505438) (lf 126458870415456) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9076870068535266164902) (lf 1130494776001740822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 738667307118886924) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884652048) (lf 954855486690852904) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 50033081294923) (lf 8043735291414593568844) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194349) (lf 138004279885860) (lf 16175194349) (lf 16175194349)) (node (lf 1008892087498440732) (lf 7305793441184017317910) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1237127) (lf 102260353220619) (lf 1044957170347261988) (lf 1237127)) (node (lf 129205167055019) (lf 116560312827956) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734814781461) (lf 1080983764853358682) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 134705745477726) (lf 3318163) (lf 3318163))) (node (node (lf 1187981) (lf 1117019159478976523) (lf 1044957173836922968) (lf 1187981)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (node (lf 14967062686) (lf 1130484879725854732) (lf 14967062686) (lf 14967062686)) (node (lf 3227961) (lf 1044928581165465608) (lf 3227961) (lf 3227961))) (node (node (lf 102815008792731) (lf 1035913683048103964) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 7822338323837052616762) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 137999044313114) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359083) (lf 7453232280287582666764) (lf 3359083) (lf 3359083))) (node (node (lf 15235080355) (lf 1080956277062664232) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173196812426) (lf 8855419052257054507084) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13651122103079349665842) (lf 1130507971483648042) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1080956278606266408) (lf 8191102050933888303130) (lf 1080956278606266408) (lf 1080956278606266408))))) (node (node (node (node (lf 286739) (lf 954862086109429812) (lf 765702099425329184) (lf 286739)) (node (lf 810742502202319010) (lf 11543543852) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1062963875027697860) (lf 1117009263874195540) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958549) (lf 1130517868430622782) (lf 958549) (lf 958549))) (node (node (lf 42334217805837) (lf 112156897542155) (lf 8191264189316566958122) (lf 42334217805837)) (node (lf 15906218149) (lf 8265060178308352278580) (lf 15906218149) (lf 15906218149)) (node (lf 66526426882133) (lf 9150639029324633423974) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 6272568599774962565128) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 8043591149838238384156) (lf 1220629) (lf 1220629)) (node (lf 4362510377) (lf 123158993305676) (lf 4362510377) (lf 4362510377)) (node (lf 15504007363) (lf 138004279689228) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7674755336560062316552) (lf 3195211) (lf 3195211))) (node (node (lf 1279039888305586188) (lf 810740298614734888) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 116561924366530) (lf 1080966172667314234) (lf 116561924366530) (lf 116561924366530)) (node (lf 62129856929895) (lf 134702925594656) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 1044942875085275148) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 12885426187) (lf 999913472794427424) (lf 1597587)) (node (lf 1384489) (lf 8486457131592242069548) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 8855491114249139077204) (lf 6510223439) (lf 6510223439)) (node (lf 136905775456473) (lf 1103512763743715396) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7527046286980775231620) (lf 126450683002891) (lf 1044957172092092478) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 98962758090804) (lf 12819226795) (lf 12819226795)) (node (lf 50033349713947) (lf 1103466580228128776) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 8781343808202534502408) (lf 3178785) (lf 3178785))) (node (node (lf 117110136283269) (lf 136349911810076) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 819286) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407277777063) (lf 1103496267847827476) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 8781325796003048243212) (lf 3359063) (lf 3359063))) (node (node (lf 6375596055) (lf 9150422822457658785832) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 1053947873035206720) (lf 4765294601) (lf 4765294601)) (node (lf 131957436268774) (lf 1130494776941264932) (lf 131957436268774) (lf 131957436268774)) (node (lf 3359103) (lf 8191210134026410508308) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000375941) (lf 819211) (lf 7969849213937586257956) (lf 10000375941)) (node (lf 58827026571307) (lf 9150593961442522431532) (lf 58827026571307) (lf 58827026571307)) (node (lf 131956429430928) (lf 136347495727190) (lf 131956429430928) (lf 131956429430928)) (node (lf 7449862207) (lf 1130534361910591562) (lf 7449862207) (lf 7449862207))) (node (node (lf 1302663) (lf 1035951066443415563) (lf 1044949476047454278) (lf 1302663)) (node (lf 16174653585) (lf 1053941275965554740) (lf 16174653585) (lf 16174653585)) (node (lf 53332690034775) (lf 1130514566271811592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 6272640657369000624136) (lf 3375405) (lf 3375405))) (node (node (lf 14496743560) (lf 85768618557468) (lf 14496743560) (lf 14496743560)) (node (lf 105565935583406) (lf 15435874404) (lf 105565935583406) (lf 105565935583406)) (node (lf 136904835915945) (lf 1130511268676403222) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490145) (lf 882782497342226444) (lf 3490145) (lf 3490145))) (node (node (lf 1335331) (lf 1008898681950879784) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 8634031101774372962380) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507057856721) (lf 1103489671985922086) (lf 132507057856721) (lf 132507057856721)) (node (lf 1116978477548142603) (lf 8191291199919214952470) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 2751537157) (lf 102261292744715) (lf 7674728331454972461094) (lf 2751537157)) (node (lf 8633913991695816810634) (lf 12080414772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12544308434414017740820) (lf 8855491117547673960538) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 138004683096174) (lf 3178761) (lf 3178761))) (node (node (lf 1712273) (lf 7822176177757792567324) (lf 1712273) (lf 1712273)) (node (lf 12550840499) (lf 128655343566906) (lf 12550840499) (lf 12550840499)) (node (lf 53332689952801) (lf 1103472078054785036) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 7674701293364533772296) (lf 3391803) (lf 3391803))) (node (node (lf 120409073885339) (lf 8634112140179386712092) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 8486457139288823463994) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962059) (lf 1130507970409906202) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506539) (lf 7305676342096147333132) (lf 3506539) (lf 3506539))) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 8634085144969901506636) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 1130512369530224682) (lf 2007251) (lf 2007251)) (node (lf 837764092583575563) (lf 7453250302382673575962) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1106053) (lf 1008905281637974068) (lf 855777391849848864) (lf 1106053)) (node (lf 810742502202318980) (lf 136350985551916) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1062963875027648652) (lf 8855419056655101018196) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007221) (lf 999903578733396030) (lf 2007221) (lf 2007221))) (node (node (lf 112709673787525) (lf 116554004594699) (lf 7674728344649111994430) (lf 112709673787525)) (node (lf 1433647) (lf 8855355988668131672116) (lf 1433647) (lf 1433647)) (node (lf 6510288981) (lf 137998776573974) (lf 6510288981) (lf 6510288981)) (node (lf 3277079) (lf 8191029983444245594120) (lf 3277079) (lf 3277079))) (node (node (lf 12147925139) (lf 9150395794262824747036) (lf 12147925139) (lf 12147925139)) (node (lf 171528109326376) (lf 131955086458956) (lf 171528109326376) (lf 171528109326376)) (node (lf 55531981545509) (lf 137998641659924) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440973) (lf 1044949471886704648) (lf 3440973) (lf 3440973))) (node (node (lf 10537353356) (lf 105564391079976) (lf 10537353356) (lf 10537353356)) (node (lf 954875284410613892) (lf 8855491099955487916090) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211023) (lf 134703462531104) (lf 7584211023) (lf 7584211023)) (node (lf 3449251) (lf 8191246158425383026700) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 6272640672762163413028) (lf 1409359877)) (node (lf 2751766537) (lf 981879282807259180) (lf 2751766537) (lf 2751766537)) (node (lf 7584096337) (lf 1035947767908483158) (lf 7584096337) (lf 7584096337)) (node (lf 1121531563521933528) (lf 1130517868967493702) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 90119) (lf 136348770959446) (lf 1044943978355015748) (lf 90119)) (node (lf 16040583343) (lf 1116991671688151092) (lf 16040583343) (lf 16040583343)) (node (lf 1558295504352788506) (lf 1130493675550572552) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178789) (lf 891787497707929608) (lf 3178789) (lf 3178789))) (node (node (lf 10256777031044682629126) (lf 7527136358968959959068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998013082) (lf 16643981398) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 127008828350631) (lf 134705744871444) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 7010456379322219577356) (lf 3490135) (lf 3490135))) (node (node (lf 14966579355) (lf 7822338313941447966760) (lf 14966579355) (lf 14966579355)) (node (lf 5973352517) (lf 8634058116775067467840) (lf 5973352517) (lf 5973352517)) (node (lf 131957436235950) (lf 1130511269615927332) (lf 131957436235950) (lf 131957436235950)) (node (lf 3473791) (lf 6125012669280108625942) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221666949) (lf 15704612970) (lf 7674728330355460833316) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 8634112148975479734316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 1117024657037197398) (lf 6107619411) (lf 6107619411)) (node (lf 210014103650366) (lf 1130525566220091472) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1187857) (lf 128649974808587) (lf 8781623065464292442182) (lf 1187857)) (node (lf 16174817425) (lf 8855473082258443518004) (lf 16174817425) (lf 16174817425)) (node (lf 53332690001951) (lf 1130522262853320712) (lf 53332690001951) (lf 53332690001951)) (node (lf 3506477) (lf 7674593206973476683784) (lf 3506477) (lf 3506477))) (node (node (lf 50029725442067) (lf 981870487385358364) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015844126878) (lf 128658296356966) (lf 105015844126878) (lf 105015844126878)) (node (lf 136355080093864) (lf 936831193717538838) (lf 136355080093864) (lf 136355080093864)) (node (lf 3424613) (lf 6125057699778824273932) (lf 3424613) (lf 3424613))) (node (node (lf 3422904355) (lf 1116985074618384424) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 1008918473160179788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1085498367919587536) (lf 1130514568285077542) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 11275395112) (lf 747682203089240090) (lf 11275395112) (lf 11275395112)))) (node (node (node (lf 756683911430455428) (lf 1080966172666970123) (lf 1044946175365038118) (lf 756683911430455428)) (node (lf 24741897609229) (lf 136351522422836) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109332) (lf 1053965465221365856) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293449) (lf 6051162634893771505672) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 9150341751067296202780) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 116561118134336) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401054597152) (lf 1130507969470382092) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522875) (lf 7453367386077380771848) (lf 3522875) (lf 3522875))) (node (node (lf 8043492070650799079562) (lf 9150638988642703196188) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 981886979388653626) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234498218) (lf 1130514567479771162) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375473) (lf 8781415867995595816972) (lf 3375473) (lf 3375473))) (node (node (lf 55528894341157) (lf 8043591158634331406380) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 1080976068271964236) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023635) (lf 1103500667370799146) (lf 2023635) (lf 2023635)) (node (lf 94567328825388) (lf 7969849208440028119066) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 1597573) (lf 1035926879670681652) (lf 127556100014112) (lf 1597573)) (node (lf 10847144907794660253702) (lf 918828887755554860) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449747535) (lf 8855446078252865290324) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 1130534361105285182) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 116557293060180) (lf 7969885257028256448574) (lf 95118293049477)) (node (lf 4228243495) (lf 8265096207105371308084) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 138001460928574) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 6051225685288554807304) (lf 3244315) (lf 3244315))) (node (node (lf 12147990677) (lf 116558702215196) (lf 12147990677) (lf 12147990677)) (node (lf 34638576115739) (lf 123159530176596) (lf 34638576115739) (lf 34638576115739)) (node (lf 1603345245796859940) (lf 1130496974890811412) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3178833) (lf 1044957168468213768) (lf 3178833) (lf 3178833))) (node (node (lf 2214846491) (lf 119858042454056) (lf 2214846491) (lf 2214846491)) (node (lf 6912925767) (lf 8265060184905422045248) (lf 6912925767) (lf 6912925767)) (node (lf 7449960527) (lf 134704133701664) (lf 7449960527) (lf 7449960527)) (node (lf 3219847) (lf 1044946173620207628) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 704523) (lf 8191102056431446442020) (lf 2483134469)) (node (lf 15637749927) (lf 1053936877918928940) (lf 15637749927) (lf 15637749927)) (node (lf 132506252353741) (lf 123152013983830) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056379) (lf 138004280164422) (lf 2056379) (lf 2056379))) (node (node (lf 647215) (lf 1035947767908483083) (lf 8191291225207982391364) (lf 647215)) (node (lf 12953444521) (lf 8634058110177997701172) (lf 12953444521) (lf 12953444521)) (node (lf 122610245001371) (lf 1130496974085505032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 6272631650169745866760) (lf 3211559) (lf 3211559))) (node (node (lf 86871553228934) (lf 9150449837458353291292) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592315) (lf 128657491050586) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394310) (lf 1130488178931875862) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 7674539165976971395084) (lf 3473755) (lf 3473755))) (node (node (lf 999903581552459926) (lf 9150503887250951602216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1477229061658427460) (lf 9150593972437638709312) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 24696987758) (lf 1103496268921569316) (lf 24696987758) (lf 24696987758)) (node (lf 810733698323546123) (lf 7674593214670058078230) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 188423) (lf 16643981323) (lf 7969885242734605287460) (lf 188423)) (node (lf 102816082665643) (lf 9150666019036560490540) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569923) (lf 8855446081551400173658) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 1103512764549021776) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 136348770959460) (lf 1044949476315889738) (lf 2214731785)) (node (lf 1080969475363537040) (lf 105565599039546) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 123710025195679) (lf 138004279656456) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 7231889363602151653384) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 1008892085149630492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581246) (lf 136355146301546) (lf 1581246) (lf 1581246)) (node (lf 61030076801099) (lf 134705744887830) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359079) (lf 7453223273088327909388) (lf 3359079) (lf 3359079))) (node (node (lf 12013838499) (lf 9150566937645734903848) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 8265123241897275113548) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 134705745018918) (lf 974899) (lf 974899)) (node (lf 1008898684568207400) (lf 936833390257373210) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 352267) (lf 1008911876090232843) (lf 1044957170481479718) (lf 352267)) (node (lf 1351104630041640972) (lf 7822284277342989189172) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232775720983) (lf 8855491120846208843872) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 7453115184498247565320) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 8043555121041219354652) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 12885721152) (lf 3557187605) (lf 3557187605)) (node (lf 15101313232) (lf 1130512367516958732) (lf 15101313232) (lf 15101313232)) (node (lf 3547567) (lf 1044942874816839688) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 8633850937998068514856) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 8486484160886587736122) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177963) (lf 1130525562596212762) (lf 16175177963) (lf 16175177963)) (node (lf 3482023) (lf 7674701295563557027852) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044227608580) (lf 8855247897879028072492) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 114912724082829) (lf 9150639015030982262860) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 1130534359763107882) (lf 2056371) (lf 2056371)) (node (lf 94567328940076) (lf 7305793443383040573466) (lf 94567328940076) (lf 94567328940076)))))) (node (node (node (node (node (lf 286725) (lf 12080701492) (lf 1044949473094664218) (lf 286725)) (node (lf 95119098552453) (lf 11543429164) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724033677) (lf 1035944469373567060) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 909831586185822270) (lf 2007157) (lf 2007157))) (node (node (lf 1663115) (lf 981896874993221643) (lf 8191210146121038413866) (lf 1663115)) (node (lf 95119232770189) (lf 9150449850652492824628) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 1080992560946430052) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 675614713043927048) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 7527082315773431414812) (lf 14161207443) (lf 14161207443)) (node (lf 134152566751380) (lf 116561923440716) (lf 134152566751380) (lf 134152566751380)) (node (lf 7181475939) (lf 1103500665357533196) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 8191246156226359771144) (lf 3457353) (lf 3457353))) (node (node (lf 1279039888305635348) (lf 810740297675210792) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 8634085135074296856634) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 137999849668640) (lf 15906480301) (lf 15906480301)) (node (lf 3424627) (lf 7453367388276404027404) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335435) (lf 12482723851) (lf 127556636950560) (lf 1335435)) (node (lf 1035920284480454790) (lf 954857684774584364) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449731143) (lf 1117009263874310228) (lf 7449731143) (lf 7449731143)) (node (lf 16645021926) (lf 1130525565414785092) (lf 16645021926) (lf 16645021926))) (node (node (lf 7526974222789667537028) (lf 1117009263874179083) (lf 8191327250706466537534) (lf 7526974222789667537028)) (node (lf 1564847) (lf 9150539922645040398388) (lf 1564847) (lf 1564847)) (node (lf 1794139) (lf 1103463281693196296) (lf 1794139) (lf 1794139)) (node (lf 3473693) (lf 7674539163777948139528) (lf 3473693) (lf 3473693))) (node (node (lf 99516339626117) (lf 126454307012636) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814563866) (lf 136353669906516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400242012121219110) (lf 1103490770289606676) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 7010438364923710062604) (lf 3473749) (lf 3473749))) (node (node (lf 4228112411) (lf 131952670539816) (lf 4228112411) (lf 4228112411)) (node (lf 126457193447558) (lf 9150539929242110165056) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192090855) (lf 16443572256) (lf 132507192090855) (lf 132507192090855)) (node (lf 3473789) (lf 7010456383720266088468) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000343173) (lf 15033171979) (lf 8191120070829955956772) (lf 10000343173)) (node (lf 1044928033423917192) (lf 9150566939844758159404) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123159329734800) (lf 126450683117654) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986864223) (lf 1130525565817438282) (lf 7986864223) (lf 7986864223))) (node (node (lf 1433745) (lf 1053962168901124186) (lf 1044946177512521798) (lf 1433745)) (node (lf 16174653609) (lf 8855446060660679245876) (lf 16174653609) (lf 16174653609)) (node (lf 1126020317460381850) (lf 1103490769484300296) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244331) (lf 8191093033839028895752) (lf 3244331) (lf 3244331))) (node (node (lf 10067542152) (lf 8855392004271011168284) (lf 10067542152) (lf 10067542152)) (node (lf 106115691405487) (lf 128657893703776) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870067985174806694) (lf 1130496975025029142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 747674506507845644) (lf 3375457) (lf 3375457))) (node (node (lf 10625756967207516225564) (lf 8855392010868080934952) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 50032947060803) (lf 8265096220299510841420) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192074449) (lf 1130534359360454692) (lf 132507192074449) (lf 132507192074449)) (node (lf 85770967482396) (lf 7674728322658879438870) (lf 85770967482396) (lf 85770967482396)))) (node (node (node (lf 1368199) (lf 981886979388424203) (lf 1044928583178731558) (lf 1368199)) (node (lf 129205167022243) (lf 12080300084) (lf 129205167022243) (lf 129205167022243)) (node (lf 12544308436063486623812) (lf 1117012562409193562) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3416479) (lf 138004280361054) (lf 3416479) (lf 3416479))) (node (node (lf 14026940557) (lf 1080992562489983082) (lf 1071984269159415896) (lf 14026940557)) (node (lf 3557187619) (lf 123157785346106) (lf 3557187619) (lf 3557187619)) (node (lf 1843297) (lf 1130485979237498892) (lf 1843297) (lf 1843297)) (node (lf 3277113) (lf 8781415865796572561416) (lf 3277113) (lf 3277113))) (node (node (lf 120407194837147) (lf 1053928081826021404) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570650179) (lf 918836584336949306) (lf 5570650179) (lf 5570650179)) (node (lf 1630361895557480490) (lf 1130493676758532122) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 8191102043237306908684) (lf 3391851) (lf 3391851))) (node (node (lf 12013887651) (lf 1116985074618499112) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 9150566957436944203852) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 1103489672254357546) (lf 2023669) (lf 2023669)) (node (lf 1116985074618007563) (lf 7010528444612839030810) (lf 1116985074618007563) (lf 1116985074618007563))))) (node (node (node (node (lf 548883) (lf 954862082686615563) (lf 936838887815544864) (lf 548883)) (node (lf 774711505958748292) (lf 126455380754476) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 936861435992506508) (lf 8265123246295321624660) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958517) (lf 972881980969123902) (lf 958517) (lf 958517))) (node (node (lf 80999653353768227677749252) (lf 1035940071326973963) (lf 1044949474168406058) (lf 80999653353768227677749252)) (node (lf 15906218125) (lf 918833286741590068) (lf 15906218125) (lf 15906218125)) (node (lf 6510288983) (lf 9150666050922397696102) (lf 6510288983) (lf 6510288983)) (node (lf 3195157) (lf 7231799291609604079624) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 810733701544968220) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705077) (lf 13691027532) (lf 8120705077) (lf 8120705077)) (node (lf 15504007331) (lf 1130534357749841932) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 1044946173351772168) (lf 3260747) (lf 3260747))) (node (node (lf 86322065875085) (lf 8486313014205142695976) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 1116994970223149114) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211051) (lf 138001460477984) (lf 7584211051) (lf 7584211051)) (node (lf 3375481) (lf 8781532961585907662860) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 12886040640) (lf 127557308121120) (lf 1597603)) (node (lf 2751782949) (lf 8634031084182186917932) (lf 2751782949) (lf 2751782949)) (node (lf 6510223437) (lf 9150639019429028773972) (lf 6510223437) (lf 6510223437)) (node (lf 1121531563521933528) (lf 1130534361507938372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 139275) (lf 128649974693899) (lf 7674737355146901635140) (lf 139275)) (node (lf 16040452267) (lf 1035926877187522612) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 1130488177992351752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 738665108095631368) (lf 3211553) (lf 3211553))) (node (node (lf 7822230220957683957892) (lf 8043618171436002656284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911211163) (lf 15435874390) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805324288199) (lf 1130517865612050452) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408215) (lf 693631310576697356) (lf 3408215) (lf 3408215))) (node (node (lf 6375858207) (lf 8043645199630836695080) (lf 6375858207) (lf 6375858207)) (node (lf 5973352519) (lf 1116998268757917760) (lf 5973352519) (lf 5973352519)) (node (lf 1080995317913796782) (lf 1130496975964553252) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3383707) (lf 8191237155624174780436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 8191210142822503530532) (lf 11074117765)) (node (lf 58826892337187) (lf 1035922479141126188) (lf 58826892337187) (lf 58826892337187)) (node (lf 1728595) (lf 1080990361923141718) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 1103500669920936016) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1433735) (lf 1053965465221333003) (lf 8781587036667273412678) (lf 1433735)) (node (lf 12953395345) (lf 1080962874132430900) (lf 12953395345) (lf 12953395345)) (node (lf 6510338139) (lf 1103496267042521096) (lf 6510338139) (lf 6510338139)) (node (lf 3391789) (lf 7231871349203642138632) (lf 3391789) (lf 3391789))) (node (node (lf 14496727176) (lf 1053928081825906716) (lf 14496727176) (lf 14496727176)) (node (lf 105565935583390) (lf 15704342628) (lf 105565935583390) (lf 105565935583390)) (node (lf 136905372803241) (lf 1103490770423824406) (lf 136905372803241) (lf 136905372803241)) (node (lf 3514795) (lf 891789696731185164) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 92365688324136) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 8855392030659290234956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177961) (lf 1130511269750145062) (lf 16175177961) (lf 16175177961)) (node (lf 1116978478823964700) (lf 1044949472826228758) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 2751602697) (lf 1053944574500093959) (lf 1044942876830105638) (lf 2751602697)) (node (lf 8633913990596238000266) (lf 126455917625396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544308436063486509076) (lf 9150639022727563657306) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211529) (lf 5534653800828964536328) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 756690505076899868) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 131953878499386) (lf 12148170915) (lf 12148170915)) (node (lf 53332287299617) (lf 1130493675819008012) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 7969849198544423469064) (lf 3440955) (lf 3440955))) (node (node (lf 120409073901723) (lf 8855473069064303984668) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 8634031091878768312378) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 1130511268944838682) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539307) (lf 7453250294686092181516) (lf 3539307) (lf 3539307))) (node (node (lf 29140078370853) (lf 7527082324569524437036) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 9150593979034708475980) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 1130514568553513002) (lf 2007219) (lf 2007219)) (node (lf 918828887084204043) (lf 7674611231267590848538) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 1138821) (lf 98965107015732) (lf 909820588183601184) (lf 1138821)) (node (lf 10846892702916925472774) (lf 8486340038001930223660) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436465227) (lf 9150566961834990714964) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 1130525565012131902) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 981901273039798283) (lf 7969876249829001691198) (lf 95118293082253)) (node (lf 3154468903) (lf 9150503893848021368884) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 137999045009434) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 1044917586049024008) (lf 3293463) (lf 3293463))) (node (node (lf 14295408787) (lf 102265050841116) (lf 14295408787) (lf 14295408787)) (node (lf 171531867521064) (lf 136353133035596) (lf 171531867521064) (lf 171531867521064)) (node (lf 1603345245797105732) (lf 1130493676355878932) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3457357) (lf 8781587002582412951560) (lf 3457357) (lf 3457357))) (node (node (lf 86321998758028) (lf 112161460944936) (lf 86321998758028) (lf 86321998758028)) (node (lf 116561924366468) (lf 9150639005135377612858) (lf 116561924366468) (lf 116561924366468)) (node (lf 7584210991) (lf 138001997414432) (lf 7584210991) (lf 7584210991)) (node (lf 3473785) (lf 8781541968785162420236) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483101701) (lf 14227767307) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 11342766245) (lf 1008900880974135340) (lf 11342766245) (lf 11342766245)) (node (lf 6510223377) (lf 1053962166686400598) (lf 6510223377) (lf 6510223377)) (node (lf 136905574121688) (lf 1103500669249847366) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 253963) (lf 1008926169741606923) (lf 7674755369545411149892) (lf 253963)) (node (lf 11745468585) (lf 8265123228703135580212) (lf 11745468585) (lf 11745468585)) (node (lf 12765570287405265141786) (lf 1103473177297993736) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195173) (lf 936823494652723208) (lf 3195173) (lf 3195173))) (node (node (lf 1252047976952643590) (lf 864776896133988380) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1126002723126591642) (lf 123159932829786) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135805726941383) (lf 138004279754772) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 7231817308207136849932) (lf 3359067) (lf 3359067))) (node (node (lf 12819095703) (lf 8265060171711282511912) (lf 12819095703) (lf 12819095703)) (node (lf 5436383241) (lf 9150566950839874437184) (lf 5436383241) (lf 5436383241)) (node (lf 131407344877742) (lf 1103490771363348516) (lf 131407344877742) (lf 131407344877742)) (node (lf 3506559) (lf 7010456384819777716246) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221798021) (lf 16107233392) (lf 1044942876695887908) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 8855473077860397006892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 1008926170010091610) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 127557308424272) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 131950455947364) (lf 1044957172628963398) (lf 1140957193)) (node (lf 864786797510852752) (lf 8855491096656953032756) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 6376087639) (lf 1103503963624030216) (lf 6376087639) (lf 6376087639)) (node (lf 3522861) (lf 8191102041038283653128) (lf 3522861) (lf 3522861))) (node (node (lf 50031738724379) (lf 8486484144393913319452) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 131956831289446) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465768) (lf 1103496267982045206) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457381) (lf 6272631652368769122316) (lf 3457381) (lf 3457381))) (node (node (lf 6644129827) (lf 8265123222106065813544) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 1035940071327055948) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 1103496269055787046) (lf 958547) (lf 958547)) (node (lf 11274616843) (lf 765696601867157530) (lf 11274616843) (lf 11274616843)))) (node (node (node (lf 1138699) (lf 918839882200645643) (lf 8191291208715307974694) (lf 1138699)) (node (lf 1351104630041640972) (lf 837768493448773684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1098995421161226388) (lf 1080987063388242016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178765) (lf 6124949611188743929864) (lf 3178765) (lf 3178765))) (node (node (lf 3422773267) (lf 94568469331996) (lf 3422773267) (lf 3422773267)) (node (lf 837768498751226002) (lf 12885606464) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025179345) (lf 1103489670241091596) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244351) (lf 7674728314962298044424) (lf 3244351) (lf 3244351))) (node (node (lf 8043618172539944263818) (lf 9150666010240467468316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235342531) (lf 1008908577555529786) (lf 15235342531) (lf 15235342531)) (node (lf 9224444023324234301610) (lf 936833392740794394) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408241) (lf 7231979437793722482700) (lf 3408241) (lf 3408241))) (node (node (lf 55528894275589) (lf 810742497637990444) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495237412451287052) (lf 1117004865827799116) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 1130525563669954602) (lf 2023603) (lf 2023603)) (node (lf 981879282806915083) (lf 8191210137324945391642) (lf 981879282806915083) (lf 981879282806915083))))) (node (node (node (node (lf 1204359) (lf 1053941277911760948) (lf 891820483057057824) (lf 1204359)) (node (lf 10847144907794593103878) (lf 918828888695078956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 1103490773510832196) (lf 974951) (lf 974951))) (node (node (lf 112710479093893) (lf 116554944118795) (lf 8191246185913173721150) (lf 112710479093893)) (node (lf 7449468967) (lf 954862083760619572) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 138003608412254) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 6125012661583527231496) (lf 3277083) (lf 3277083))) (node (node (lf 14295474325) (lf 10469687324) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 14227898452) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 1103486372243030036) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 8781650052977196253192) (lf 3342673) (lf 3342673))) (node (node (lf 2214846487) (lf 123156577386536) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 918839883811356736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960495) (lf 138002668584992) (lf 7449960495) (lf 7449960495)) (node (lf 3375485) (lf 8781559983183671934988) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 1138774) (lf 1044926384021225508) (lf 4630618117)) (node (lf 11342749833) (lf 1116987273641639980) (lf 11342749833) (lf 11342749833)) (node (lf 123709085556881) (lf 1035951066443415638) (lf 123709085556881) (lf 123709085556881)) (node (lf 3113076) (lf 1103512763877933126) (lf 3113076) (lf 3113076))) (node (node (lf 81605370723245044590002182) (lf 1035947770391609434) (lf 1044949475913236548) (lf 81605370723245044590002182)) (node (lf 16174669993) (lf 8855419039062914973748) (lf 16174669993) (lf 16174669993)) (node (lf 120410684874907) (lf 855758703843328008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 7231862342004387381256) (lf 3227943) (lf 3227943))) (node (node (lf 10134659209) (lf 8633995046589074866204) (lf 10134659209) (lf 10134659209)) (node (lf 4362592303) (lf 131956025983066) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266394278) (lf 134700240994326) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 8191048000041778364428) (lf 3490139) (lf 3490139))) (node (node (lf 53328528777233) (lf 954855485751328808) (lf 53328528777233) (lf 53328528777233)) (node (lf 1477229060987322376) (lf 1053947873035321408) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 202317723713616) (lf 1103500666968145956) (lf 202317723713616) (lf 202317723713616)) (node (lf 10470088732) (lf 7305766419586253045782) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 319495) (lf 16644137080) (lf 8781541981979301953572) (lf 319495)) (node (lf 102815948431523) (lf 102266661453876) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 1130534362313244752) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 1053968765702455398) (lf 1044953874765119568) (lf 5435957257)) (node (lf 1080969475363504272) (lf 112162668904506) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 15034212570) (lf 1103512759717183496) (lf 15034212570) (lf 15034212570)) (node (lf 3522869) (lf 7305676339897124077576) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897477251082) (lf 8634085118581622439964) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 138004279771158) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 7674584201973245181964) (lf 3408231) (lf 3408231))) (node (node (lf 15235063971) (lf 1008898682219397160) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 981896875664425036) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 138004279902246) (lf 811091) (lf 811091)) (node (lf 92368037249064) (lf 6125057707475405668378) (lf 92368037249064) (lf 92368037249064)))) (node (node (node (lf 614411) (lf 1053947874981527616) (lf 1071984265803972646) (lf 614411)) (node (lf 164929764360204) (lf 864790090273521716) (lf 164929764360204) (lf 164929764360204)) (node (lf 48934106488855) (lf 9150639026026098540640) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 7674476113383164837896) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 8486276978811053899804) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 126456722931776) (lf 3557072917) (lf 3557072917)) (node (lf 123709958062288) (lf 1130514566540247052) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211591) (lf 8781532959386884407304) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236565) (lf 9150359772062875484200) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 8634058113476532584506) (lf 1613893) (lf 1613893)) (node (lf 15906726093) (lf 138004279803930) (lf 15906726093) (lf 15906726093)) (node (lf 3506545) (lf 7969849200743446724620) (lf 3506545) (lf 3506545))) (node (node (lf 95119098552483) (lf 9150395803058917769260) (lf 95119098552483) (lf 95119098552483)) (node (lf 130305886871749) (lf 9150666036628746534988) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 882809988421550142) (lf 1859795) (lf 1859795)) (node (lf 1035922479140667403) (lf 7674728324857902694426) (lf 1035922479140667403) (lf 1035922479140667403)))))) (node (node (node (node (node (lf 155659) (lf 12080021515) (lf 8781650062872800903194) (lf 155659)) (node (lf 99517145063557) (lf 119858310889516) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323533) (lf 1053958868151484500) (lf 130306155323533) (lf 130306155323533)) (node (lf 991349) (lf 1130514569895690302) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 981896878281670732) (lf 1044943976610185258) (lf 1155085)) (node (lf 130303739125901) (lf 7822338320538517733428) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287348821) (lf 1117021358502264932) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 6051207670890045292552) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 7822230220953321111580) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 13690912844) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181492323) (lf 1130525561656688652) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 1044943974328483848) (lf 3490121) (lf 3490121))) (node (node (lf 1279039888305635340) (lf 8043591156435308150824) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289283) (lf 9150593969139103825978) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080994218401956012) (lf 134701583253536) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3473779) (lf 7674728317161321299980) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597579) (lf 12483387450) (lf 936859778536783904) (lf 1597579)) (node (lf 1035923583082487942) (lf 8265096202707324796972) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7449862223) (lf 8634112170965712289876) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 134705745264708) (lf 2039929) (lf 2039929))) (node (node (lf 7527046280383705464964) (lf 119852807929867) (lf 1044953873557159998) (lf 7527046280383705464964)) (node (lf 1958063) (lf 981883680853770292) (lf 1958063) (lf 1958063)) (node (lf 52232909905995) (lf 1103464381204840456) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490077) (lf 8191047997842755108872) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670533) (lf 128653330300956) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414162721943142426) (lf 14630469718) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400238163494748198) (lf 1130512368053829652) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490133) (lf 7453160222693544607756) (lf 3490133) (lf 3490133))) (node (node (lf 6375596059) (lf 136350717116456) (lf 6375596059) (lf 6375596059)) (node (lf 5436399685) (lf 1008911876090413120) (lf 5436399685) (lf 5436399685)) (node (lf 132507192090799) (lf 16846225440) (lf 132507192090799) (lf 132507192090799)) (node (lf 3506557) (lf 855765297221861396) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074084997) (lf 819207) (lf 7231979450987862016036) (lf 11074084997)) (node (lf 1400875) (lf 8486511174787770613804) (lf 1400875) (lf 1400875)) (node (lf 131955422757008) (lf 128649974808662) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986864191) (lf 134705745313866) (lf 7986864191) (lf 7986864191))) (node (node (lf 1302667) (lf 1117012562409111563) (lf 7969930297422576746566) (lf 1302667)) (node (lf 12953428113) (lf 9150593965840568942644) (lf 12953428113) (lf 12953428113)) (node (lf 9224371956382669815962) (lf 1130512367248523272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260715) (lf 1044925282630533128) (lf 3260715) (lf 3260715))) (node (node (lf 118757323341960) (lf 9150539909450900865052) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691405471) (lf 131956428636256) (lf 106115691405471) (lf 106115691405471)) (node (lf 136905372803303) (lf 1103486372377247766) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408225) (lf 765688905285763084) (lf 3408225) (lf 3408225))) (node (node (lf 10625756967207516225552) (lf 9150539916047970631720) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979623499) (lf 954875277900152908) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194345) (lf 1130496976098770982) (lf 16175194345) (lf 16175194345)) (node (lf 1035913683047514123) (lf 1044942875756363798) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1630343) (lf 981886982677020730) (lf 7231979452087373643814) (lf 1630343)) (node (lf 6862972516324592599178) (lf 119858847760436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308436063486623764) (lf 8634112174264247173210) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3482023) (lf 1130534363252768862) (lf 3482023) (lf 3482023))) (node (node (lf 1187977) (lf 1080992560946429963) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 12483067962) (lf 3557187603) (lf 3557187603)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309881) (lf 7231979435594699227144) (lf 3309881) (lf 3309881))) (node (node (lf 102814874558611) (lf 1080949679992897564) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644392003) (lf 8633995063081749282874) (lf 6644392003) (lf 6644392003)) (node (lf 130307900334283) (lf 1130494776270176282) (lf 130307900334283) (lf 130307900334283)) (node (lf 3441003) (lf 7010528436916257636364) (lf 3441003) (lf 3441003))) (node (node (lf 15235113123) (lf 8634112146776456478760) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 1008918473428697164) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 1130511270018580522) (lf 2056437) (lf 2056437)) (node (lf 11543085063) (lf 7231889373497756303386) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 548899) (lf 98965106901044) (lf 765703198936973344) (lf 548899)) (node (lf 810740302977712260) (lf 128654404042796) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1062963875027697804) (lf 981901273710936148) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2040053) (lf 1103500668712976446) (lf 2040053) (lf 2040053))) (node (node (lf 81000833945388945089052676) (lf 1053954470104891403) (lf 1044953872214982698) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 8486421107193269551156) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 9150666053121420951658) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 7305586267904576503816) (lf 3162391) (lf 3162391))) (node (node (lf 10182836931262867980292) (lf 8486313007608072929308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120606761) (lf 126457528238156) (lf 8120606761) (lf 8120606761)) (node (lf 15772442819) (lf 1130485979774369812) (lf 15772442819) (lf 15772442819)) (node (lf 3293515) (lf 7969930263337716285448) (lf 3293515) (lf 3293515))) (node (node (lf 86321998758028) (lf 9150395800859894513704) (lf 86321998758028) (lf 86321998758028)) (node (lf 112163408068740) (lf 8634112156672061128762) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129856929871) (lf 134703328296992) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 7453376395475658784780) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 13690830859) (lf 127557845057568) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 8855392013067104190508) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965261) (lf 9150666041026793046100) (lf 7583965261) (lf 7583965261)) (node (lf 136905708437736) (lf 1130514570432561222) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 253969) (lf 131948912230411) (lf 7969885260326791331908) (lf 253969)) (node (lf 12819226791) (lf 1053941275965440052) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275482) (lf 137997836353544) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244321) (lf 747672307484590088) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 837755299309240348) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 15704342614) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108608413863) (lf 1103503964429336596) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 6125012663782550487052) (lf 3424599) (lf 3424599))) (node (node (lf 10671579287) (lf 8265006128515753967656) (lf 10671579287) (lf 10671579287)) (node (lf 5436399625) (lf 8265123235300205346880) (lf 5436399625) (lf 5436399625)) (node (lf 1080995317913796782) (lf 1130507971080994852) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3408255) (lf 7969885233938512265236) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221601413) (lf 15704580202) (lf 1044939578160955428) (lf 13221601413)) (node (lf 58827831877675) (lf 1053936877919043628) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 1080992560946430038) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652350) (lf 1130522267685158992) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1433759) (lf 1117015860944044043) (lf 8191327255104513048646) (lf 1433759)) (node (lf 16174817449) (lf 1116991671688265780) (lf 16174817449) (lf 16174817449)) (node (lf 53332690001999) (lf 1130517864806744072) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440941) (lf 7305658325498614562824) (lf 3440941) (lf 3440941))) (node (node (lf 1269787) (lf 1080949679992782876) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 16107044964) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136355549880550) (lf 1130512368188047382) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375461) (lf 936825693675978764) (lf 3375461) (lf 3375461))) (node (node (lf 2885984291) (lf 1053934678895673384) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 9150539935839179931724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177937) (lf 1103490771497566246) (lf 16175177937) (lf 16175177937)) (node (lf 774711497837576203) (lf 8781587010278994346006) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 9740061023700435124228) (lf 1053944574500093963) (lf 7674737338654227218470) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 128654940913716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311307530437) (lf 9150666044325327929434) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 5682227753418909384712) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 8043537106642709839900) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401457315920) (lf 1130494775330652172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473723) (lf 1044939576281907208) (lf 3473723) (lf 3473723))) (node (node (lf 120409073868947) (lf 9150620974244193681436) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 8855392020763685584954) (lf 15235326147) (lf 15235326147)) (node (lf 129207851638955) (lf 1103490770692259866) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 7674611223571009454092) (lf 3285391) (lf 3285391))) (node (node (lf 55528357437477) (lf 7822230229749414133804) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104516) (lf 1035940071327170636) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056439) (lf 1103496269324222506) (lf 2056439) (lf 2056439)) (node (lf 954857684640038923) (lf 8191120065332397817882) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 1204357) (lf 98962757812235) (lf 882809985133166624) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 9150449846254446313516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 1008922871475208276) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 134705745215550) (lf 991351) (lf 991351))) (node (node (lf 112710479126669) (lf 1008922873824018516) (lf 1044942878440718398) (lf 112710479126669)) (node (lf 4228243499) (lf 954862082821095476) (lf 4228243499) (lf 4228243499)) (node (lf 8120901717) (lf 137999716098084) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 8781325793804024987656) (lf 3162395) (lf 3162395))) (node (node (lf 117110136283283) (lf 105563585773596) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405189058732654632) (lf 14227783764) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1603345245797105700) (lf 1103473178103300116) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3490125) (lf 8191327221019652587528) (lf 3490125) (lf 3490125))) (node (node (lf 10537304204) (lf 116559507521576) (lf 10537304204) (lf 10537304204)) (node (lf 1630279) (lf 7822338327135587500096) (lf 1630279) (lf 1630279)) (node (lf 7449960551) (lf 138002265882656) (lf 7449960551) (lf 7449960551)) (node (lf 3506553) (lf 7674755338759085572108) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 7453232293481722200100) (lf 4630585349)) (node (lf 92919941079177) (lf 94564711579692) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 1080983764853276758) (lf 7583965201) (lf 7583965201)) (node (lf 2056427) (lf 1130525565549002822) (lf 2056427) (lf 2056427))) (node (node (lf 385035) (lf 119853479051275) (lf 1044946177378304068) (lf 385035)) (node (lf 12953444525) (lf 981883681524891700) (lf 12953444525) (lf 12953444525)) (node (lf 122610245066955) (lf 1130494775062216712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260709) (lf 127552475889672) (lf 3260709) (lf 3260709))) (node (node (lf 1252047977422446598) (lf 864776897073512476) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1564735) (lf 14630551642) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 1103512760522489876) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 7305604284502109274124) (lf 3391835) (lf 3391835))) (node (node (lf 14966579351) (lf 918826689671823400) (lf 14966579351) (lf 14966579351)) (node (lf 5973254153) (lf 1008911876358930496) (lf 5973254153) (lf 5973254153)) (node (lf 1974385) (lf 1130512369127571492) (lf 1974385) (lf 1974385)) (node (lf 3539327) (lf 747680004065984534) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 16107044875) (lf 8781532974780047196196) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 9150620983040286703660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 8486511200076538052698) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 134705745363024) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 131948912345099) (lf 1071984267951456326) (lf 2214731789)) (node (lf 1080969475363537064) (lf 9150639001836842729524) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 6376087631) (lf 1130525561388253192) (lf 6376087631) (lf 6376087631)) (node (lf 3391797) (lf 1044926382142177288) (lf 3391797) (lf 3391797))) (node (node (lf 50031738707987) (lf 8634058096983858167836) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592289) (lf 136354877866086) (lf 4362592289) (lf 4362592289)) (node (lf 136355549880488) (lf 1130517865746268182) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506533) (lf 7231862344203410636812) (lf 3506533) (lf 3506533))) (node (node (lf 11208532131) (lf 981877084455125032) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 1053954470104973388) (lf 129206375243971) (lf 129206375243971)) (node (lf 974947) (lf 1130517866820010022) (lf 974947) (lf 974947)) (node (lf 954855489039663144) (lf 855768595756744730) (lf 954855489039663144) (lf 954855489039663144)))) (node (node (node (lf 106507) (lf 105558888153099) (lf 1044949473899970598) (lf 106507)) (node (lf 164929764409380) (lf 8633913994989921583156) (lf 164929764409380) (lf 164929764409380)) (node (lf 1098997070629994644) (lf 1117015860944076896) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195149) (lf 7231754255613330292744) (lf 3195149) (lf 3195149))) (node (node (lf 5570256915) (lf 7822194192156302082076) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 119859653066816) (lf 1482805) (lf 1482805)) (node (lf 123709958062288) (lf 1130511268005314572) (lf 123709958062288) (lf 123709958062288)) (node (lf 3350935) (lf 7969876220142187741192) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 94569274638376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 1116994970223034426) (lf 14161633475) (lf 14161633475)) (node (lf 9224435015574619766954) (lf 1130517866014703642) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441009) (lf 7305766414088694906892) (lf 3441009) (lf 3441009))) (node (node (lf 88253503491431971867082756) (lf 8486313016404165951532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495239061920055308) (lf 8634112166567665778764) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056419) (lf 134705745051690) (lf 2056419) (lf 2056419)) (node (lf 1008900880973791243) (lf 1044939577489866778) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 1335431) (lf 1053941275965161483) (lf 936856480001851424) (lf 1335431)) (node (lf 127005338443943) (lf 8486421102795223040044) (lf 127005338443943) (lf 127005338443943)) (node (lf 6375989323) (lf 1035944469373681748) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 1130512371275055172) (lf 974935) (lf 974935))) (node (node (lf 112711552835717) (lf 1035944469373550603) (lf 1044943977952362558) (lf 112711552835717)) (node (lf 7449600047) (lf 8486457135990288580660) (lf 7449600047) (lf 7449600047)) (node (lf 16711885013) (lf 138004682154094) (lf 16711885013) (lf 16711885013)) (node (lf 3375389) (lf 6272586614173472079880) (lf 3375389) (lf 3375389))) (node (node (lf 12147925125) (lf 119857237147676) (lf 12147925125) (lf 12147925125)) (node (lf 32439015923739) (lf 126458065109076) (lf 32439015923739) (lf 32439015923739)) (node (lf 56631493189671) (lf 1130507970007253012) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 1071984263790706696) (lf 3375445) (lf 3375445))) (node (node (lf 4228128799) (lf 11275108392) (lf 4228128799) (lf 4228128799)) (node (lf 13356253318) (lf 8043735284817523802176) (lf 13356253318) (lf 13356253318)) (node (lf 7449927759) (lf 134704670638112) (lf 7449927759) (lf 7449927759)) (node (lf 3391869) (lf 8191291194421656813580) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483200005) (lf 14630469643) (lf 8781397866791225835556) (lf 2483200005)) (node (lf 15637749925) (lf 8265123224305089069100) (lf 15637749925) (lf 15637749925)) (node (lf 132505178579089) (lf 1053965465221333078) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056429) (lf 1130534361642156102) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 1053962166686400519) (lf 1044953873959813188) (lf 1187979)) (node (lf 16174817455) (lf 9150566944242804670516) (lf 16174817455) (lf 16174817455)) (node (lf 1126021967331868874) (lf 1130507969201946632) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260711) (lf 7305649318299359805448) (lf 3260711) (lf 3260711))) (node (node (lf 14563860629) (lf 9150503880653881835548) (lf 14563860629) (lf 14563860629)) (node (lf 4362592287) (lf 136354072559706) (lf 4362592287) (lf 4362592287)) (node (lf 8781695141208057757862) (lf 137998775877654) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539291) (lf 1044919785340747788) (lf 3539291) (lf 3539291))) (node (node (lf 53330676293661) (lf 8043735271623384268840) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477229061658411016) (lf 1116998268758032448) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 202317723713616) (lf 1130525563267301412) (lf 202317723713616) (lf 202317723713616)) (node (lf 10469212171) (lf 7969849206241004863510) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 581639) (lf 918836583665713163) (lf 8781587017975575740452) (lf 581639)) (node (lf 129204227498147) (lf 105565196386356) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 1035947767908565082) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 1103503968992739416) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 1053968763756265483) (lf 1044957173300052048) (lf 5436088337)) (node (lf 1080969475229286544) (lf 116560715481146) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 123160269373598) (lf 1130534357481406472) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178809) (lf 7453250292487068925960) (lf 3178809) (lf 3178809))) (node (node (lf 85232590957989897410068490) (lf 8855446047466539712540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 8043645209526441345082) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 1130534358420930582) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424615) (lf 6272640659568023879692) (lf 3424615) (lf 3424615))) (node (node (lf 11476983971) (lf 8634085125178692206632) (lf 11476983971) (lf 11476983971)) (node (lf 1053954476615417994) (lf 8486484170782192386124) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 811059) (lf 1130534359494672422) (lf 811059) (lf 811059)) (node (lf 92365687947275) (lf 6272640667264605274138) (lf 92365687947275) (lf 92365687947275)))) (node (node (node (lf 1155211) (lf 1053947873035026443) (lf 7231979454286396899370) (lf 1155211)) (node (lf 11611234469) (lf 8043645206227906461748) (lf 11611234469) (lf 11611234469)) (node (lf 52232641372183) (lf 9150666047623862812768) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 8190984947447971807240) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 8633850931400998748188) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 128655746220096) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101264080) (lf 936825696159399948) (lf 15101264080) (lf 15101264080)) (node (lf 3227975) (lf 7453376393276635529224) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236557) (lf 98967321215016) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704884293) (lf 8855419042361449857082) (lf 5704884293) (lf 5704884293)) (node (lf 15906726061) (lf 1130534358689366042) (lf 15906726061) (lf 15906726061)) (node (lf 3539313) (lf 8191210129628363997196) (lf 3539313) (lf 3539313))) (node (node (lf 99517145063587) (lf 105564659515436) (lf 99517145063587) (lf 99517145063587)) (node (lf 112713566560397) (lf 981901273039814740) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 1130511271360757822) (lf 1859763) (lf 1859763)) (node (lf 1053936877918584843) (lf 1044942876024799258) (lf 1053936877918584843) (lf 1053936877918584843)))))))
set_option maxRecDepth 524288 in
private def p36721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c25483d2a37302048dc521ba28e38da90cc05b2405485e07680f323ce35a290acd71228e35ca909c06f000604c2897c047225d48460799202a41f1a44098520d810a0342905d2070179480e90180bca4131e2c34852078d2248163c58684a4071a1c900d141026147fe2ae8d50a3fb01e403d8d6893ef165c4fb51fb80b60bf418981310dbe47ae3cc868ea383016c8f551b780b600d406d8db380de02f48db866a8d3b36cc65983ab1b6d195632e82af00ca195403f869d0c7618e431b91c106960d4c16081b9036208847338d7f005a0f8c72584a9133547de0e7807b080a0fec7168e4b00820d8400851c1a3f619740328dc50caa47dc115823323e2337a32ed1fb1b8a377c116865d238236a232ecddf0c760a948fe83530d3a19541408dfb052a01ec02e81b91cce46c405e86850cba1af48de51fd8d3a19546d491f70c76036c66f806100860d2c1608072a3f71954144869ca3f30d541a551dfa3be1ae28f4c1a3026119663cc86b88cab195406391c48cab343434e8da901ae0a9403b863f0caa37ec1488659238a032c0dc81b50362399c6af8d7f02fe016c8d891c123d202f414a8ddf11f308d41104659854a47dc00f80d11a1a1a746d4802923ce35fc0bf86551bf618fc14881d71bbe0a5402e802d01ae470403b86390c6e06e40da83e31cce357c72591b101e612a447c46559a1a1a746d480d723820a9403b82710c7618e431b827f04de3714014802d0076479c6bf817f011a19d432a86970cb20d3c0dc81b507c6399c6af8e4b01e612a40ad4659a3ce371434e827106aa343401d8da901ae470403b8d7f02fe023433b86590d5a07028fbc69d0c76030c06282c7069d23e60ad80bd0d321c363cd86828d3b23e48ed8dfb00f636a48e091c50186031c0dc81b50362399c6af8d7f236246d407991f701ae036c06f8d0d19be397402180a707ca0fec2028e4b1c5a12a41b0815b079a1a743b7870ca3ef03cc02d807b0c7618e431b91e9017a0924125815916fa1a5c26686550d56070a8f4c0f300b647a28fac1c1017a47ce8db86aaa3e3010c03951ef8c7618e48f6c08102e946d68da817f00fe34328f5c0f3017a47a634086830d0a195432c865d0d561a6434881c302b6132c09951e7836246628f2c6930ede1afa8f1c13100de478634791df8f3219aa47cc63911f2281a8eec7ad0f01476e31d86370427020c10948f991f247128ecc0df1cb9475e1fd83e0a3ab18e427151558c3a45528e9c63b06a5474604283e2a39f016c09851cd85fa00fc0fb51cb8c760d2a8e4c5050abe28d6334876291f318e431b80c3018e06e40d88e671afe36a426a84cd095246d472583e111f228d40c983fb09f5471e3d787658f421d928e2c63b23870a941a946638d8202f43318688a37318ec31c91b884270aac135420b8416006410951c1833218ec31c819b033a35fc6af91bf810246e28dec1d1042946ee2718e66a37304040bc51b78f321a028dac17b02fa05fc69c8d0d2367012c05151b18c7218dc211841f235f38fc8a38e4aa35b18ec06580cd06a546ae31d91a98186469e0628352a34b01948d1c2af2343075c110519f80c246723bcc5bb0ccf199c3bc519d81ce01ca87fd0ff0c51466e0249122a33318ec31c834d810205e21a5c34d019e0d2a0f1c4990866454a0f0c1e103c6180a8cbc49f22e1446e30886428f3f185c32846658cca1e7c88d51958c52181c8c9d1850f1d1b5e3d086d68cd319a48c8c79d0c79463e8c384eea31b18841cd8480a31706e4270518989e2461e3a391858cca1e7c31e5183a2f213c2316c60f0c59460630b862883b7076c017517f823645f630782eb060945ee27791798e421e843a346d9823a06420eec63d03ba1b628bbc4290ba545d630882eb02460c128b9c45108cd43362c8839b2199434e246839b21a545c630786308f0b1e142f147238f261c8a39ac7350f5a1a7a8b7c60f0a8e188c317516d8e7a1d34378516b8e3e45a63d68734a2cf1cd43d6878c8c5b151c31651658902458e38f872b8f5a1caa8b0c63b06620ccc1788268a2bf1e4c36c515d85a60afc068515b812e064a8acc2a904d1455e2be83d90815455632685b90f561eb43b951538c5213bc3c887930e9145463058489089e11928a7c0530729453619883352297020c0ec82ab04d145261b883dca28f02141b883e2a28b184c18143358c760cd28a1c3ad1e0d45063b78692a27f0bac181513d8c12146c89dc63d0ea607763c987a283b7076c0ee8602a273019c1cf5137854e0342319c6230c6544d620a8438a267161432146358c1e18d2898c06101ce08f4039512f80c20904039512d82260804017512b854e16ca1eec08507b944a622580c309bd449e66584a919ad447e042836b223d449603383690741448e03080e900e5448603083a0a23f0fe41ee511d8b0a446288dc6070c7944662fc91178bd6190a88ac3c7222712b4888c63d0e6a443e3d6879ca21b0ab4135510b83be099a884c78f0ea31e843a8510784ee441631e86d10ef61e92881c3c70965440629b90f6a1ff1e3487ec7ad0f5543ee0848172a1f3115c22c802ea1ef077c1548228a1eb132c22984aca1e7123421690e6a1e3124424c8b28a1df43ac18890ed933a123c4cc50eb95ea123c57c4bad975a12345dd46298c0e18a2874c42f08662fb2873c39b0775) (ReplayFast.packedGroup 6 0x31c31c863f0c6e0b7494585c70ba2386c2ae8e07258f0f8492e83e2a58b355c4278d5ea58701ec03b8d4525834ac467252bf8c7218dc20f84231aa2451c6a752bd82f605da95dc29503a201ec31b86870d7e02f410e851d0b3216d48d88e66a57318ec152868aa56f03cc0d1807b063a0564904d29d24121a6a386c011017a1c3432b52b5854e16c2959d2b31afd4a8e0ec92a2a5670c746fd52b180fe18dc31d828104d54abe2e385b0a46f48dc05e52ad8d0602f2955c0db1b094aa607880ef1ace1ae46a152738c7218ec9398131010203b40bb52a781064a12952c0e305a94a8e31b863b010609fc13652a1a4ce07020d5c5f70bde18dc0d54d15863a0562671c031006634549228ce2a53f030c16a5265a4ca19e294ec0f302614a6e18e8252a533114c26584aea52f01943db529580f6094a0bac0810c7218ec15182d50186038c0ba9293a33203ec0cb51a1810218e431d801700a201348d05291854209ba942c6370c764a12375c7af0f421baa947c05901b606740e08131233b4824357471d83620abc1a746f7890a13e2364c061008a467233fc71d0dee19fa33ec6c90e8619f2946cd652517038c14482d4a513185c26681e2a48b01fc071828924894a160ef82a904dd198636480110e8619828dcc64b1abd04d61518220821f04d408751a3802e010c8d0c19702ed04d612481351af30cdc1ad484f8b9216c23dbc2a32341043e31b863b15d6043c31b884f237208ac2f385fb0c761edc5378303060a49e48d18d6704620a946568353028604f40dc8d791a7635ec23d8b2e8f6f18dc8dc82e306461bcc37d87b7061e2d6c31b85e70bde18c42508b2f046e2d12087c637250a043a943c4af0f5e1cde3d08736a50b46e431d83550696179c31c85ef0c6e0c445ad8b3b0c62128459784dd09aa38523c8c7930f2146e631b803f134545ce34480bc992b35ac35c8d488e431e84390479d85c60c8a374c3e31c0d1b9e1378de284930d5431b863b04922baa09ac6370c7609245b0403f826a49fc01f8135054a18e431b863b06960d4c16081b9148635ec26a8a3a849318dc19d8afe826b0d6c31b8aff026a0cec09a8249047e3862124c6390c6e2cec64d85e70bf617bc1818daf14de0bf417c830d06462d6c3748631093e1eb42428b210e3e45ca0d5c5b10a7900fe01f81358c6e18ec575403f826a49fc01f86e90f5a1e740d542378c3e134432841ab992a18f209ac2371ad61ae46a4805b04e20ba46f182490dce37248de86c10e861a5431c8637167604d48cc81990366385426a8136826b08dc6b586b91a92016c13882e91bc609243738dc9237a1b043a18695007e1bcc37d87b701da04c409a81ab0c3e1942373c5e70bf618dc11a8daf060629bc0f98b4c8d1b381c2108e1a85d3020431b863b05d11a2e0d8835285d309b41358029019e466201fc03f046f0cdc19d8637021f0d6c57f403f86460c9417482e304921a3401f927f195a47140cc81b51a76016c09886930ede1afc8de82391acd00fe1388d6b197e1b9c67986b91a9236340ce921f1a3e016c098868f0d261e643b7868b0d7e043c8de803f1b9208dc6d746e784e608f46d7468d8dce35ac6c680db0d191ae60d791b88d1b4a0c02c827100de19ac33687990f361ae434691bd1b92043c6798273046a36ba087c0810c7218ec90f8d1f021e05ec0ba81770186005c051521f810218e431d921ea507020431c863b006200cc6798d1f243f03ec0c681768dcf016403d863b054a49fc373834f033206d40dc8d3b1af6358c06d81310d1e1a4c3cc876f0cd61a1c05e8423083e106490f8d728dcf01641aa8d6301b60c4c37386e50e861dbc33986bf00de46f401a8d67046a359293fc2a50c7606c493f834ea503021c0cb527f836218ec15d83528cd319a437447ab8f5a1eac3cf527d9ad215746b95127a24e32b293dc3af1be1481e211841f240d243e070890ea4f303ec8f351b38186031c8d94d11a4f23444671817d19cd34460c1817f1a2149e66898d63030233a293bc6370b6949d66cb819d1aa149ce09880f301de34422cfc05d0d0e1afc05e859f043949c612a80bd0e1a1b0a90fd21f24b149be31c86371bda451c6f5526d8c7218dc1f0925907ca49ae018808ea4d31e2c35e52678d5e49963c5866ea4c718e431b8ccb228e331a911c63b0c6e01d403c807b1ace371c0d89222a4b7496c02d863b0c7204cc1a58355038e139426e84d11bb1481e6e991471ba104e602d80bd240e04e292dc0ed01e6496a930c7ad0dd1497e2908e3aa4bb0dac209525ba3ce359a92cc6390c6e02148a383e119f60fec71952578c6e2d642c88b52a4ab374c2908e2ea4a71e6c33b5251875e375a927c6390c6e359c6b98521228e35c2887c5e30c7a443c3c0524da4761942925c6072479492687e874ea3bb178c8ee874ea48f44ec28b47a38f4618f2922c04d0145490e3cd86c2a40b481435e524180ba48aa91fc381227948f63cf923b8cd21eaa91cc19b02fe02f404792378d021e6433a490f80fe010c05148fd91fa243c0f98962a46b18ec31b858d171d48ce0218045032948c621084251c5d48be02e805f1ba148b60e5826ea457074410b51d780fe18e431b91d6a453489c10a5201a4021afa913c6bf01e64802912c36308fe0e72911d19905564886014826ea43f00c4037521d8aba)) (q (ReplayFast.packedGroup 6 0x6e495b8dae8cdf036c0cc80cf00b218dc8f1806f052a0a740028219256214742da8dfa8673036c0018199019e0ce48f18295256235a219cc003019e08ac117928c826f05ec06d80030332016431c863706721dbc34986b1253a04dc0e18d7309ca451c26e8d7108fe35ea19cc0db0ce20ce435f86870006064c06d8199019e031c02c86390c6e18ec01b866f228e0f848eb83ff0142387c711826b082e379c14a80bc8cdf00d400280cf1b7219bc115928a8cdf036c0cc80cf00b218dc8f1821905360a7428e8e070b6a197219cc0030326033c02c806900de08ac1178339251636e219cc0cf018e18e431b914707c20ffc945869c8067000c0c9817b01b6066402c86390c6e359c03c80f3253a1a4c348876f0f161a1c34d815902b600cc6e9914723ae49446e8403380f206642548dd9037237241248339079202f2001c199019e031c31c86370c7606c40d9866f2372000c9558dc91bb2361401986ff1b8e0ba41378271005200b40bb83e302f6374c03e867725c24b64958876f19de19ec046467780664aac0e0928f0d624aa43b78d190cf6487c0468cee800746e40d980cf0c6e4a9c975824b2596000a125c07b00ee01f46c48cf11bda49bc8eb847f09f637c427588a880074bac95391b9036606c40cc80590496378c6c480db0e0202f434286770f16000c9074701a54e362406786370c760a7c6fd85b50b62172429b84fb1be237ac275847f06822dd233bd1b9254e362406d92eb0332030c06780c700b218e431d86810d0a1e643c586750cd61aac348806f02624af411580ed06aa05dc0bd82d525a209c4046424b8cee46e40d8819900b2092c001928302620a5c905424b8cee4bac8dc81b10332033c06580c700b218e431b863b049605dc014802b01da0f8c098868f0d261e643b7866b0d0e1c0403780bd04560a5c14c82231c0e386c28e8537244a380a33bc0d50ced092e0bd92eb2372053c08781b30362066406780590c6e18ec125867725a202f414b829904a2363470d85b50b62172429b84fb1c16380c275847f16e94b468dc819900b21a0434287990f161aac3488131026e03bc96884d103854b46674921f1a2519de0a7810f019e18dc06d80dd1b3a33a48eb92d11b2d092e0bd814f021e06c40cc805901aa19dc138824b017a1a043cc866b00de08ac1ad81748cef035497591b9036206640658059011a19e433b878b0f361a443418137017a11fc14b82991c06386c29b83a2a5d74a9c8dc81b30362066402c8e151b4637d406d807b052e4bac05e86810d0a1e643c586ab0d220d5c95e52eb8366031c31c863725ca4ba672292e7a28e0f8c71b836b07563892972c0cf0c6e10742108e371cce4b7e29b85b4a5b7157472246ff8cde481c8dc81b11b924aac0a7810f0332033c02c863700f60a5c05e86850f161bfc96d8dd30aba377c2da851d244a37442948ddc806700c40198cef243e346296dc66f018e18e431b914707c637441b583ab1b99481e31c8637240d4b2e213842323624b2c2da52d7853e37ea968c55d109e36a2967c0c700d218e431b8db9228e0f8c1b5869ca59714dc9648e3aa3731ae40d98d59036235243378d4323723574964c0cf258718dc29585b48cdf06cc0d886b90332033c02c86370cde34fc6a48d5901b60a6c95f92c3017a1a143c586bd245a08bc6a092a31a8a074410e851d0b6a46e2916c0cf018e18dc31d91bd042a48b46a252138536478a900c0cf018e18dc31d91bd042a48b46c451e380b219cc3a186c1042a002c00291e28cdf06cc0cc80cf018e016431b863b259219bc14d9201259619cc3a186c1237a08549168df48ce70164339869524254806964866f05360664067805901b60354674921f2562344c6c480ef240246f2965d2c90cde0a6c0cc80cf00b218dc965876f0d0e1afc10a821b0012147405e85b5259b109c8d852cba59219bc96592d925994816902821aa59b033c31b92cca5971ac434992c90cde033c31c863713364b843258af7257a0b3c2d88da88cdf06c40d98199018e016431c863b2506363470a80db00de19ac33787990f161a3c3578131026e03b426892d6a593053c08781b1045608bc96d92cb1b5e4b2470c52cba596033c061822b25b60b7411792d1029e043c0d9819900b24b3c95d876f25c24b9496f864b251636fa972c1b325c64b6473385c71cc94b8e6d385c71b514b8631c863b06762b8a96fc22b045e053c08780cf0366030c96d82dd259e031c31c863f0c6e15743258e451cca0f841f185d124b94b766cb91471b294b6635886930332031c02c86390c7604c409b80ed09964b5e0bb817b03854b3e96e92a31bea4b646fc52cb819e030c11592db05ba08bc96881b325964b3c96b92dd9b7e370c32585c71b894b6e115822f25a206cc067863706aa4b2c96792d71b5a36fc17482c90b62192c6e252d783664a8c6fa8df925ae4b662e392d4a5af4a8c06786370b624b563258dfaa5a736249518d80a5a3030c06780db01aa03746c08da719d2367414485d105b14b3e0a7810f0366066406780590c6e4aec3b786930d624af46d192cd9b4e192c9578da8a57b066406380590c7218ec95e52cb829e043c0d981b10332033c06380590c7218ec6c68daf01b64a8c6f192bb0ede1a4c35892bd8262070407692bca3e702f48f981c6a5934a8c6f180c3019e) (q (ReplayFast.packedGroup 6 0x16c42e482c51a7e355c27d84eb13a9198e331821686cf00cc1b38d5f0dea35721b3c0331a860a5410c8d59257e000c69d80791926066402c86390c6e18ec6e88d51095215745be8645063e34fc06d80bd0d061e6c38583d306cb0d941b3910e9ba3031c31c8637228e0f8c6a786c786d60eac6a542198066000c31b863b037206dc6a48d3b1a8608641178d411aba4a8c6a2831d0dea357c363859715d51b1e01981b71a8608646ae86f5000634ec0dc8d49045e35049518d45063a0d0c03c829b1a7e036c0cc80590d8e357c31c85f70bde18dc31d8259171e1b0c2a2879b228e1a0c6a8842101791b1e0db80331a8608646ae86f51abe000c69d81b91a9208bc6a092a31a8a0c7431c86370c761b1c2ae858d172235442e891471aae0ebc6a746f5819e18dc95746c78c7217dc2f786371abe15142ae91471aa1086601981b70372352469f835704310d0e06780c70c6e18ec0e581d104de351210cc059006606dc0dc8d49000634ec6a18d3f01b601e414d8199019e031c31c86370c7648b436086bd0e861e2c34486f5017a0d0c18e8d4504de00b41f18d510842105496240338332033c02c803304321b1c711829b046246e48f180d5240233a435e92b10f16362437a8dd0a3c708c414d819923c5488e31c86370842109496e51b98006358a711c2190462000c7118d6b23720862907c55d1bc5388e0678033043218dc11891cb1c460a5414e8d891b52476c16485b09c47000c7118d62a41709bc6c446c78066000c3638d62a40f06e46c646c7843208c436383550432472c8dc47838f421e0c2f151b98dce066402c9229019e031c31c863f0c6e18ec14a829d1bc6386c137826b256216c40168cf30b920b141f18e0b081e381c1f489949c4701640cc922724011b1e1aa82190066000c3638d6293230cec4c846c780f20a6c0cc80c3019e016494e86930ede1afc3639201045608bc96982d503a20c7470fc27104a508660198d84826f18e457b40338006066406780c700b218e431b863b01b600cc09b81b90432359c9118dd9240e0d2c3478ddf1c3e0b047118dc704de4ac4951802d19de064c6d583e302fe08cc6e984a911dd388e9118299017a1a0434287990f161aac348925a9c3f481c0cc80cf018e18dc31d826b1b8e0a648e0817b02fa05fc68c91b319dd1a3e06786370b62171c6ee458f84e246ca10cc0db000606642c782191aca4a8c6b482950462478a2c7c19901b60164079929d251e1a3c349817f0f321dbc33586bf0b1e19ee02c822f0cdf00d4037458f81b606642c78ced254608c4678829523c5163e118866e826f00cc00181371ad603cc947817b0dfd04de0cc867b0066036c06780c700b218dc31d829b23c608ac117813704d6163c079929d251e1a440bd817f0f161bd41a1831d19e249146d6458f800618dc06780c70c7609ac8fe8199018601640878d7d1ad20b640e885d10b8e35dc6bf841b0aba02f4927868524d2087209bc67b0332036c14d91e3045e17bc0198003019e18e42fb86370b1e043c6b292a31ad204dc16485b11afe49f42ae9147249e15142c68b548b1f066406d829b23c608bc06780590c7218dc03c80f3253a4a3c34986910ede1e2c09b86870dea0b2405e83430b620c740aa85991676163c59e467b825e000c0dd80330332033c02c8d671b924a7433d869119de1e2c37a92b11b8e0a5c6e8c31d068519ee0018d6700f200cc06d8199019e031c31b863b02fe070438086b1063a1dbc6e3867b04d609c4018808c8e0303cc03c867702b11b9e06780c70c6e18ec0e581d10dcd1bfe0978003037618e437f8e0b0e0237fc1db8e1109ea1372380c0031ad603cc03c812f0376036c0cc80c300b21c04099868f0f3219d43558dd10386139422283e5080a49ac6794dd18186031c0be817f1a3e33cc025840501491c06065863909ba13d4708847d0d3a380a37fc0cb075e0ed47018dff0d3b0da41cf46778c721a643cd86ad0b3f070c27284dc80670d5406d80030332016401981371ace4a7434787990cea19ac2cf8dab0ce700d4119806e8b3f036c02c859f00de00c49228cee8b3f000c6b3807906aa036c06180cf0456491416a8cef04e20ce60188676826f036c00181990186033c06386390c7e18dc09b8339021e08646b292a31ad20a548f1822b05ba35f42e885c71afe4b1c93e421981b6000c0cc80cf00b218dc11781cd23c619cc14e87431afe1b0410c433980b2066494e86930ede1afc34787990cd619d409b80db019e18dc19c859f23c601bc14e8005006a166410cc2190d3714742da459f81b6030c0678059045608bc16a82dd04e21a6c2cf829d0b32171c6fc92a31b851a6e03c80cf018e18dc31d81cb000a09bc678867782fe02322cfc07903321afc0678637043a14742da859f0b3337ec9518dc4867301640cc929d0d261dbc36386bf0d0e01e406d80c3019e18dc0e88295017a478c10e822b0a3a0b542da827104aa094c95d8599063a06e470d413781b6066406180cf00b20ce403c929d0d1e1a4c3cc876f0cd61a1c35f86c70cde08ac11792b105aa0b7494582711b5a370c0e882950b8e095405e821d0b323712019c3550006064c019833900f2000c0c9805903320ce494e868f0f3219ac349876f0d7e19bc117822b0d221e2c34d80f302f604dc0ad84a9019e4ac49458dbf1b5a) (ReplayFast.packedGroup 6 0x33b42c78252860719bc18184fb036e4a34945817d2506343a946c66f060613ec0db8033254e000c8fe922b1ada48b40cc8059017a1a0c3cd86c302aa23e4716817b250649b2945c3af1b394a0e0018033254e47f4916819900b248ac6b69210860718e426e8302a4db35146728d412366387e0e78e1ea4d701640994e2d82fe36246c081cf04e6094a181d22b245a000c01992a723fa066402c8d6d017a19bc0aa88f902a605ec341879b0d86195c19b80cb018e179c31c863f0c6e17e40dd8e2d02fa05fc93680f919ee04fc935830308e20e1c1f1802f081e072c8d9801104e20d8c1298dec860703e42f385fb060604b2936cd390c9634c2935c0c3018e18e431b83e1014a33f42548d0699ef014c02583ab19ed38b601992a724560cdc06386390c6e36a46c48da307560d0c6c8836b07c523e601980cf0196075c47c466f800600cc95391fd245a066402c922b1ada02f4342878b0d2219bc69dce2d1bf519be9158d3b24b6000c01992a723fa48b40cc80591ada02f4341879b0d860c74337825304e249aa337d22b000600cc95391fd245a066402c8d6d017a1a043cc866b019e032c0e5866f044149ae915800300664a9c8fe922d033201646b680bd0d021e6433583970186033c06585f70bde19bc16c82270ba214ea337c059045608d411d866f1b8549a60ea81d3221d496e01992a700064946087927d1afd493e2ae83d2a463192c7254e25800600cc9538d69033201647124e2d80664a9c0018d69033201643258df51c4b06dc711d29d1a89379e3258df49adb0a5c96b4d3b80664a9c06386390c6e0f841fc91d707ca34ec6a5c3ab1bcd34ee9158d3b0756192c7164d3b9c460a5c916800300664a9c8fe80591a7606dc6bd8e252462341a69dc297245a000c01992a723fa01646b68d4b19ca34ec918c037247135b60018033254e47f4916819900b20a5c05e86850f161a4494e8d6ca45b48ac1cb8033254e000c0cc84250846105c10c8d7f1bf619547338e5d23ae386c0db8d0d063a36a46af817f0e0148ae31b80cf0b62172401992c9075e3962914d2071b45485631b92de87970a5c18e800d001e057c1e58258a417451c72246e980664a9c6f1800323fa031c02c86390c6e00d40e7801104aa0d74347c55d0dd108669188e3f083a392a035ce15036e3522019c68f006601ac10c91b18dea3992019d1b1019e18dc03585b50a3a000c0cc80c700b218e431d92290066358c06d920b242a09bc01681cb07c6198c03e8d72a42b47f46b481d10cc5482e31c8637083e108c90a4033a45246c4067863700d616d428e85b10332016431c80790066482c90d8663083e108c96e521b81ba17246ce520b819e031c31b863b03960744905403381b601e491491b1019e18dc03585b50a3a16c40cc80590066073433184190dea172472c4033a43600ca914c033045e000c03592270b1218dc06785b124364b8a913c6f51af9486e03582190c6e033c2d885b50c7217dc2f7863b0dea17242a08dc309f639648a392a309d639246fc84a924030c745bc403380d600cc0da8dd0a3c7451c70151b180d600cc0da868f0536374637a8e188d1f1a3c035c033036a01ac1b3c367053a0a7c6e443679bbe0a6c70d406b86ce00cc0da82190006066406780c700b218dc31d806b1bbe35fc6d48e1b1cce46c403c80bd0d021e643358dd11bf609bc0ec867b1b8937460018d7f00f2066402c91b1017a1a0c3cd86c30d32030c06386390c6e0c740e8825304e246d40ae84a91c96451c1f18e3f06d60ce61d58e2c80d70d9c01981b50432000c31c863700d6376470a8d7b067237d418e8dd1084210948dcd21b1c89374619c8df503a2000c6bd80790332031c02c86390c6e02f4341879b0d8609642ae92e88673000c6bd80790332033c06580c700b218e431b863b04de00b40e581d907c636fc722822f0842198c28e8521074238da035c42706ce000c06386390c6e01ac0878d67067249f48a383e31ae237361b58d6d875635b219cc0030332033c06580c700b218dc31d826f25624a8c01681cb19ce359403b822f0cc6147429083a11ae101ae21383670332016403c80bd0d021e64335806b0672361433d92d28673109c1b3819900b201e405e806b0d021e6433a8033036a192c03c80cf018e18dc31d8de304d64ac4138833919e519163258de280d7109c1b3819900b201e405e86850f161af4341879b0e161a043cc8675006606d406386390c6e19148a383e107c60f946e8836b0852475c8dc8dcd00d633ec0bf926c9b9b01e46e68cef006e05fc047406b80f20164290922b00d60eac91c8cf6a3733654711c3ab1b21374601986370c7206d4213819900b201e405e86830f361c2c32291470c96382c1d78e028c8b01e421386390c6e18ec3258c9b1c0e12a41b2c55d16fa0f4c18fc31f0c8a0d921a1c6390c6e18ec1a18d8c992715745be4367806606d410c8003019e18e431b863b01b6035406e8d631b1a368c6d48ce91b3a4ac48eb8d890687365c18e855d09522df2019c2190066000c0cc80cf018e016431b863b1a76350c6ac807906864afc1b38d4504de00b40ec8d41045e324c6af829d1ba2198c06a92c09ba3032c28e85210742353a649c033000634ec10c8d59018e18e431b863b019e0d9c6a2826f005a0f8c6a884a91a8607646a0822f04d6)))) (q (q (ReplayFast.packedGroup 6 0x38da05dc0050066066406786390c6e03c40dc81b7017623e42cf8d0f0cb6451c90a868d063a19dc38083c28cef357c2108d508cb706dc0dc8005000600cc95391fd0332365433b865a9a1f4a9c6f5921519c523e647c82970532380c90a8e1a91f34a9c6f18deb242a35b22cfc0bb01e206dc0dc8005000600cc95391fd0332033c02c86390c6e02f4341879b0d321b0c32d9147242a1b142cf8159001603cc12c91ff1abd167e07880bb0d8a1a043cc86ab0372066431c831d0b3e3632362c6850f161a44712465b9a9e37ac70180f31a2902ee47c815701760f0e9118da8817700cc953800519c602ec0a9815502f6000c8fe80c3019601640be817f0786106c21092591a5233f47179245236636e41388035039e094c362878b0cb60044672c35d073d0f0e0bf80bb02a6055431b863b0d8e46d4686841507920f0c13882891cba2d9c12b8dc523ee1b143c5865a99c749bc2108dfa91f303c40dc8033254e055c47c8b7f9ada393a47cc0f1036e055c0aa817b000a000c01992a723fa066406180c700b218e431b80bd0d061a143cd878b0d321b0c385869103761ba48a388f91b52481c6cb83cb0aba0f3c12b83e5011609c40548ce891f305540bd81b7000600cc95391fd033201640be817f253a343c672924524d91ba60bd8d9502fa05fc6938cfb248a46cc70f8db68377000c01992a723fa066402c80bd0d0a1e2c3488e2281e300140018033254e47f40cc80590c7603c468d86e90376055c32a8299017a1a043cc86ab11f22dfc6f38da296ff23e401992a7000a03c400186e90376055c32a82991a3647f40cc86390c6e12a45bf91471b2e47046a84b7f800a000c01992a723fa06646ca91c11a9d23e60018033254e47f40028d1b0332016407886e90376055c32a8299017a1a0c3cd86c30c7218dc0bd815511f2338c71b48f982aa05ec0018033254e47f40028d1b0332016407886e90376055c32a8299017a1a143c586910d061e6c36186390c6e12a45bf91471b2e05f40bf8d2919fa491447c91b296ff054c0cc8d4f09aa49aa374c033000a346c95380f1000647f40cc80590c7218dc0da8151063a0a5c05e8b7f0d061e6c34c86c302ae056400582590dd238dc733914725b51ba600286e89a37033c31c863719ee4b3471b92e5241533de31b85b1242a172471b84191c652dfe0bd8033254e001407881b502a20a5c18e800323fa066402c86390c6e02f4341879b0d86055c5bf8e371cce338e6d1914702fa05fc7228d311a0e15748d9827104ad2dfe0a886e98952192c363c6390c6e46ba0abc0050066033c96492151c75054631c86371c0638548a384a91c0d03c693784a91be900160788005245600cc95386390c6e18ec0a8815716fa1b1c0dc8de31c3635042ae8e068d8f18e40a886370c76055c5be8dcd245a48ac1cb800300664a9c8fe819900b217dc2f781bb1a36195405e85970b1a35745bd8b7f1a4614ec07985d1075e355a0abc1511b9a00140cc81570d8e06e490387011a911b1e6e6922d2456000c01992a723fa066402c86c71c5a02f2363c15719c603cc36341579b9a48ac0a986e9037238b467b415182a23734002922d2456000c01992a723fa066402c81571aba02f48db8d1b8c7218dc0dd8d1b0ca935766e68005000600cc95391fd0332030c34086830f321e6c355869902b603cc6a48d3f037235640e184e509d6355c22585d11ab9055e0a88dcd000a48b4915800300664a9c8fe819900b2055c67180bd1c5a46de0dc8e4f9bc60a6470d4e2d80664a9c00180c70c7218dc0dd8655053237d42548ded07c60dac6a54ce3800a066431c86810f321aac671859f240d338e342878b0d221a043cc86ab1b9a001400181990c7606ec6718de7a3f20702363cdcd018e18e431b8d590952354436383e29b9b0014916922b000600cc95391fd0332016409781b500d6378c70d8299017a1a0c3cd870b1a8248747034d41800a031c31c863707c634ee1d5836b1bfd05460aa81511a471ba40dc922b0dd219540da8033254e18e431b8cf71a370a646a28df508fe167461a4cf78dd206d4019817b000a48b400192a723fa066402c80bd0d021a143cc878b0cd61a44671817f0ce649ac23f8d07248a36fc676c233236d19ce02c8ce5248a19cc6a04ce3833201649148d3f08fe04ca374c17b000a48b4915800300664a9c8fe819900b2378c70d8d8d053205f40bf80bd1a3e33cc341924523661e6c6d782710cae1b0c3744005800a03c247cc271000600cc95391fd04a6095c0e78dc50aba4b3a337cde71bf50c0e11a87b681e348ac00180c70c7218dc92d8dcd07c500160018033254e47f4916819900b248ac6b680bd0d0a1e2c3488d3b000a19bc0018033254e47f4916819900b248ac6b680bd0d061e6c34c831d02b203cc1d883af1c9e355c09f80f11a5900160018033254e47f4916819900b248ac6b680bd0d061e6c36186990186031c0bd8005060634442c7831d0756057c00580f104a6348c138804f0145163e6c4817d1a350c0e002817b0cde000c01992a723fa48b40cc8059245635b405e86830f361b0c34c80c3018e0c0c18e88f902be38b40058cf704a609c405183af1a050c0e3378033254e49ea002c17b000600cc95391fd245a066402c922b1ada02f4341879b0d86055447c8e2d0606001401a8ce31b5a) (ReplayFast.packedGroup 6 0xf1615092b0800b003472280051c2a054e00191c4800b00140068e67084201e402c81a5053e02f4341879b0d86054c9538c9d1be9054e002800d1cce108403c81a500b20a7c05e86830f361b0c6ec81531bea157418e81d104b1054e00680051cce108403c81a500b20a7c0a980bc8673156c887415381061a0c3cd86570d021e6433a800d00f2016431b863b05424ac4135826f1a0e09c40e580310cb602341e281530021003600285c5001a0ce404286390c6e0f8c1b582a50dfe054219cc0850c7218dc1f1836b228e0ce2006c5c50006003406d80dd0ce63672006c005259a01e40d3800d0dd219dc14c8059017a1a043cc86ab0b8a000c33987010c6e18e48a380030c7613341d78e03069e0d540e38d948ce7021431c86370ce51c06001863b06a6382a374c0050b8a192c374434386d60d0a374c6370c72451c71f808500060ebc72e867381d60c0e18183e2801b19cc2e280850c7218dc00686e905560f8c69d81508dff0eac6ff46e9801a171404286390c6e18ec137802d07c51b1631b858d0b2248d40aa896a8cef195470d400d8b8a021431c863707c60dac0064673800a18dc31c85c5228e02141f1836b0673192c19c8e3e8cc3007c068465b806202422e2c4a90b8a196c1528e068cb712a400292308b8b001425480030c7648c432d458f810a4b9a002c2a70b1e001431b85b10b8a39922c7c2a7000a394c31b85b5000a0ebc71b85291cc900362548d4b24dd001615384a9000618dc00285b10b8a392431c86370019001600186390c7e18dc2c780050952381c00191d28cb70d4c70340058952000c31c8637000a16c432d800d810a0f8c010800c8cb718dc2d885c51c91001600186390c7e18dc002858f810a0f841f1802106d60f46068834381c6104a002c005052e12a40d3807900b218dc72080dd083202f4342878b0d7a16d428e83af1c5e48546e981d1043902ee042802107c5003631c8637010a02ec1f040058952069c03c800d00660014937400d8c6e18ec6f68083250a09bc0e581d900190c0e01080d08527038c06840bb887e0342019c63b010618dc156826f005a18e41f1400d80b218dc7208dd31b72037420c829b045e16d428e8662800b108c1cb84a900f2016431c8637000a10a40068ded1b1202ec04283e101b600c41f29239052600cc2d8400d8bee17bc31b8083250a0ab42d885b50b8a1502002c4a90c7218fc31b863b000a02141f083e3005a0dac2098087075e02ec156826e800b0ebc72040038c6e033c001800501aa03740068ce71aee475c427925a837718dc2d892150b9238ca0abce6708fe357a05dcdf519e237c425491d71bd900ce2e48df0801b001406e80d501b600cc95386390c6e36246748d9d23ae365c0068da90aba02ec19b9229095201b44ec823b1b4d02ee00280db01aa33a406e8d9d23ae365c01992a71b1200346d4855d0c7218dc31d8d8d01760c741b08b7d1b220f142028b668177001406d80d519d203746ce91d71b2e00cc9538d89001a36a42ae80b1000647f40658d8d06860c746d181b71a7e03cc05d83031b0102ee02c8035039e198412c400d800a036c0678637243616c2002c0330006033c31c8637000a00346b89147242a496a006c0bb000a000c01992a723fa066406780590c7218dc31d800d037206dc47c81570376196c8a383d10b1e1a643cd8683017a19dc346831d16fa1c042cd8da88b1f056c0ae80f3063a35221e8c0cf006600140dc88f900064a9c8fe819900b2338c36280bc8377055c00681b7037202ec002800300664a9c8fe819900b218e431b81bb07a2163c8a386770d1a03cc18e920902bd163e71f8d950432106c0bf925887a305ec0dd8157019e00cc002800d037223e40db80bb00064a9c8fe81990186016431c8637017a1a0c3cd86990d861c2c69183d1228e163c079815f063a1bfc6c6458f9a9235441e5924e87a3380c18e86e88377055c0678033000a00340dc88f9036e4a9c67181ba801b02ec002800300664a9c8fe8199019e18ec0ab800d11f206d432a82991b12351490b83d102b61a643cd86ad1bcd0f4601992a7001a055c067800511f2195414c8d8924de346c05d800323fa030c063805902f6163c0bf8cf1248a012c6d680a5006a08cc1f2806f0cd61e64384859d07a100360ab8033000a346c05d8003254e47f40cc80590c7218dc05e86830f361a643858d1f036a1954339815b001a03cc6a78d45228e493c6a846738c6e18e46a091471a62000c01992a723fa066402c80bd0d061e6c38580bb0ce6365c6ab924e8ce718dc31c914702f6000c01992a723fa066402c80bd0d061e6c38586810f3219ac05d817f0ce6355c9278cfd248a33b46dc4d57819633926a0c17b000a000c01992a723fa06646ca8d4f02fe33ec9228ced1b6d34c60bd800300664a9c8fe81991b1235140bf8cf1248a33b46d64d1f8d061e6c38586c30d3247f40cc86390c6e347c0ae815b001a345418e8e031c36451c9278e069a3f066406180c70c7218dc0bd8d151a4634c47018d8d228e05f40bf8e071a3e33cc2ae804b07a20f940524d318c7218dc31d831d0dd22df48a38d278c964b6a691cda91c3646d418e827102be002c1294d158cde378a687c64b1c89327618e855d095212ac12c8c9d0c8e49a22cfcd59095235421e1ce6709521b1a078ce3f0c96)) (q (ReplayFast.packedGroup 6 0xc02c91d5001e0a4c05e86810f321c6c72485c70b6e03d42c78589000a043c1e391351cca13ac971458f81b603746ce431f800a000c31c863b063e4a9c6b483d1810247bc0bc80fb171e0f2e071819680db001400186390c6e18ec6b58de3010201b218fc2a7000618dc37f85b50b62019c2948d231bf101b69108178801f06a40d68d590d7235ea002c1530b1e000c002800f01aa03741e8831f01b6034c31c8637079633cc33b807f23ae381c2ae88c101a201b44ec82bd057631ac5d983590df21bec3bf85c08c8b372433b86390bee17bc31b85451c06148463343cb800a0f2c2c7c00f01aa036c5b3431f8c7217dc2f786370c76382c72e8709063a2df42ae85971c822dec8a3831f0a890f4607a800f01ba03540028e0b0e120f2e18e836480db01b400743658c7218ec5714137a5c204da12bc6390c6e46e20eac31d15c506ee31c863718d6165c634400f800a000c31c8637001e019495382a303aa095c1b281bb079619dc210831f01d603442cd88c487974b34346436584ae0a8c1cb841d063e19cc07a8218863f0f447204257882e106c20a86c704b20f4471741d5801e0a8c001831f001e0a8c001863b06a6075412b800f05464a9c0328005000606ec1e586e90b1e0d921e5ce0b0cee03ac33983cb01a1163e31c863b10cd0d963228dfa83ab003c15180030c760d4c12b800f05464a9c0028079000601640ea8b7f017a1a0c3cd870b109e0d94355858e86cb01e402c800f254e0a8c12b81d516fe02f40328005000618e431d836510cf0c74433864b01a203ac72e484f9bc6382c33b86730c92381a12bc00f0546000c12b831f834a338a12bc00f0546000c31d8353001e000c1d7831f04ae1ba48ea8e1487970f2c70346e9a54e1a3600280030c72138c31c86370c7638dc6fa8e67228e0c746498e44863f01e402c800f05460ebc47c80bd0d061e6c38592a7000a18e431b863b0dd21a3464d8de30cee380c8a3831f1c0d1ba612b800e8b1f001403c8e671bea163c3248e448d1b13243258ce88cc70fa4443464986c6493a28fc6390c762de42688b72863f157468d831f16f90d9632586e8834f06940d38e1484a310a427584fb04a10d066c682971b11094631c86370c762de462c82510682378a007c003238a003a129d205017903c614a91bc801f001400186390c6e003c0788e0b01d60d9407a868d04a6478a1b2c0f1000618e41b284e31c290d9600780f11c1603ac64d800500f2000c02c86390c6e18ec0d380f506ce19dc05e86830f361c2c1298e0300ce451c70383cb01a20a841b28de2879718e431b8083241e2312129c6771b9218e42fb85ef0c6e18ec1cb85210a8a22e445e8c6716f603442c682a118d2378c15c824f148103d631b82a7109d03c6007800301ea475431c863704a64b3473384250842482c07842538c7218dc37f82a70b62451c2e48e53083e390207ac6ab01e90576164826a81eb003c6878ced034a01e402c800f1a1e0d9c05e80050c7218dc31d80f5072e451c0ae8253063a349c5be425380ce000c3258e531bea03ac672415d834a01e402c80bd0d061e6c38586c30d32001431c863b1cba1ba436380eb063a07441e583cd10ce057412983e5011605ec13880a91a1903d600280030c7217dc2f786370c76151407880f50a4222e46338b7b063a192c2c68df50cc631a207ac6830f361a640d2800500f218e431d8e67193e1ba418e815f16f6192407b80f50a3e443a687c2a703a9342e37e8d038f361c2a007c6ab001d339604182a101a10e8604283e0801f001403c80590c7218dc1d78293001e385470181a700ce451c70383a106ce19dc05e86830f361c2c6728d1a874318dc15385b10b8e3862149c6390c6e106420a91b8801f0ebc149836701e233b431b8639228e01e40d28059017a1a0c3cd870b000a003c6818d0f19d1003e0338079034a016405e86850f161af41ae800f0742147410e4d038d061e6c385800500f2340c37446638542348a149c0030c7218dc37f82a70b6216d403391470b8e147469186631bba069400280790006016431c863b053602f4341879b0e1639246fc83cd07d20c7468588670525198e3318ddc9a4718dc31d808304d6347e16580d08cc7003c0d2807900b20a6c05e86630d0608bc3cd8e491b861a6436183cb254637e268dd24f079a378c1f483c519e5343e9278d0e9a07192c7228df5079a0f141f48d0699db37643258dde99d310a427d80050c7218ec7338da90dd213ac90045c599e60f146f140058c7217140024ce38c76066c1a98d8c993b18e431b91d0972316dc2c88b90992f2e442c88b92972318ec91a8b90992315745754b8f80ca0a8c0684b679b120f1467447099a060f146f847019bf60f1468646ff8bee17bc31b86fe82b31a64361870b02b10f4604286390c6e0f8c1b5802107c218fc151867307a10966158921484af0a8c31b92150b62171c71d41d58c6e16c42e485c71cb1056618e8297034a01e431b863b09560f2c2ae83cf04b221c412b83e50016073c0ea81d304e2191c0ac817b0116443c6488c97009a02aa37fc2a70b6216d42e385408dd31a043cc866b1bf6020c9428ddf0cf61662355c6390b8b000c271400d81e604e2002c00d000a163e31b86390b1d0016006800501b6368a2adcdd91cce17dc2f786370c7638dc2a28521171d) (q (ReplayFast.packedGroup 6 0x18fc10c425380f2066406180cb000632ec6f88d891b8e010c20a80df00ba198c129415d8c7e103c0c9815d1be236242c78cf0843304bc34e840a82bb0c74097413989f6000c31c863b224e335c6678caf09d62de2097c6390c6e18ec5758ae3078e2b72035c07900da066491786ff04320d9c09c8e071b9219dc70186e706c614840358d4901e604bc2ae8de30b8a4a8c6d7803b0022195c3cd86830dfa02f491280d7245104be2f78dc90dfe19dc70185210bee151431b8b5280d7372437f86771c0614842f785f70a8a18e4097806b1b1a12a4322855d1bc617141e2817f0326255209cc5ef00da1bfc2fb8545019e031c31b863b02ba04e437f85ef0bee151412b83e3078a064c0018365196e0f446ee43658ab60d941e8925e8ab718e431d8ae91672055449243658006331c6518caf0a4205fc49242578bde17dc2a2800319be0f4473541398bde01b437f85f70a8a033c06386370c7604e40aece4b24aa2ba45a9831d067616346f68afd02ba2d5209cc06d0dfe0d9c0cc825706ca0f1409c83e38c6e18ec2ad831d19210f860018cbb063a0f8a09cc5ef0bee151410c80790c76357c72e8e3f1b524acc07980df15d20e6c09c43658bde17dc2a28219245e18fc207819306ca0f846eb8cef1b0a163e1f4817f12310f8631f840f104e1c6a1b2c63b1cba34341b283e9063a2b7212bc06d0dfe0d9c10c922f00f206dc34783e11a2a4a8c1ad8137095236fc7298da3078a095c683436580f2397438085991b52095e1f480d9007648e2036c06d010618ec31b82a104de007c00182570e1232b212bc63b00da18dc04182a104de000c12b8cbf052720c470c425780f219cc31d806d0c6e020c150826f003e00641358271078a4a8c12381a50dd20e5c8ea86ab0526163c418836504ae392a1b2c63f0ba6103c1b2884f8e3621062cb92569063039c00f80190c8d163e07383c38bee17bc2c743658c72397438083c306c90a4e0018ccb0006337c2108cb700ba0a4a38dc6390c6e1c6c59c48278c6e14847198cfb07d2165c588471b96a60f1c58746e98c7601b431b8083054209bc00f92a3078a09ac138867300f20694374870981ce0342374c219245e000c66586ab05251b1e31d89150676245a355c0eb01a11a3e0018cdf0d1b192c66b467380da18ec31b8083054209bc00f8d230b610d961f48b088527000c65b8ccf1966328c14d803b07d203640ead237012101b60ea925105260d940368e070cee15743394681800632fc1cb80670c7218dc0a88073008a010c9198d1112ad19ce1cb86390c6e2cec27181508cc708ac039406d8c7201b418e86390c6e18ec5718aeb095215748dd4365852607542f785f70c6e15141b28e071b92380c33b85210aba2d4a1b2c5ef03aa17dc2a2829324a218ec18e83651c96495457443658526075492891d506c9191e121807287c7000c31b863b1922337a1b2c31d06ca12a41f18e6685270754149458f80e6090c29e455b9bf6326431c85f70bde18dc31d8deb0a8a1aac5748b3916a60c6e18d84ab0c8e0ce20eac0030c7e0a9c07a81d5021e35cc6568d7700c2039c068807f0ab61a020eac58f0dfe019c1cb91d501ea0a9c31c863f03aa039c068807f081e19cc70381511c16198c67946738c760c7441341d5800618e431d8cbf224e07522c7c0f5054e000c31c863f0c6e32ec6f6806101ce034403f88531082156e20783c7106101b6725864b00d90f8618e83e10aba192c2ad43e18bde17dc2a28e6709520f841e884fb1cba18e431d831d0c962de42758da887c715742ad43e18c9639aa1e8c2430ba215421e5ce4101be365a1a1ce0b01be363218fc003195e037c66742938c72138c68a41ab83560a5c14a8dc88357163c6f14157848638620a9c1ab0b59000e0a9800280db138c722400f8d8e357a002c52b1af9000e002810f000618e431b863b0526003c6b58677010205e4015868f001e01b41508de2801f0a4c00186390c7e18dc00792a705460c7c3398709085202141f083e306862e3a007c15705260d9c001863907960c7c27182a1000a003c1e882570c7218ec040800302f203b435c8005021e016403e84210aba351409886930ede1a1c05e80db1b110f46002800f0c7218ec040800302f203b435c80591bf6399c374807b259a1a4c3b786870e3602f21e5c005000635fc8ea83ca82af18e400184e30526001400186390c6e055c04283e3005646641e8415785260e5c1b38005021e000c10c868d063e0a84337807b1a4e18e431d8081000605e407686b9000a003c6af815702721c6e06d8da8863f18e431d831e8e1300149284673800a043c0018d771afe19cc93e42578c96095a374c0590262357a363c55d1a891aae6fd85211b8d1a3600283d19afe0f2e3258d7a8527001400186390c760a9c1e880f5054e001400186390c760f2c14980f5000a1a041d7868d0c6e0a9c2d880050006019412c8b8f22ba35c416882cb02e91a3631b82a70b620a4c00186ff00ce457409b46818c7218fc040807f010a339c20786631ae5163e14d8dc685270a9c00280030c7218ec14983d1863e35aa149c0f5054e001400186390c760a4c1e5cd77063f02048f78179003a03ec1e580d08527001400186390c760ebc149825907a235c2149c6370c7203d42c786ff228e0ebc15385b10b8e0c7c14b807b000a) (ReplayFast.packedGroup 6 0x1435c85ef00da094c121862f02a608f41ad822b06ce04bc07681390292392435c814f021e179c2fc800f026e0d0421d831d032e101423a84a28273053c08780fb233206cc3378e6b0aba3922076c5f70bde01b4121853d047a08ac073814f021e1ae409c814901da05660ac8e4a81db039c09c86b904b2053c08780810c7218ec007813703520d0418e819701420b6c0678179089603b427a831b02610c760d486b904b247bc93981b306371a4c3b7866f0d7e46f209cc63f243e03ec1489199019e0b6a097c367000a053c35c810f0c7e04bc148921f027249d46cb8db91aa234a41ab80ef23f5094e002806d04a6467a158c06100e5095e07d802e84a7011404086390c76468a0acc58d04ad04de18d81368273003c0d48df90aba34e40ac80ef04b201f400781392405054e002806d054e03d4129822b047a090c0a982c505d204be1ad8005029e043c31d81ab025e365c1588dec825f04dc35c8259029e043c31f807d07920f1c6fc831d035204bc207921f068246f43608743063d0d060d48d851a3236ac954835723f50c7e3448695017a04c40778d1301be34b218ec63b1a7e0ac61ab8adb049e27fa0a9c63702a5094e07a82a7000a053c08780810c7e18dc31d8253078a09bc207802923321bd41ad813706363922129c2a7000a01b407380610c7e0ac41ad825305a90c6e1e3812f825e2bc2158c00500da0a5e023913084b3016c02e8d428017017431b800b0d360872036c14f021e020400186370c7632dc6658caf0536067c0358cdf0aba32ec150826f005246640d9868c80d701f402e80030c6e18ec15380f5199e0c7c20a80bd0d0a1e2c35e806b043a072c0e8826f197501ae15380030c6e14742d685c719b5001603592a700da4944158800524ed094e8f8829084a300b41c942498006336c15192c2834f075c1064139882a108472e406d80d6019400185f70bde0a8c0d3806d197e08e4124806d1c0e01ac9538de3034e19dc2ae8003197e039c11c8d8d00ca47c4129406d834e01ac1518065000617dc2f78139199608e40368249852e09442e8853b04460064891406d8272000c665806b034e01b20acd1d91b5104e603592a723fa04e40d381590472019412c829701ce08e415182490ba2094214bc0e700e6006c1cf424980ca17dc2f7853b0492088a12cc06b254e47f409c81a702b201b631f82510ba6039c11c82a300ca089c036801902690946073823905460d6c16e4159834a4a9c5bf82a300ca000c31c86370c76337c65d84210aba0c744388b7d10da05643cd86830dfa02f418f86ab036e32a41288cc704b2000c9538cbb063a157431b863b17262e442978cda84a31084001836304a209662e88cda84a318ec31b886d000618e45c98591073a11f489484f519a5069e03582a30c6e16c42e3815d02bf039c11c8065049204d20aec00319b504e603592a723fa019400186390c6e069c09c8cbf1c0e378c6c68e150472039c20f84a902ba19dc5bf855d117e1a0470186490e161e6c34180bd01ae47c4679415d9c2a107c0018cbf1b1a4a9c07a82591c160d0c701825109d6017c05e86870ede1d0426c847f08f235240a08e10827301ac95381391c8a37b418e92311c8a365c31c863b01ea13ec72084eb16f213545ba413980d64a9c09c835b02be368c6fa831d06ae05720afd2d5063a192c0ae83571b5104e60d3806b05464a9c8fe85e70c7217bc31d80f50272039c12c831b06ca0a5c11c835b05aa0b7413885c70c5e0d040af80df1b12368c18e84a917022d7c18889a8868318e431d8d9d1ca637c4254831d06ae2d7a0afc0bd0d061e6c36186991cca12a46fc831d2536002c0af4297852e0d046fa8df1095209421b2c2a3083a33da18dc4fb0c76017c6f58e371c66365418e84eb10d104e60018cbb063a04e2149c083221904be19d812e84af21045aa42198956443a0aec6390c6e18ec5af8b61095205462ae8e6680db1524039406b8c6e18ec03680c7019e030c0cc806b1ad635cc6b3807d00ba0a6c91392511afe4a8c1e2826b04de10846b28ce704e2006401d815103aa035c6b14151800632b41f283e91aee448c162844680d701b406780c7000618dc31d815d197e01ac6f1829304dd01ae0ae82190cee01b47038003197e01ac1cb80c3019615740a8920704ae010c3238e1884af18dc679819302fe249a129ce0b1c0e18fc31b8cf3081e064c1f4817f1279054631c863702a22cea124c01900e508660ae8dd100d9057603680cf018e000c31b863b02ba0d9c10c8ccb049237b413788311c9109266e9805d1c9601e40cc85f70bde18dc31d831d03a22bac2cd858d0b2e2bb4574821d0a7a1b042e88743079645ca10cc15d06ce01ac03680cf018e17dc2f786370c76086495183c504de064c016825300f2000c31c8637196e337c6578cb319460174210803b02fe035c4939239078e247a10cc06d0bde057403580c3019617dc1f0824900860862124c6370c76064c12b831d06361574124835b16c10c6e31d8da91a1a05fc48a42578c7218dc31d8dfb193233c46c4817f123e245418d892684a720c429e9120843301cc121853d0745057603686f51c9201b431b80cf0b6203d4063863f0c7605741e2826b081e0b240c98137025e0554363415d80da033c31b85b50a3a03d403581ab02ba094c18e80f50196))))) (q (q (q (ReplayFast.packedGroup 6 0x1af407846d585c60c82099c3ed011d004609991410021172e2e586428da318cc25646cd86d244e2363c36907191b1630786428d870acc2d94131837204c233ec67d01191b060da813a8d7f101c053465d8cba156a35ec6bf0aea0c4a35ac2b306a11ac689d85188d5303c48f284c08d4f0acc1a446a18c62136234ed1eb09811a6e1b4838e8d33039420280a68d2f0da41c8436f86de0db4301428f851e190a34ac06f23c21302349d23b0c991a4631e84ee8d1f0fbc346c62d0a5d01ae00d806a83ab01dc0ea4689823e44b2125c4c904951a1e31d914c8d0b019c355465b80ee196a001c003224d1a0e1dc914280df016403745198c12146210ac05d0429024603b809084ab01ec12a408d80ee02321e7c07d079d0e7602f839c843b017410e421780ba085a10dc05d043504ce02d8132879b01f41e6408f80ee023a17fc60d05fd11a6305846888db182c236446b8c1611aa233c60b08cd0f4e03e83d288cb182c232451b8c12146a28ac6090a29145e30485168d031e4c3c246778f261d7a33ac7930e5d19ce3c987528cdf1e8436646638f421a8232fc78b0dc5197637d86f88caf1bec37946498df61b72323c6fb0da9191637d86a88c7b1d343a546338e9a1cf2318c74d0e6518be3a687268c5b1d3438b45e78e9a1c1a2f1c74d0d4d17163bd87688b6b1dec3b0459f8ef61c522cdc77b0e0916663bd8754898b1eb4262458f8f5a1d8a2bcc7ad0eb515de3a187708aeb1dbc37245738ede1ac2261c79b098515c63cd86b48ab71ea431e452f8f4e18f228fc7a50c7913663c485e2898f1e1c2f144c58f02178a008c65f0021130e32b8010825f036c02c812e81e3017407844c181e6016c8f4413580ca04d225fc08322b112ae307863288ef03a422540ab80fe02aa053c07f014d0c1e309830688eb0194880422180ca08821efc08507bd11ce31b857284530194114422580ca0892111c0650445089e032822684df020c13742678106099a134c08304d109ae041826a88e3020c885426d810609b2198c63b06611056308847287c718e426043e18c6e15da1e5c63909850f2631c84c4878b18e425f413b80c604ea052c07f0149028e03f80a2815301fc05443c38c2211da1d2c61108e10e8e3088474873f18dc2ba43938c6e15e21b3c6370ae10c1630983048613184c18443658c1e18ba199c63b06650cbe31d832e8687020487d4173810205ca0b8c08102e105de0408176868318e4263431f80ce0e8a005c3c100150c7600192628637188c31642598c2644fa129c3712271092603290f68377000c66941ab8006333a0bcc003199505d60018cc682b7000c6614159800632ea0abc003196d05460018cb28273000c65f413185660342097d2a100dd043e287802e81eb15f432140ed8ef61b4205ed19d038101ce2c2840a80d700b4108400f80ce0e92005c00525720014152807d0c6e18ec1a991ab235a0d2c0638199036a06e403592a3078a476c007819304e20b2400c85b10caa01cc1e1800b0272043a005c005235646b4152863b06a618dc1a5806b23b60b242d880c7001e006403e8199036a06e495183c504e201cc1e18655001604c2039c00301da32a2005c005054a18ec1a98637069601ac8ed82c90b621954063800f00320b041e281b9235a46ac001912700160f0c427406b8c7218dc0358b3b00d6043c00282a50c760d4c0da82590372066400185e70bde18dc893859f095237646fa8295253a2bac34981550ede249c35f8191023646f40a18a6f0c620c3c5ad406b800a0a9431d835303720664063834b235a46ac31b806b01ea010c09780bd24a216c41678072825f0014152863b06a6031c0cc806b069617dc2f78637025e0014152863b06a6031c0cc806b01ea04de021919e817b12a48d880bc81eb0014152863b06a603d4913925081eb00140c982a50c760d4c063819900d60d2c2fb85ef0c6e054407a812f859e090c2d8813681eb00140c98151054a18ec1a980c7033201ac0dc834b235618e431b812f0aba197407a85b109f60b240ab892d049e23ea0abc15702b104be0978d8882b3368c0bf8d0682af18e428f824f147e054e2688a3282a30014152863b06a606e431f83c70952368c05e8d0701ea05fc2078918827318e431b813902a218dc0aa86c512e1054631b863b192d04e60dd859118cd04de29e8655026316340dd412f8c72371c678817f11de08b46fc912f1b5903b60018cad195e449c6598ca301e600ec0bf80d7011a056c33a87990d2d01ae0018cb719760a542ae806b19bd00fe8788bac801718fc891840e800b00140a7800b025e08ac01f823901d904be00592a700ca00140a7863f06b605d408787b7026a0a44076801901c601ca076c00b254e000c6658cbb0492157466f40bd82a237d2036c02b002e0e42007c6370c764a42005c0050006003c65f8e0702ae000c65f8d8d0bde02042f386390c6e18ec00583c5054209bc014919902ee06cc0cb8e1506b6050c708863109f243bc2748b48801701f46c6814f192a06746e486b904b2043c0d58de30aba19dc15380f51c160d0c20a80bd0d0a1e2c34886bd001604c2007c005029e17bc08780810c7217dc31b863b00da039c0a9825304860d6c29e800f05d20f14150826f058a00a48cc81770366065c076814309f2112a076c63f081e04dc0ac400f8bce) (ReplayFast.packedGroup 6 0x372628f85990a29371e0f78d069b8b17142b04dc38dfa0e7a6dfd23b0c9d36e628f86670b7936de28285169b5f080c1484dad8992492a6c4c07f010236166c28d889b57114426691149b0b36147d381811e9136266c48fd69b53112c2074da7899a12ba6d1cff3203205fc7be4d9d80fe02040c94d9788a2365657687a29b231eb42324d8d86fa44f26c4cfa503063cca6c2c17d02fe3c826c0c2a903be088a6bec2a303ae08d41114d7b809e029a4d9c9c3070226ca6bbc5d70bba1202190c24f064107960f281e70c05342e87a848f09961cdc3a384f0889313841e9c0c308910e7620e8363073a342c1e94d6d845e07340fb4d65823e0c226b1c0e30502029a6afc1b1065a05c26aec61d0c9d3566150827f03b2099a3d5c7ab0f19355e1c1913c9aa3141428c4d4f9a7e034404083349a97199c3ca4d498e461d9a1e6c4a90799350e2ae83ce9a8349940464d3f81060aac0684d3b8afa11ca69cc107069934c602a802e9a5b073c13992949a5303142d84101835e040409d4d2783620cb456e4d238ac2347e19b8247065d346e31987b50e7617142c6855f1a33175c32642df81c6029a16bc2df018a0b5a68ac4a10c69344e35584fe9a2313448c64d0f9af21ec2683c5030a2d33be227848708cd338e2bc874e8f63113c3d84c93889e121c268918308cd3246268823711f313c4471c63d0f691ec6243823708ce1c8c3d848e1894213e2468c11b0609232e2fa88ab82460c1244fc0fb02e122362c6864e872b23441ca863d0c6218bc67188e3090a22ac465849f111a227a455cce30942238a446c8ab09a2113c8a8888d09dd234646888df8c1214ba446c4850c3e0e9c24048198b8a2e023fec2ab06a11f1e22a83a48f1715ec32143f186e2003a1cac3f1072a1ff22fcc4ff09f21aac1ad43f191a2338c471860f00fa01dc2fc86430b0a160c2bf888d11c2237c1c083f0872b0e5446886090f16227c1c18c908f1701dc03d83a50c0223e439d80ed0f8e1e2c13d45f9872a17e440c83a50706227a367c3a50be645c21cac39511a21b3c3fe858506fa338c471860f0c86206631b88df0a0a1ea4389c5150ce61d9a367c713072a1b3c40c889e99231eb4677481986fa206424488aa90331c4c08587b98c161e263d6846c8d9f014c1be810b0f7201d41c388d10d9e206408b802f05da1f1c36587890b1e18dc64847c780ee01ec13d81eb22891e2667188e30c1e1b2c2c78c928d9f01dc03d81f304f61b3c8af867305fe177c28c43f1885e0fc21cac713111a0e541be8ce311c6183c03e807707ea1c4438c858f0c8a191c46887a911be18dc3c4810b00f201dc03d818904f61f1c0f98d069a1b014c1c74d07825220621cad14f0e250e2e1c5801b072933ee1fd844299ef10cc679c51f19db199c2e043f187e22df43d44ce781ca029a45dc04f071b0ffc1b5838c8e27339c44f8ce311c6183c03c807d19da1e1445d86390e26190a3d6c62f0a5d1c4e673889f00fa182c03b87ad111a0dfc38983f48f5b28d43d64ced99ce227c6768cf30e711c4e3898cf38e4633be8a888aa99db0e0c4684ce98b3e0fca673c4150be6338c8b888e299c7199424888aa99bf167c1fa4cdb899a13c266bc455082919963328cd38f1e4602667c2eb0669332e39087510a2a17742324cc789aa12d2661c44f0e42119265fc455074532ee19d8324996f18e43214cb38c6e190a657c2eb060d32b6050819699530bac1824ca3a322163c2b14c9f8e4611b264dd10504f5326628f8c978b8a159264ac58f0d95324e3d6864299231ea446f4c698c26190a5d6c26106692e4e24284f69723119c31787970c512e062c6856296ff0f641e24b7d8b1e1c425bdc72109a22de63a384ee96eb05ac1f14b73899a12c247cc07900fa113422a88f896cf11445afc73915db1c8c2334aeb892a460256ec2ab069d26a6322855a824f049c1d14971885213ba496c49508ce042c0cb491788aa0f1248ac2b91a3d23ee2f2864291f312cc45d48c582520c1a45fc11d082922f608681889173191c13d488780fa01dc21783f290e30984239486d8c6612ca434d19105c649841934867a32618a2427c261065d2106130883185d60cba413c2e3064d1ede0ec82688f5b15f446f88d10f5301f403d87928f4f04a418447a58f221d9a3d0c43107e51e6e03c80770f3306fc0c347938a0a15923c5c1f310311e263fe87878afe190a3c2c45109651ba60e086e901191e0602780a48ef70e8492e91d08ee3184c107476f8a120d9a3b4cf9d0a423e3a3b1c1af020205c23b0c58508211d7e25c83428eb70b5416d85c704891d5615286f905b11d4e04686e903851cbe07380490e5d1d36105820d05da0c123a5c17123da04241e2410f8a22043a298c5310a6a180a3a1c2a505b50dd61ba83730c051d0611681cd04291cf68f291ce81e308c407846bf851a1afa399c2c105611cbe12182b083bb077417f47278afa0f8238dc2a506a11c5e29485c722551c562ba86b68e1703ac2e884468e13173c32147078a061462382c5d108950d260dc83488e03018c0da80d08dff0d1c06846ab854a06e435546fd8b6616c437dc50907c11be62c0864281f303e409d46f58a3a0c7a379c1c3011e1ba692986ac8dcf0dbc1c846e5806205fc09743218cd20c8210dc4c123ca086a371c57b07c11b7693381c28d7b)) (q (ReplayFast.packedGroup 6 0x1f403b92230b9a038c7cd52239012183446187a91e6e4874911807700fa17347cd5225855a0342911c81f1fd30f9405380190fbf0a8413447cf8fbe07cc3e74f379012230c306881f0f520f9403c807700f60f7c1d0802d00360dac1bc837109763cdc7988fe71fd2339c1d38feca443141c64c4f3780f201dc25f826d04d2031415582ad014e0cc47a08f371e5e17d490fc5210a8a0e5290ec60d103e1ea41f285868f53160c3d488d6a413207c03e8077243648243fc521b903e01f403b858319d3482446b47ff91ce160c3ff47ef870a1fba461c809103e183403e80770a3e33a4217881e915b01f445690f511851fae03b807b10d648543f552178c1a147a90ac1f304f5484e1c2868d8d1a0fd2907c1f304f6481c369520b82d647c2445cce90a3d207e40f860d111616042be88d711a628d403e807b1701237e0f88516903f207c46f857f0afa1fb246fc81f0c1a237c2c287a90ffd237e30687a9111d207e306807700f607cc64d480991be20242be8817103e18243d4ca350f51237e9058821102e01f403b842f07e618b446f520b80fa01dc2bd8581103e202440b92098f521dac903c62d07020fd2902c5032215480e2a58e24a403141488551ff8eea16ea8fec2a3044d075e0eb8224a3f717fc2a051f9846a4a5a8fbc0f9029916be156856d0b5d46ee1c28d50a35b0ebc8dd4683866a09fc34345438a863c4c3418f188a8746b42a14d41821a1ec225cc0311a81042608484b8817b03cc0bf80d7017908560e6829b042947d60ec820ca3e311541f151ef8366227a87fc0d908360752286c50d005d1ba630b90ff0c9902e605c80b102fe09cc01d86e8a3d30cd41a944bf83be12fa6a0c0d51a8201ba8f2c109097a0d328e7c0db00dd02f60ce8357017a473a8f1c4bb09bd47862be850f07ae0d9a8edc04f0145476600d9138a28314848a051d5874e3c428e9c45108c947163c7872122a1461e8c384f2a383035c37451bd80ee01f47b151bba1660ed486551b98352484a844c29d052a4222261c1832371074603d81d1098546e606b808e9d673ac475a83a71d6546de7838efb074e3c4a36ec6dd00dd46d62c88522a36342cc1db90d0a35f0eac1d890be9c3b38c41da8e1ca35b0ec41d790dca35714848a15173852a49028accf0707523bea83ac5830c8540760ce81c69fa70084009861107213c5e005817887d73c2c1f58e7c90ab40741d7901e909b1b7433d4543a1960ee4868453f8a8617c429f47e3833a3f4a3f0c5e10bb612023eec3d906cd1f6e2c280a108251c160108704801b068c00647d783e6146a382c5810af60f7a060cf1701821c142a687d68fb3140c8c685150ea21cb23ebd07510851c16382849f0fae1c1424f8f170182019c03280610042004c4218833107210cc42a8547109a21241c8839b0706456477847d79e2e1c1424280c10fb61f5c3f187dd0fb21f848b1c383089e458c8c64f17818245cc78b51a38a0614528acc23120d1438630f924c8fc7152c2a387e2a0eb10cc42a4f1780ce018486a8e93875e3c6a382c7050182019c03091731e2e0ebc86747e388661f8a3e9c44f08c91c16060917310720ee4033806300c23c5c749847d1e0903068ac806700c601848b980c11e2e3a4c782847d107103068ac917122b245cc311863501821f4c2a690e110990306060806504621c1483a5173819613828acd1a322e6032c03284e121c245642e89074a2b345cc8d180cb09c243842a685d100ce018478890c904624562870c51d019a03040338065089616cc83a90c90a4243828d1d1730196030403380610042004c24f84e12346112c78890c907220eac85d51a38a8e21328b9c49f090a38948b9884ca33b19448c9c6910f69460e13f82d4a2c7458c2325173908620e48a78832a2b30e6c3ec4b79a2022de2350c6210d4246328a7c44f231a13bc39587448ee31dc4148514d8ada15bc29d41e98bfa18040f45143839a450614e8216a27f0dac1ee470f833e0d5c8fa44b989720d322d1c1e1044115de1e785a30aee1c3a89ac0c1017e0dac029802e820b041409d51318c2644ca897c43d09f515ae2b5912d86f20f7a894c63b0c85449e22b838ea2430e0c886c5050a29442e1c08514a20b133488285dd0bb2157c8e3864c8b5b18dc32a82b30b5944162668d1b1cd5440624983831995118e2ee84630a3143ee3ba85c0a1ef064c0c8804b014d3fce1ec84109f4f18b43ab4fa581163d2628f859f07ed3c862c685050e271c4c2af4e6b899a12b2733c49d19ad399602780aa8df7021404186fa9cbb19cc3bb4e59a276341a729c03103a9393e28292469c9719cc28b4e4980fe02040c74e458c024512720c72b090538fe0648085010617c43118df89c7707bc28d4e37870a44f2719c42f0b7138be2818609221d38b6042808107951b960cd86e49c4b188c1b24e238862463a70fc52f0c7a10b42774e1b8f5a33ba70cc4a122e1385606480c706a60d6a6f5c08500fe009c00a857d1bd538462ee8309021611aa705c3850a29381e0f5913c9bf718bc2324df987c20e4c2bd85b29be30e0c2324ddf8b02377a6f5c39108211b6e2cc86da9bcf042c0ca4de38ab619140c44ddf810a01fc21d840e9bbb11442334dd7810a02046eb4dd9878e1592394c6490e51375e22a83c89ba700c40374dd1899212ba6e6c5c50ddd) (q (ReplayFast.packedGroup 6 0x2dbe2c686e883ab33a40ea8ca296db04346774ad18706454200ec01d11b9256e31787972301239689c854491bb0f8c2f58cb691ab33a440f8c88913733a440f8c22912f33a440f8c4890d30c345d04833821a3652402c869100a248c08687b1061a2ea2402c9691a82312a3e4cb21035a1f24493810d0f620c345d547c992e6350462847c5955e185c193c48b0c5107562c68acc80cf17143d9864e80af01840a2401d803a015a032cb9517450076193806515a2207431c83c1048e053c4af80851066007453a86430c1a075467487c900ce04345b741d58c1a1f14033810d16d9019e6978d1d0c9634da032c3270c72091c04283c10c86257c53a88970026226c40e80650bd2179403385450c1a23540ea88e511ba04342c88d36864f053c12383c1100a256c1934b858c0e182c5524b838b223572193cd670c160c9a4afc43b09f5256e0428805106600741ad4805810a201444bd12f1ae52066674851f103231d20d6cc7d028f0c345dc4057828e015c0a78247078206b46bf486998ee204e1868bb6835b06b43e1c60d10d22e1212ec391082506b63068ce910d22e0a02bc1470c72091c1e086430c0a015c60b8ce91831015e1968147010a0f94138825d07f2015c0758d7280af053c009805700c2019403388130f86225c40e810d035909762f485e50c1e0974196816f028e0a041ea808507820f94138841306fa36846b9802f226a012416582c3058e29d42ab8de31ca6256c6c091390a75256e670810d12b63c844af4ce199c2345c02e8d2a9ca7277c1858bb89bc72b045618f21158936860a7801300ae018403288130f86225c40e810d1a55367e0df91869a430c346124b95861a30b246acce90a3e206446a493187063542497c7210eca11942ee85648f9321a449747c590d224c2348c869172907563e28ce90f91051e0ea8ad1028e1a42601c48d18052f062468c06828f20cc568881d0ec618e4362844b09460b14158814695a3006400b826f019e05c2419c0c5018609bc0148170903b03ec0964815837e2f02407cad515a22abc21990cc8d230a0420983d507210c9e28f91910b8a49841938a35150507561408639048e0214138816f065a190c0ea8d7301d61a423dec3830a311a4630782cb0586155c6d28e6309d6395a0eac60f07820f94009812d1b3e10a41fc86911066019c032806100ae203c3de81ad9a5e34746908d171a4a32940d6803d0536108c06a81d4901f33843dec10d0f791a46405881511a6207440785050aca1344348876a9b3f3f4c2094d2b9a5e34ac68e8d17194a106406c81ad0536394a6bfcac111422b0a6b9c25b02da034244bc8130f8629dc44b4d718b2e434a6b6c6eb0c9d2dbe306919110d2163c5c08b6e917322e427384ed1b4100761558d5f036200740684d698c1a2db64348b6c9acf2a7455088a18c1233a244dc8a11016183444d8ce98a0a3262669c30d12d1331e186897294ef182c0868de294eb0ab42d843278aca177c282832714e928d665d8a7691a712542438ab29187461466948b99b3e13ac72f481f946a2e023d2d1810a0a1e942b246dd81b61b722bbc4210aed1d4e06b8752900706dc09d47718c821dc23ffc61d23691fae21491ac83a301740e847a9a35e46c23b4c58d22091d7e01a8d6c8267036409946b588a6331a261c1b323c500e601c84c28cb706e435a45c381aa196a019c0790c6e18e403e8d73228e35c403d8d69254e359c0198d7f0bee17bc90f44718c7218ec0bb802b0c6e47b48e881b1000904260d98108838706cc3af40a9855211c2023c56908020a1c4698fe6800300042bd88c311ae202440f807700fa01ec2bf920f1005000646188090ffe000403b807d19d2207a000c7a90002070c03b807d1f322024320863f0152011c2e58f9a815301dc03d807d1eda160c062826903b23d6c16880a8808f01dc03e8f97008e3e3c033807700f601f47b680791e72170c7ce8ce50362192c7bc404780ee01ec03e8f6d0b0612fc40487691eb607641088047075e39ea3b4c397237a160c03e80770152170c3b483950a9214fa3e7c3a107be11541b583a28e330e841ef802d06ee2dd413641c39012207c306807d00ee070c38c842911151c660008809103e0f9403b807b1ede0f7c1b583711ed20e9c7b541c39012207c1f288b91012230c7d487de81531fac3e740019012230c3d4871901c61ffc90d881f07ca029c0268043015205ec30680ad000202d403e807700f63fa484590411dbe1fac80a806f0ce215cc0e184eb1115402e0b583ca8e33202446187a90ffe207c1f2900b01ca0e841ef802d00360dac1bb83e32436234c055818d0746202440f83e50156084438c500b903e0f947d48fe7814e226600d83de8ff305ac3f7c3e30c020cd238cc81f00f61c643f79045208613ec80584eb11920e1444c47ef8fde0dfc44e47ef83e61fba3f5c1f103da1fe238cc07900fa01dc03d83f51fce1c4438c816b24c2191c79b87ea9f53486c3ffc81f00fa01dc03d87fe9e6f01e403d882691a7031413488b9805a0f7a3d4c8c31012207c03e807700f61ea43ffc7ff241e234a3d4c8091186183403b807b1e6e48743d481eb0ab622e490447a980f601f482080771eda183440f87a907ca488c055804b1f51488e03e807b00f23fac03b8f6d031a3ea617e8fa8a43b3cdc40488c3243a) (ReplayFast.packedGroup 6 0x1c2202bc01d0fde015c82140138026007c14882c5041d015e009881d00c6015a821c085003a40563f7816d12293f9e7998f410c963cf26bfc3f9074a115c22a91d098df12443144bb38f1e1cdc87a4bb18c4615125c5c30f13492d8618789a295d713542564abb8c3e13549264257810a0e9420a836b04ad2a064a68172946b134461841278712049a4d6c49f074907563038609159d02ee24c8491187d007600e81d5014202ec3d2894d069a064a4a6c02b23a11e9606787a4925f182c8218c58925b0aac1a7c1b1069d2356186830f135923062cb8c5e91372bb454047918036083a05dc1d5003a235405d465d861a2bca0a3c30d15f503361868bb0817703340a3825b014202ec12383c1129a1974123879111361da45c08d7f182d226e1238c2318361e4c3b5863321ea30223c8cc131fce303a32ec0a10176253405083c10cba2d843c98b8115da31d232ec65d17021d9c3b287910eea28d45758c548cbb318c5d98c5a819b051c066860d048e0f0444d8147048e18ec36283c10cba2d842b285051702322232ec63b0d8a0f046328fe718dd051e0668abb11822e2c0668abb1182096c05080bb010a0f0432e8aed125e051a32ecabb019a1974460c25b014202ec4a688c1185630449448c189183230405083c10326053c3c287390f22125c8c048c181422304630894d0c2e316424a86290f1e24b43a885dd11be0b044ec4abb819a18ec80a8abb21171b146164abb8c1a02841e0919122d22aea80ac6c518d92d9e236846505fa118a3e2c4511a2e1ce439184930f89235600e81d504b62d9a3e2c8d508cd033612383c1019a1f1480a908b0eca2d843ba8a9d146a2a8a845c5650a0a2e045665015956e2af47f3cb811aff28d42c7877296c302841e0876b0c662aee3c2814f032528d62c68f210b720df421487da8f8b18ec05083c115762a843628ad70326053c3c287390f221f124a6c085125f44bc5b040cd848e2534531863b0d8a0f04066843b0fb613dc1be8485125e1e3c8c08a35159d033631d86c501420f046bf8451019a2bb456085050aca1dac31984ad09aa2aa2066cacf019a2b1a6bfc63b0d8a0f0455b8abf156a2ece282849521152d9e050808523a200841b587db087e2d8606881630325253655d894d154124b63c7872112592bb62288d170e721c8c496494d8c760f04362895f15ae2b0c80a88d5821632b20eac01d03aa2352292c22d0a49235615087a4912f18bc3ab481f855a1e96137802d23a119761868bb283ab35cc32e801d0782091c3d2863b0c8618140ea894d112e181440f4897848e235444d82471fce0434674889718c611444adc95b08cd225e2458896929b253461686f7118525365768b6712ca25345b09180929b122c4a64b67821a2d9c22887a30e461bdc2334b679186122c61a4aed98da11448c89169095a135462841d583aa2b5c55089538c2e219c40cc48b155d1e966bf860d219a226c306881916ce2bb486984950ed21e944a950d38ed22562576c60d021a235464c87a3092a17745764b679fce183408688d519d212545b38c62a19b18348668c19185a230c2478c06a19b18348668c7d1186122c61f50cd8c1a4104821c4951185410676f8c6ca02b345c228849516bd35fe80a8d7f20822b0456387a509162aa2820d041208612543d28769156d422e2b287670f224602821c769157d410655e8acd019b033468b501595ae2aec561895715413fa63068ce919a624da7f3c60d19d2259a6a4cd4908cd3f4e0a78330831706fc0c54fad8a0637227d4c49316cf2d9c68b4f9b8f5a11aa7adc60b1dbf444468b4e5f85c20cc2729c7651bc71dd42dc4da1886616e26c0c61d0b2219326bfca9915461da454d4d738c1e44a26b4c6230a7535061a3835a9a6f13342688bfe9a3b0c2c4f24d1788a239aa4abc4511cd612544ab4d0b88ca1204672c3a709dd325e2288c970f09327e7358c97a2d6119261ec4d518792d861c18ccb0f1d255e30b8b608e6b01541c8465d803a0b24140865d058a255c8e8802b003604b41b587350c1a091c1e08c9719d20c2c4cf47358e6a0c2c4d14957848e0f046b38a6f048e28d453546a38d46255a64bc60d19d22bea351c10d03161a8c3918cef061a2cca4abc95712e6342c4a64bb986160c344f44b8b861a2e8a5b0d1670c51209e4138ba2946b14142b28767131319cc890482799d22e823e1d1690e891cd649c8bb9177a2e8c5d9810d099a0e0c7d646ed837e342a348c3111311197621d877a84bb24e45dc8ba317662dcc39a88bc819b141464b873a803b0f5400e80a11a3a064c0b2865d019a02841508ce504de10f412e465d946a028468e819302ca19740668d170c721b1467280eb195a104c085869106fa18340a7824707821f0c44d881911aa1bb441347c38c1a33a440f8b8a8d230df40a782470d222d843e18d37104d1bb624a8c9f0dd934de37687231ad212542364b61861a2d8251ac0a10326197468b8d1d029e091c51a8d370c12182c54e425d8032097269bc24707820752541d1f7029528d65508a830c1619a451a465d9a3a021432e46918c1a1a4232ec0cd014219740c940cd803e03341374d2b88961f6a32ec16505420b1c06843598cba0d6268bcd17010a34740b28d2b1a5f0a841374d2b803e245268ec16b1a2f44741f1486990d23092670c39b0a45)))) (q (q (ReplayFast.packedGroup 6 0x182c53b480b90161fbc30585811065202e3058bb715911c4e00985830b020f044fa89ed0a0a0e14389880b14f6004c2c189f50a0a160c4fa858113da0e144f8848b174929ee71289fc93ef134432648498e321fe2405c3850a8e27f424b8ba48e27160c4fa850513ee1c4a32ec5070b2e3382009c65d12be18ec36280131092202c3068a7b220a44b48978c2ca25b44b48b3c491180d44b63068cc70932305a882c60d220a230c61651058c1a44bc5cac60d118529ee518912d1185202e0098849172a02144058a7b225217ac1f1816d22b92e565ca9104a25b28c424c8a26972b2e54896860d061a44be6638c24a25b0c34518510595362a945c290d38932230a685c63d0c6218bc30f8d0aa19b13449264d0b889e13446854fe9897a180a6c8c60b1b2121264248ca31ae62d6a424c60b1092254c30583c10a3e17145a88bbd22de2d2a424cfe90c1602144a98147225217ac1f1816d109245725c9c43b17253fa631d8fe92117328c3628ad69fd325947f45015887613da7f4c63b0d8a2b3c651c60b19450b4616882bd01a1359e24288c292830fd47d38518926f022c6b348ff8b32443247bc4290b12174a32ec9370ff2004c32e88ff120e23dc4a089431f3718346634e378a0a07cc28b48ff8026197447f8a2d1796022c55083c11842183470dd2070a5d23fe32e801311fd24ce02680aa91ff0f0447f89330c1a147c2e28bbd1c36331c612916f183d386e3cc83c1145228c451591c90c46151c2c4912d0a7524ce4f78a87153a2a940458609239214bc2c485970c5a2a7c1f9854722ed23fe30388ff120b280c6638b1c91ff181c4994827904e1e8a32ec9370ff2004c32e890511fe004c49b865d07821fe470d89190fde248a70dc7f911e924164888905135e24325dcc5f506c91fbe1c2860b0a5e1e8c674862d0ce60fd413991ba8cbb004c3f7865d021a182c1e08d2117722c426b3c60b242534863058a21149e0e14297862f08d6113c51d465d8c160f0432e4bb9811629da5dbc51f0b8a2ef23f7cbb9126e004c3f74baf8a9a0d923f7cbaf19a62c343f7808b176d334e3058cc783e6393a5d7c60b14162ebc5004bbd8a0e165c2af4bb992ca29aa5d7c385172f14146e44aaf81d60b5253bc52f0c5a0dfc1fa49af870a14143058dc8931319cc28a49658c16254e4c487a2927b244447fc8ff127a25940f98e36927f07cc8dd493780260f7c01687de926b022c5db83e306ee0f7a346c60b0cbb27e45658a91070a022c34640138c761b14009425d964a019632e8a628027004c164806504ba004c1648935164a18341868b970a3e16649008ba0926b2e14499ca870a3e16649008a9c92131b6c17f487d8eae1d64324862f177a0bfa193c30d1255004e0098909064e0b24042887d2029242648482c517712426305895315ad004e12e86a3064e0b241e08013121224ec49989370a0a0e145d2848b1269242630589090a5e147c3168599061a25a449f8385155d24264898baf0916242249cc30f135d004e12e8327010a1fbc0a7816d127229dc0438013122924e630583c11272328e24b88c2977b17842354bb7829e29da49cc60b159e2a54297851f070a18b42cc83f5127235425d7c90d120a14145d5c38517492e9e24a860b11852e9628a910923012e7e317846c955f46ec1fa893983d6021c1484833951a2a3c2cb91c880cb019455048278ce6442a193c2c9064d1bde8b78a8e864f0c9c306824704ba1e6431d83c10dee209c41988a1061a422a419c60d1842488460f8c99194614042c48d211033151c6b446f78c761b1437b478998e2121c62246f7864e1834123825d0d460f0437b88a10f12125c4b98bfb18a204341c2844f1f351e26450860d0f122eac41989388f1322843068cc7021a0c345fd83850f111bde19386a30782206437b860d155e2ea449b8833889e20ca557caaf021a334a557c60d061a312c485c44f1b29206640c890a950331dc2438c4a92172ef41868c86903318341238fe9021a20645d48e1b176d20661868b50864f18ec36283268ddb0e143e94327878209741238d670dda182c1938acb155e2a4440c844f070a3642193c60b19d232648c28aab0bae1e3c1934805837e1f2626891888f330dc41ef46ed959e228456b46a382d60f8c2f5912884bb00743fc8056835b0c2c4f0405792be015a031c8c31749015e31d86c5003a015c16483c100c6298c58d860d035a2c6448d8b250dda2c5a0d6cb9f175e133419b852f066618cc0a784b080c70074540805723a20dac0318413010e18ec36282c90782182c3cc81ad0d46097419b81b1066a0b845d387c908a22014282910f0c2e2d223e4c30d18b9018e00d802d07f6018c16287708d47104c043825d066e182c29791910c6643f468b8237164d0976199814f0c1629dc29786330f0a247a0d6c01d00ae18ec36282c9035a0cdc3e441ad8c761b1416491d106d60f0419783330bda053c0318413035a021c12e86a3037e249a3ccc0570c761b1400e83c10f320cdc4858ac7156a4334554490b8c1614bc3198d1714cd1e668e8836b05920f0419783330bda053c0318413010e29a4305855b0a5e1914319878512161e6453f4a81803a2a0419a85ed22512a0602b8a80a19b13549254baf973e2e94266923c974f2ebc55d8ba6a0871334926481d865e06c40b940638c76) (q (ReplayFast.packedGroup 6 0x134427743fd8c2224441fe89270b0e44a2493c611124d0ff61fe845512ae26b45ad46d187361ffa1fec3a10da20ff41be89570c761b144fc495d8c1a25743d185dd08a619cc6238a3b03e614624fcca5911aa321a368c9570da227e41d183a5149e127c6364a4f82160f0424f860d14b2321c0f987a32322457c8b48aed05fd27e61e085f313f2465c63649f9889a18344ae46d18c1a0f0462c86d1187d25ce2f991968da3114c29784d50da1255e4ab8b4492bb14bc3198e6a924f0ff4894491180422e7a434d0bb21920eac7884185823a0f0a010c0130c22061422a83e30c761be401041858026061443481850c7613b62c086c484af127c66b4185802611541f1814f2416222c30883c1149e44a42c1818512222a444fc81d504ad0616306845507c618448948583029e482c1e0895d030a2fec4b9825714b1061690589270c1a11541f1814f07822e54242848f19ae0e94085837d17ae14bc2f1862d030a13b41f74bb58b0644a24aecbeb12ba095c524488b8026222c51583a093b707cc4ed4a35899a28d2445c0131116293c434c49f10d12ece1a891609757012c5d3c0e301452e9626a84cd1885222e4458b9f949e0e825cdc33506620aac1344b99861e267a5c9c11d07452bb62f08e6a9583126428b8a7fa21218a24bcc1f312f125962f0896494f7053c53bc3370665293e0098a2b8c2227d62c0912893e3135461d49ed8bfe0cba482c4911875222e00986110782115490583e3029e44a42c18581120a222c0ea8913152a095c4fe488b920a004c905892b120a004c44586112252160c509488b802624147cd888a93b71e8c4b2d15f0ce60bfc3ed85189117183430891290b02160c5288bf501162fd41e08869093a31dc216888a920b004c30891290b022412434c45510d117e624e85f892af181c869490588aa202c434c3a519ae0dac686480b8c0e359a12bc52f0116178c316880a80430f7c01680210036127412b480b87ea06243edc37d02160e8a02bc05500a20e8a009c057164227b42c08d730025018e2cb8bbd238e357200eca27145635c45124013803a004c164805700c5004e02b8013170a2a943ed90d31535018e3068904803b2594009880b00ae255c00e84f7090a1834031401d90d2004c4b2880b12ae276c1d0860d00ae147c00e85991c6e28c24edc30d12ad00762c0801c92cb015c4ab801312ca015c57949658c1a0f041868c15183a14bc31990f5181521a602b886912af015c531495383e6283a4a1c44f12730e0c0d649379bf61d5a498c451125f113c61c48ff976618a202bc01300ae16041d048d583e644f2066c60b18c23b7c63940579ae6015c0668013078223546518f5b18f923de32688f709dd23564978c6c91370e146c84819892637c2066cd7301991f6e40584fa819b033402bc95f13d9007600e80570fb602841b587350521204e297910f0c5e0bec23347c58b2e1874326437988a23642066c60b00260f040668379194627c43e291111a2e2d223e2c60b198e2912348c38519950de6539896507822adc4ab8ac083eb0e140d6c8ff0e4a1192066c2c906f2004c34880cd03ea1f145dd82c503591f1600983c100ae00740508291058a07ac4a187c51a2e1ce433989308f8b2ed418589da83eb07d4162830d127107d600983c100ae028457682c511a903361388319078203343e28c7703ea2fb23e2c2710c161f1476f81f517c91f163058c651b562fd2066c271063203343e2845110260c3449b8b9a8f8b2f6c0fa8c54819b182c24a8edf019a14141868bab17311a4600983c11032015c3488abf0f8a2b1a348c0130782015c05082c512a62bb4348889a92a729fc188898690330f044a98acf152a2afc563845111a620624a9cba715822a2c55a8451126f125c40cc38508ca1c942cc859f0b8a46ec1fa879303d6021c1238290901710ec1d0437986f2004c405863b21161b14086860b0782328c52c8c8718da24dc22887a320822fec3918c7d1726119a405c01302f6015c1d04789829e0cca1bccca313da202c086860b002618ec1bc843b09ee121436289530c16365c6324379821a182c4a9860b228e0f044f891d106f21e8c8c887230b1e2ef440c85890abe1774233848506361e2240cc81918be3ea463849f18c1631dc76f8c6493db004c1d049439a3a2efa49ec5e50bd214ea424c2e10669202e30589530c16004c1e0919122d22adc22884ad09aa2aaa33ec3510665004e33e80130b02160c424880b127a2f2c4a18a2d011630840f9860d135f147c076827c927b202c33e80130c1a2c7466385830b022c74282860d104e2862405c0130b061604424867d13de2a1c483808b153a18242c08a870782386a389c30d13fd1a3612387928cfb004c2c085830782212433e893d0b02160c30587130d1a043440581f3126b147c3d1859922be20ce17f85df0a2d202e0868d208e27182c5f88acb149e022c086851f0a5e167c31783f3188e10a467784fb18e519f61e0880b0cfa1fbc00985830b022124491867d0e26202c0098581126919f6389880b002616046698b0c8b3b2e7c3ab41f5870a182c8e4851f19d216742cc859f23760fd41f781f51a5a036433e480b901626bc00985830b022802405c0130b06282a389c0130b06160442483c10e2620cc3f783c110161604651916f152920ce546890d0116) (ReplayFast.packedGroup 6 0x34645df4da7899a0cbc19a8337029e49346d0c5d9095d346630486531a322c4253dd29914f608da5dfc01302a618245df8be11a3310c46794bbf8c1246143ba858d1b41290e8c28747141f12342774789899a182c8c287890f5e3462329c609230a46443d791690b1e1334282858d0ca62efc3264789899a46148c887af22d2163c3298da70ac20cdc3c44195878218242ad864704fa021c13b851f0b3235442ae837d245636e20a9c63b09da054c5a78153002618ec2768195029e45fc5078a351486311c8708aaa9487187c94c86330f6a14bc326860d0b1a2b2a507ca3518c230c455b858d0c3e18343494153832a053c31d84ed002618240a991af167a444494c8da7095e3024226871882a748e40a98a43141e2812521c1530c1228cc8228a42a473182491c84cd230a46443d791692532369c257844d0bb21c64326858d180d48e68bf8609230a1ebc91c923b964e187c326858d167548e6304851f01da16642688dab186a07cc2c6827d1aa247246dc9237810e0df41e0922a941f187c94c86330f6a19342c68a0ea35f13342688c369a93444494c4195802618ec276819522fe28d46a48b4d21c3183451a904d230a1ebc326858d169d413630f8b2aa08b187c8da4d4995562b34565861f0b1a19343d791850c161b6454e495d8c122e5a0cac01312ba182431d84ed032a0cdc198833305c2091c28f85c50ff2283c5088c9b8b1a193a0cac01309ba182464d81951a9243845974c9b8026054c926861f1409054e2668152832b2574304819522fe07cc64d82f1042235248268329208a48dc2b291850aba46ba91bc60921c22c9a6a4c4cd09a22c9a64dc1f30c120cd41238193010e326a550c7af147718248c2495d92ba0cdc198833305e21f7a4aed17f101e36ac304924c901f187c53247f983e6257238cc11d093e1052033c0670c9f14142b045af94ea2392066c1f304f648d46db4013802600760b592330c020cd400e8718802705ac91986010026007686987fc802705ac919860108aa45fc8ad8331066e0cd4123844d07960f040098a3b0b5e112c0c881930216021c066801d0c9e124c407401d82d60f2c085825307821e4c3b387230ff200742498466803b1e4c3b686471542485400e47f9821605ac1e584850ff1193e40784670e4a1c7c2e290fd0c9d203e0318c1e8ff30f043c98d490ff1033612980cd101d1fe61e08aa10ff21e4c2e287b3046e018c602471982d61c641e552358c8e1d620cac119013a0652550caa100c62a7a918c16b1cd61ff453b9230a46705ac5ba90d309c148c61e5922f8802064a916ce5d0b812de62198b78a45710a42065229886644046f152278926488e1c184510359371628f85051b89325e1c183788d1b0f1c1c291d3192e1c940a785c50d1a0cd2544cab7154e2a24910c3851c6d487e1c283789c9f1824727521d870a474c90dc8970a354846305913b2375483e21783ee99bf337c39d520b862226523bec77d09dd352e6a585c0a4130bac46848f78e8e1ebc47b51898c2e4624903c35724994806175868704b145de8889176a3ef45a4257515189262dee5bd9150a2f70dfc216849322f6474a47bc61f09a223da8f6c4d11b011df631e877ca3c70dfc6c851c78ffa030c87b47fd866a1ff419845798af21dca8dec2a1065d46d62c68692a36346148d7c7af0ca546b61bf9150a30f10a426484ee9093091c424517788a212ba8b5c5d91b21369e2288da6a2c325fc1888a5ea25f44bc5638493154944be24c8497153544b624b8b1aa21f3474882c30d061e264a869c0c714ed00860108a77211713840104da980fe021405f8da89c6f113c6c84e1b9c6e124c24c8e1aa083437481784eb21c53d6e690832e9c6f3d6c24b8e369f53064408081489eb730042488c1c9dbf44e429f4e6b810200945cd4e378912310a70dc48d181537ee08e849f12e725cc20a4df18932123455947c38c362992258c4ef0f8612c210fc5410a76087c2d84de782520c126d5c4d1099a2a9a575c3c715d52b565498abd15aa365e1e385649ae30a8407182d89acf0cc419980831a4134b604080830665348e52292991479348617882f3005d34764d3830b1605346e30d8b289a2f46448b491029a1b0dac1ef4ce9878e1da264fc49f0c6931de02d921098bf10b424c84ee989b141c2cb8d231ab92fc6268861f0d252fae3119196977f176419b8561095e1e261238788977b04740cb4bb7889a0e925cfcb49061a2be25cad1390a8129de06781b922c115968c891690a3e17142668b731cd6053c2ee85d90aca49341238a7695db134424786e88c9f018c11b864f18992bae22984d51a3612b2548c4d50c9929265c0864f048e0cdc3c48a48949f114c5754a49966a1ad45944185893e0612327c58d0abe175c3274a2d8a960d924aec60d0f46147c8af80ed05fe09ec0438de687fb152c25540cd94920ff43fc80cd02d60f8c3008331066e064408587b1165d03361e083fd14921fe44ae8383019925764ae8a2d148525761e0895c945b0f0446a80cc8ff318345168c2103e61fe41e08c110f464644266867322d212b42ee85168ff328b40b587f907c6301c123860106620cdc11b87af0cde09da524c3fd183231cc1c188d5149128ee311816b0ff20f541f184bf14ea17f447249f98e461dda4d6c451193d255e2c485ba924f))) (q (ReplayFast.packedGroup 6 0x1d7429148f991f224fc4a18c369213386400948f9927e304a469c16b06620d141a386609027113c82247c38c761b149188b3b0c761b14918863b09da24fc59e46619cd605ac5cd915b0cc11c4e1c18e3a8acb182428f85991b223544616449588a2114c60543398b16194a10cc43d01a1004e10c8b4104322d3424a86010026086491983390c0e2cdc595811d0322053c6a443398432125430092330026185c59b82e10c0e2c74595844f0671125610c8495002628d43038b3710262caa24ac219002605ac1988337249613445954147828e29aa009c21900262d4210cc495168a08647cd84951411086624a821905d629a224ac2190c0212542b28485117d1596461871300262d6a24ac7130aca1f0c24a8b208f8719942b2479f83e624246a847138f3e086417086012466234c38988f90f86126428286090c2e13345b78a11140a28ac2298a010d020f1c39c90f48f8728cc2478a4e8e27234c10c87130c0248cc3cf8a7712ca281c2668b6f061e2de2389c7c30f3e141410c82e10c02234c2d7871291a71e7c10c82eb002637c456047c38f861e7c53b87128f8725e43cf850504320bac170801311a636ac53187c30c12203c8c4845114fa342c26c497992f2086247cc5050b5d1e7e0098a130026182410c82e105d614142b2860113b629ca2d7c60913b5086610c85af0f3e182461f88f918b228fe26a88128b5f28fc10c879f151628240f98d1b0b5e2a6e2428a49823a3ea2286c50b0a1928fe0098219169106562c681950c99204e229852f157618cc19b8fd3095d1e7e10c8b450f3e004c70d479f8f3e159454582190c2e14143048a9b147e11444094a3f949228fa54dc6171492289a3cfc56502d60cd41238331066e1e7a545c21915362a2c6f38ac295172b1c10c8cc7189a2a6c47c8219198e2b1c55a86091552114c26a8b6f158a28ac88a8a8a998f379c54dc8d104322a6c6518ac6976f0df45db4c4d89222aa2588c38707452b1e10c801316222b1a5dfc055071e2e5e016820c9623379c2b24219843212645884a778c2e29da5bcca11059e25da588c8c304312b063e1919494ef14140f98ac0949f2cec30b8a49140d230e30488c2949307cc2d748d3891e234c54b479fa3021e3c3c6876521fa1e4c3cf83c109920f2a4b2c48f092a28923fcce410f19193e2cb864e8433292425285650026234430482190f4646448b484cd1b4e091c3fc814f1a4612bc0f9844d0bba25923fcc609230a1ebc19883371576194451e85db0ff108663048ad7156614142978633043243d2524c56500262cfc47cc45524651e260ff8207005d159600988f916a10ce62b283390f1123e647c8013142523e647c920900262d6c669801314e525e63009232927f163432948f9802628c49048aa51f3630b2407caf7061a299a329c6090b7b46148ff45af8c5244246db4303912e354200ec9372375004e0098b41002600745a241538c3e114c26a92870ca100760098609003a054c59a919122d22c2c59483c7149d054e009917f003a18ec2768152832b14143d787b30ea219bc3b286671aa209f42af92370b79054e5048609168e14bc8c8863321fa163c524819503e629a204ec09d032d00860428302803b05ac307801d240244a440792330b0e18048ad8e6b06622e6c1a383450cc100760b592330c0239ac198833505562ecc0b592330c020cd425f824706620cdc735863b003a13b4010845b0bfa17cc0098a770b5e064c1e5808707821e4c3b68647242a018c523402182d6004c31d9233003a18042768331066a0cdc123917f15522b1430f858d00cd004e009802122fe054c329904d146a183456a4653a09a28d46fd835b153a0cdc305924c82a723e4010c0130042054c6fd86528def07c44bc46538ca618248c287af1af21bda329c6090c7614143d1865309da24fc6cb85650432286c0f98e4a927f182428f8599162228cc5ff893f17a12c465848b19070a121c71b46538c1246143d785051622194c2b2821916612c4659384d124762cf2407c16b24661804198834721161384805415382d648cc3008331066e18248c287af046e2cbc0b58331066e18248c287af046e46442c78335048e3134327858d02a645bc5964021802645fc0108dab101e182456acd7924990086009917f101e18240b592330c0239ac198833517360cdc00f8b1100422b52588c3470c1e44a40b5858722b634fa56ad00b159713249264a8989262de22f3c5e70ead23e6826860f02d648cc894844d0be6180422a8331066a2e6c19b801922e20d940c98191090a17346b184010216402c26486510f5e1ed4390863d08ce13bc2198c22911723e432846f7846e2cba0a9c2371661004e00981530dee137459b917f146a2c34544860d15960f1c6748e4311162b32544cd9716991bde0a98013177e45fc37b8a8894f70e043eb46f78c121bdc6cb8b2f0c1246448b491850f5e133430f823714f643d494c864d066e12fc10c814f0b121404281833116b22d4c2fa85470a791bde30484cd162214142b28219143618248c287af16221f1466386f6843346448b491850f5e187c11b9299172e086237bc6f715a92e5e19b814f1cbd2a268bf81530026281c5848b3b0c12147c2cc8a89163206141be8b96951346ec0f98aa7090e2a22822c3831b211fbe1e387ee9a3301440d34bbf82a6) (q (ReplayFast.packedGroup 6 0x13fa17ac01705e944560d981709e6301ec03c8f30a22316042be8d2885eb00ac1c742a9805a00ac17a836e844315fc36241df83be0aa4110510987b20f22882caf1061a2982870c4cb09e1094602a825104212ee65dc9144a1a72aa401781130609256e227848b12b5422e30491950bae491a826c6390d893fce31b857d0d8939762dc8e5d0a293f4e09183089f3729fc28d4e938a123a363b78e6b84a6151272fc5b50f65394e1ed83c49c97163430b835b066e35b44464e438c7231a22afce530abd37163048dc4844b098c12d801283c307841124e418ada29d26fdc7210e0537c62848870908711346ca40c18182210a6f3c3c106cd378e0aa92989ba3113c24040c189a20302030c0cb00c22a0a6d5c10d08d9369e26487aa9b2f0b8c2624d6d8ef21eca4f6c87104c227b2438c57f10e131362bd8c4c8ec302843b0481f8ada207a6b3c57d1fe5075630681d48eb70a9c3ad484d81b621326a7c2c7056e03426a4c203228934de0918d23893a105268ec20304b1346e24e84f899c306fc27847ab8f564602669c0cf0b61331e03f8085082132ce04080850791325e3d48f1881c303840534c95973e29a2636c45108d5317622a8459069928ce5d28a3318b931ae01781671acd0ae614882b904dd319e2168c5989a2463a13bc24f04ed31362d28472987302a460d4c378102020c19a4bb3810a2eca61ac1b906610c8e19d832285ab02fc06482d49837094c29f4c138c864a4c0c94c1189c20f2a606c2a1054e11ca604c2a104cd3006061844497ff033c94f4133807a04ca5f2c1d904d92f8693c835a97af06c41a64bb386d600ba5cdc2ab04dd09562ae8254970f00b401491e7170b32740024b798c020c125b7c49922592d163068b8495c310ec673400d88fe0032497caf7099a2be224ac495125e30520b2c16507c52b5e4f0842d137503fe07f8b02958f0a8c29e4ac5970e13445bb49919322264a561c80302892b061718320957f435474990de956b0f842d3826695530bb4177802e8d33013c34c4a9b836e052a519c4d118711bae69b8a32864b0cec32886eb06492a2e0b2819094fb114c26a918c94ef02842074a4f82360c22524c33b1ada0c92522c33b15c128fe30e8b569467300426a8c0c9403306c2448c4081ff0cec57740fd81fa03fc30149658c2e25924fac0fb0325276e19d8b8292f310bc67948f9885a23e24a0c4cd22f5242604a819291a7228c46948f986fe124c85c48d39a3a29ca451d10522c11ba68d786e88dff0d1437f43c78afe32ca00fc01d078e007a3c9c38311a90f1e009848509f21e4c27f84e302d60f1c0c985ed080e44a200fc01d090a004c00f8065887613fa00fc01d1536482400f801d092e01923f7c49722cd007e00f8b5b127e2d7200fc01d090a1594009863b0d8a183c00f923102c623e23e1c7b710611e7e7e28e8d075e3f0a3b3c101032113660b583c8803b007426c8a48803f004c31d87fd21a6007a382c1f303e225f22b2c5f522e11366009849d003911062208d4e895f14142af43c782d6234c3b3401d918600720cac7892289007e26c8192803b004c31d801d0c020b842f682eb0f8606544fa8643095e0f1c2b28a7316b62cfc1c1801f03e6284a2b2c16b07921c142b243c7802628c44518c2d179e2a940f985050aca30541e383810f3e250408592808acb36745ba84db22b912be2f689f505d62424592856516b61fbc2578a128fdf29144bc8be4895f07cc00f83851629065600e87c30bda18ec0ca84ae8acb2a5456b89fd0fde2afa26cc643080e13ea0cac2eb0bda0b84300863b0c8629cc59289db032a296462881f3089e0e0c2b24195802618242828965032a125426284d90e3e18cc233810b032e0644203814f1ba213ea4edc16b245e0f22484c601002605ac5ba83c909b602145d980c521ed1f0e00985f51c311a362c58ce0895f161c321430394b607cc56c40cd8ea2378a00fc30323a50076066801f0f86242400e8c5117f631b4227838509aa119438f9169095e053c3b3401d91a22c543468385148a30e400e8abe921303340b587668f87033400f8b248ecf2e6c19a81930032358a00fc0130c761b142c38767003e058c0b588f8803f39ac1988b9b068e007c8ae47678c12471c0b587c313b624243b3921f17ad276e5f08c35244230423e1d1c702d645fc3e189db192e2c5a4edd1c7029e135422986090cc11f0e3e18bff14662f44553897983e648423e1c8131631007622781f3003903363e180cc8f27058c8694661a3ee46420cac943187103365ad8013032a19844bc863b0b0231a421d80cd15663e6c51e40cd819a1d9e3048a3e819b021c5228abf019a058c27184fa8d4748d413e40cd866a091c06646618b02004c0b586a3003e2e6a0cac609032a2cfc49f8a3f18a506560ca801302d60cc419a82470556198426d8b752016064422683c102161e4c3b38723070611a24b2c61f166506566058a31185e187c4b28c1509aa06540f581f3228a2a924bcc58108761dec20746a382d61a8c198833522b6136c69f4965802605ac1988335048e0aac33084db2016064c1e080870f26325413c48f989c623823e1c7c311f2182464b8909947e301a47cc7c3244618ec2768609127e28fc60447c38c7613b43e188d31212185431188f9186a30446358c6707060e6c28185911996) (ReplayFast.packedGroup 6 0x1e8c8ca86730bae442a2f3c5e721e539462218e50a33b13448ce53198b06446a98bd3090025367e2198d9ea62b0e0c9195313873613449195311818613826b6c5911ada36026cac60b1b294c3e24d8414a60f4c1c568530d8a021452689cd1306b522fe24e88bea61705543304c6f8c3e31ba984c5852251209e3048503104d4c1e44b8514a60b188c8b84e5d9cba431a981c38b0722013c20746db8a2e1b6c97f4c8d94e22c041868b5c9917322c6468597191d322e2c68591191526be04589aea21b140c6c08e5f0ffd03362c680cd22194c061f08367055a16ca5c8c591172149c603d9270a5ff0b8c17f52fd855e08a297dc1b106a115962b29144a5f3140c70552f781c20512512c57d225120ce249848d14491b5e0f987510dae20ca5b3c49307062d9a97ad2d10bfa4422979c3830f71486606f9218a5e30cec11b52ef821e1b8a5e6c38307022f32976c19d025d4bae24684cb231d402622a83d923de0e8a0b8c17102ee06cc1e2436188420d824dbcef507d23bca4d9d009136626da974c031007600f475e52e786ea44e236ec19d0db926ce1bf89b2a01f014c3735009870626ca7efc04f0dcd3f76924910c844708e41114f2fa0123d14139900e883f3cbc7ef82731fb90f3620f83cca5cb064c025819088b3437485f83b51e310c1e09184150c02115c22c8789060d400e07d81729f2f409c801817f1f2d3b5e02580a4948b291457a4ec79dae08c41168ec68fbb15f43ee52e38bca17bc89952e1805a099c13682ad23c14b7e28892d0a5bb00a400b820c8d471a8c28b4c618afe098414848c19182318262bc12518ad1e2e31b878aa5b7169c06852d987120e8a96bc36b23a1315e1048cae986730cc2688c56a50346bc62d4e5d9dee0ed478146558c6e484432a4b918a0639722c5c58b0b71256e1be83c10ec1122e2fa848b16520c140948b1b0216256a245cb290c4618542f98a69192a0c3c4ce82cf168e122c5c8811d03220e8c314810106fa1e3c3ca81450ea2166c03483bf085e2c2c9408b410fae28225c8c62309462ca42f9848b1f52042c5948b1b089e18545c8448b890a122c45f8b1a8ecf1d9c0a252d596ea30d427052d38afe09841f052d187b21c9a967c02f21f22c428bbc60b22ed29de2c28a76a59b06c40c74d43854e172416d489987f62264673436186c2350a965c57d0edd35ee1ff8d7a81e31964078518387f2111a89bc2a1230514a6294854e884703ac89b400d88460032964c4a509c514e625291d08a6714cc29c860284ab0a6412a52c783b209fc13452c58b92112a961c1e504dd4b06061844aa57f47641584217839e0a5411782169a630dbc698439d88fe0e72686c3f91a193c3e04a81969def3c3c77b83af21713c3e1d383ab1e1d4af657d833b15cd2ba657e833b15d133ae6dd8db107da33aa3fcc7f923014aee00d800ea57303bc90c51df8cf6477c8a1438d809e18441c652b780a604b2959c0490561497e16282c924bd493e027924ea07b0dac1c84ed7a07a08cc76b52b1866a06c419752af94d228240f98b4096bf11445af84aca5570cec57252a989be4a4406852a7820e05c2951c17f0ea54a862bd8c0ca53f0ebc1d38efa817b40148518fcd205a02f47d0529d8942137294dc019005a0e4294bc1291c914a5622791e2a527021404186e29b5f01fc0418daea523031c042808118211bee2bf86faa39318248e4528f999e385229dc5f50bfe14ea946c08b07ed19f606480c70106020433e51fb8bea47ea945c085010217cc1e44df9819202140418df89db33b2c2ae8ed8999f020c0408ccea513160c36252878056116c942c3c9222a0f1253fca7f22194a0e14082a5066a06c40684f218826103c1be83c11e414a0608e8caca4fb098493dc29124d7038c052523d84b232a4028923ca4af495c93582fd24f6422c595517ba2f6072293dc60f166549e609b8144a4ef0e1488652758bd2179430785570a9e08ec2a2526d99b249b472b5265858204da2e1d2650b8549a69348aa4a4e730dc70a526f8a8a153a936c3af1c7149ae3098a64a4d30e1454a52678b8e155a931c30f14d12e3e5c7853ca4bf183c30988d29f4f0fdc7d3851aa4bb17442ab525b87f649660728446a3bb477428a4acf876e0ee47104781880a1e024b4c60f0c262b3c0868968a4af183c59984970c222c5a92ac1b909f149464b0810d18392a065408c24a49f184434b524b8afe49062848472a47b0984132820ca4771514916c2af0b4512de1bb84b723a144ee304913aa3df0f248f783c4a0bb08cc805d22d0a353a3e1ec900a986b06cc61a405b80b2016c02f8e8ea0b3068c0cd8e84882f105c82e841b20b1105e20b842520bd454e30d84cb22a548e624e83c281c3010c0704b85970a0dac0025237a242125c53f523580a60e92919c7d322cb113c8b252318b1a15827f4c63b1fd20cd2626c509189948be1fd804b19cd45562c89154a45710ec20552238b4a1dba90fc56d04d1368626690fd22d236843264fd98a9a18d27a5c60b23093cd679a818102fa3d2a79acf3503063f624bec9e5131e07cc4be41ed83da07bc56749eb93d629ac0f68a0a93d707c40f789eaa4230acc2d852018b1a3b228e3c03100763b1a8ddc1e504cd46260d8832d0e9545ee933806e9f6b067c7da51678e1245860758446a2b7030c223512d893a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e0958116870f0e2420a83a5070e4a1a1c4c45721f24a1c1c483c2a6eb13840d983c89fbf102c7ef840ea6e7497c5ff5235a46a10529b8c0fb02ed045e08b802ea617114c26a930a911713444454729889e04343948466a6df1a248a24c5787b64b4a438c2eb18ae2eb40b38870a6db07bc4d74307893a0c1a9b5c35b0592470c0dc81b109f6257c0c992e519cd4da656184faa6cf02840c9438f995a0e3a3bcc58d0ef14d9631b9130a6c73674689cd1309f14d860c890ad029116a62d480d09cf700d436e41e583ca09b26e4c6091b91072698c861103912fbe5f78686936f0b3415d80d087d70ad416180d084033f4c18282090402180458890d287cf26dc1f583e707da39ea1c7c4150786115c1c7530782524c1c1e1841500aa449a1c7c38f009e065a9abc1b126ae13ec2038192a6bf06c40c84109917e047424e84f9021206425f7c17320064b74657406180c22fba7ebc0611fad3ee60308fb8a083018482041db80c2076a0fec06103f94a1e03092869a27018468942d180c20b42977c06125dd0c1e03083068a1b018428652db80c24b6a906c061241934c60308d308847018421152cf80c24b3a941c06125053d6e0308f5a9a9f01846a750d380c2434a635c06118d52ece0308bb28dff018437f4aa980c22aa210cc0610431110603084408f1301843c44d2180c2348269fc0611a7d17e603085f8922b018448a413180c204c2355c0610d554576030915c8d13018434440d180c20342017c061005d43e603090f8a6bb41d43c5801c90e3043c438535ba612289400f474b8e960f2a9acc061084613ea9abd15b09f54d562c286c4a6a7128427f50c18c261be26dbc2771b6d1d662c280a1052109de13b8758a16f430485b84a91ffd4366030910902da2dfc1ec857b237e455c21f90d925b6098c1cf40938126103a732c0ab1cca012c1d15343981a038c16d5189a3120cb488451898afa0f64968839f0a121b0a747cb7f1d1e17f48c44b7583d6042c657412580c205ac9a98b75024a4d0a8c4c3d925a246241e54e5380c23ee4729802ea6a705ac0c8410f80c2043a9a8c113032b01840ca4e0b9c16225c376534f8afa44645bf534d82ce4ce2835c387074926de4db8e768d1b0eac83545078a0e1a329a5c03525d9422e24c908aa67b15f463444ad87ce12b2983c129118a180420a503ba3860d6a7e0c233046240ea762c22d1d8907263c58012838b072405781c492170e0c281930688f711ec7e0485982522de41d14839893a0e92060c60b12150186030933d107212448ca406190b2018425080c110714d262ab93050aa14d1e2c18c68a68b1f742fe8b7e9f7f11ec7df53438c023ee49a0c26506694cfe3048faca67b186c41c4fa587023e923a6c0550e99419683282311dc522ae091830911564cee17792f7852e0514360835aa53f040c0a251bb86ce0f8415691ba85570aac98e4f07a5ee1fae3f5929f1e0d4bde78990bd0756432a954c191032e437608092f6a1b310fc954422f8a0608ba213ca9d06fe2a3213bc64704ed108620d84270842436285fd27f000936ae85f90d1074e437221ccdab021a1ca2048c09108713ce603b807d1e7131de03c8c7686c3340c1b0415382aa054a33fc6090c163092048c67f0121427603d807700fa3db2006c079001911ee84e847f08f6426a84ed09d08fa429282cc99916660c4457a4fd78c72180c7dcc45d08b600ba7dbcb51133e0c4457d4fb58466473a7d9c3272601195632a80049f63140c392822f8b32166c2da8519077a08bc2934e838702483a3f1cc7509a231220cdc7e30336068c7db47e38fc63eca0ced0591d320674741425f8afe144412f847283533ec40d1819d03523f5a7d8cfb1033606947dc4fb19f6a3ec2953c4f508854896101830897df020c912432b83620cac9534bc997920e0c5f7518796860e6c59450418a1e1444943502da2ae461c5bf49179222245a274c4e9205a139c82044e989d2410299cc111031d4cde28783db0725159e2fe856707914cd60da835b17fd032e95381070196488c554533381d6112a513c833144d3dae03d80771ed54cc607191daa65f07bc351532d870a16747054fbd88f211ec7de532b836646640158c9ca65317d42ff853ca3b7103c8ed840aa64f0f649655325891a114c26586a0a2db187426686509b1345b45b947cd9b121f32096c02b003604b2193c5a90edd0816193890283fb07f4102802e9ba703546e953238676464492692610bb60c8a279c0d70121060e7a587470c160dfc21684930f7213cc0c18f48a64315bc3014975a20a2c5240acc7f102a25d2394c72905fd4c7e19d879ca63b17d42f685fb0c024b0a98dc49914d1040e08186c0820f041c0bb52c588a64b1298bc4331f494b1626a8480a50f0454090802ea457289498b4d0b8912342a4fbc61f13ed488e1ea9286a3a303ac9624e438b0a390a6b8c2811ae1088e15182229a8703ac6a151bf8b0248aa110c637044108561168214a21715ec9114f3180ee3cc2856c1af237d1e0607287809c07380c31c80050c6e451a55ac57b15690ae62c182b891cb188c472480f901e2cfa0edc05103b53c06027836b07fe0e3a77bc4bb23a1397672e8ef707620eb41d48ef49cbb397485683b707663c02856d0ad07723bc272ece5d215d126e24d84f6844f0abc11350f38c0e) (ReplayFast.packedGroup 6 0x1d0676d82731d79023e61f808e838f036c0e340b1862e1b7c2ba86590ce2473c0378dd301623d0c3a08f449dfb3b6c77e855d1de53b8e771879e9e170c5c2ba867100de374c06e8f9107563e1a771c3b507563f22742c3170aea19c48e784379ba610da737c19d062e1b7c8f58e8506da035c0e340cb8ce215d418b405580a60154184408f8196480c115835505ee359416683170dc21b7c32f857524a647ac32c86af0ce2023c31a836505824a3c2d585f30bea17c40518195228a0c140a1835b054a452c73792c1063e48341bd4e6f98820f3412991b69883374c7d083b51f15023e9018c41011e4ccc736c31f1cb93106120817f8aca050c184408f859a3594901822b06aa0b040518e6d047e0aec11d914504b20c2430085ff05da4c74947813f06b6434c19593cb04a64844068819918820db4742808f01ae071c0e0842d02fe3a92736c2cd089531066e98437239e3ce4279c0371ead023e1b68e8525d2035c279808f02fe107c7558ea323563a6a1b6ce6d098239ba065d203224a0e2c115835505ee359416682c1062e028c1c886e10dbe197c2ba802d06d6340c8f586af0ce23104065848506d93a9e78a8f0b0aba3b82620c2c1240608ac31a83650b5617bc2fa830502860d6c152826918820f3474ccdd3129f421c1d78fa0879b3c34771855d1e3d032e12182cd0896032c1b6c23f0ac9032e6b2839106d60b341c582c10146103c31f836d06ba00ac0139203224a08ac309862b06de32bc0659285047e0c2409f83cd1ba610dc79c8f5d075e3d6221bcf4f075e3d321e6c38b07ca0d540ce8e85079a253c4e884dd1d4e05fc73f43cd886e071c0e084330efa3e5c1e68ea4886f10dc06b8e7c9d0b3a142608e988efb10cc3be47a98f5245625d3c587174e1032843d0d7218a157484351af8356056c1d3817496d3312c26a8c6493a346bc4e84a2983de36da127cb69049e28a22cec3830b3a448261fc4a1187d39162168bfc9883100c36249e3821645f24e8cc4109aa4a024b3c6130a8a48ec8fc8e448efb1df42e0494f92ce253c4a18944938b27144f1894313a14f364558d9518594a362448c50a437121461fc565052e4e725e0cbc10926122461f4bc19782306263dc42f06fe4a32639d2030942313e1ad833716b2311e3b98c3f183231e44858c72985731ec62787b11855301e1c1921b15a11dce21985c10eea1dcc87e8237180e440462353cb863e0dea9dacc7326fb182c28f8599070614542ee8d90a24f0d6c8e182a526f92e2608e912690cf31149788b88860f186c9e642b9a76a4f2c4338aff10a60c444d1830705714f3624791948573328c59040a58596029415c53c995e6246c56f8b1902aa0c8a9dad3cf27924f349da53cfa79a189c12e81470c2e48da9e6c867274e4f2e30391850f1e31bc9c54867a796181c9e490f110cd4f2e3138c950932465430d938aa793186c313878920b108060918200a78f1d4439093c58a2a17742354291810601fc14852d98696001294bd29702462c4496c88d0a78702fc06482daa783048c5bccb7908292ede51d878e898b141428a8bb70989477628291dca77f0cd49589002a24f065c04d8cad117e127489383c29f5304745d0c49d1f512e765d08ba9235a2e729a3c639268d34be2168a92978f34bc148474d978e10c460b41298f4e04a43a68858a77b280c6ee8a068c9f093c327516d96362c7c8b68b189797309c9028bca8b1710cc2c542a3854608a2283cb4f16962d342838b2aa5b3180496c53bb893a4d8a9a8c2eb26a121c66678870839318ec0e44d978c1a365a092ce2d02494cf631c80f4a58b187c9625153891e454a7dac63726793ce601a8fb48cff01e479c43298c0e19fa155c32905552c4622b8b109b6718243d1405980b236ca8bdc0db22f54a0e03f9282a4fb15fc93e53b9a7362d5a7adcd2d1eb5141e3108506a76f10bc2e053b5a32a4ece24b8491162d4ec61c08bcaa75f427c77783ab212d330e1ef8cc2a75b0e0c5824b6387060e045b153ab843213ea3c4c617232a124424b878921e14ea65b78664a74f048c5bc8d228f1320f41838b16822f045c3c48308995f0bac30986e7201e081c65752d985da045c96c8aa8a11f423c35e9078832b2aa40ca53a597ae0d6a4fac9f5032d4e8e2148a76a74316344fb4b8b971629c20cad0d3005206529cfc1b923850b7e14482dea6a34d44654539d86b64ca654181b5029535961038d64946b1f4c4a745a38c0217d42d1932893e328d44f841af835e06340a2537782da4dda9cac16d07914dbe61a87fc987b0bac9b78ca88c3318649ca4c339866133461e539b95fa0c345364bef84b20bac5f7489f865606c444f8304a733030c8ae52fb85d609649cc92fb0d0d4e6617582590f6e0cba9cbc34710614e5630d8b2ca72700ac86953919986335a9c7c58522354aa608e92a8a1bb43740c8538d893a01929c5caf5061a29923e1c0cf068e1f0a9c4c40307154e1e24b8b1ca70b0d1c8ae53838132103a9c0c04d00a2065a9bfc0cf26fb030c16c537b89b613ea353c1b10d4d10fe21f80d0a6bb18ec9ae53798c7643029bbcfb906814a1e1ab84f098ab00b400d820c983f31146388cef183d27c64f88c54a3df05240a58045224543e60a292b30745330e22a91ee930f1bdc4c348ed8af616942e94389837e23b2095ccc30f5d)) (q (ReplayFast.packedGroup 6 0x3dc1ad40b18d1a271202ac055049a09fc61f80cb016109fe02a824d011e09fc2b28bc10196321c6288813185909fe0478c730945093611f8054838f19946288c2d089e4f32057c7ef251a30b202ad39d00aa0c240578055228a0bb404781351d8e268a057c55706b60cdc04784a1021612146158773276a306202ac0af00aa071c10fcb97072107ee3dc8c2c838f071c057838b02ba44c20e3c0af00aa1a5c2a885570722142c016820d23f2071c5d840af890a07ec31384a306b60a9419b80af05b203ac6d384fa815f02bc27941fb83d6023c0fd8c51185a301c64341fb815e023c2508e25189d03de19b8c47185502be05785570aa2188c25092dd0c26449c8be8ccf05d61f0c343805106b62fbc6af850d1fd21b845d39128815f15442ab80af0c460824309863b22fa333c175811306b630f42868603068e116c1a18682815f155c8fc84a101ee18fc31c835b015e491478b81d188260e8207bc5570aa247e410480f703a207e699d830483a3184c180827e81ef188c07b83050bfe15140e3c2b70b6103de089835b054a0d4c9088967018e1432057d2c1234e112a047c08f015e0a5c184811f01ce1e2415840af811e1e24047821f038e0c2408f914505da0d5409a80af1d8e0e2c93589b306b640847c58efb06561b947ff40af8612047c8a282ed05de0b842fd82590c4e181c1aa861305ee04d476381f909ca0d6c634913102060aac19582a51c2a1d5486980e301d60d7488885a30c320c7c783837d226a0f348438e99015e253c1d7866d23ba471c8469077200a03dc0e841f99c36128c78c902f20c241e49948f39214e19ac32c8214838f032c047419b86261af436f8e8b0d3a3a7a05cc0b91d7102be0cd81fb006a07340fc8571038e19b4057806e83f70c4c35e85751eaa19c46e9419b8336270401a81c703f207ec1268f2f083e1b947af41c78d6e15c42b9866d038e10da25fc3130d7a1b7c7728edd0cb245021a0c613199e0bac7eb42299daa08a418943179ed23e142ae8f8c84533b8c32f86af0dbe47ac80e84c110aa0ed47ed421f843e1e24047421f811e032c1ad82a513ba014410f820d05b2069c01680eb1cde0e440078f06843f13cc065c6270f12155a047c0cb0612096410f8143011e0d6c92a91c2811f032c8a28309023e087c12c80e70562050c04783411c3608ac2fa85fb0c020d5430982f7057608e4961908e843f0d54065808f04b20c2408f914505da0d0417b8e810456091418b82bb059a0b0425f865f0aea08a405186af0ce23a1411585ff0bea0d54272835b2386484410f819904a63abc1e64e818612042c8a282ed273a121409a8ec71d01032e74e820704063a241ad8297046a27748a58301273a0d541ad89dd09ca0bdc11583170cbe1abc1a0808f027e032c64585ab20623f4478f80db2039032e1ad82cd01460d04755834101953aae89c8eaa8197057415d84e504560d5430982f70a163a9c06583691d57484429f40cb804e0c5c2ba86710cbe1abc0658eab0b62094c34283cd03323abe6e981c71ea13aae2d8853e9d4f4b9c2a04e9d852e0d6c15289dd00a20d04279820d05b200b4075839122723c1a744c08f052e3a12740c9c70b3a2792737c20d05b200b46948ede89e70574309828b0c85032e78382530a6a032c1e643419d02023c1a080b18582359416680a30476090c2a7822b06aa0bdc18b85750ce2197c35791450bfe17d412c8e8509ca0d6c44f8103242239bc2a280b11ba61a5c2794e8589464e72740c23f06811b2636483088683023c2ab427f8a5a4b9a0ebc14b266a2a0a047c355011e05fc1a083650bea451418280511c4a075c2d58c3f06b6491415286e104fe310481e92c70799310618f8f0684ff01442d582f704fe452c620427f85ee09fc620c0cb224a0e441b5894f1d0200c474240cb9e0e094c74080cb18813a06118906520fa157483946e1854a110c96080eb23860b643418e43200505fe14b817e8683023c1a0855086db03c438a836b1da239d40e6822d062e1b8436f857123d607e401d836c9ceb3b04764855d1d751c5673c89c525d21d7c0e6822d03f21c5418b475f9d7e3b0c1d38ebc81e339ac1b5875f1d0a0c5c01880350dbe3d540788f529cd73b54742803109e700d427949c59d563b4a1a0c35b24220d0205cce891d3a3b2c73a80b91d5d270681a83af20710d067358309228a180404785f50c2617ec1ad82ab023e30fc2ff825924761a5c1a091268ebf08cc118903f2066157481b4341a28a17d430985ff0c0217ec91d8253245a0cac2b2848506aa0bdc138933323160d043af89d1138a3f047628ed08ebf1d7c7688ea71dfa270411692008ebf1634740803504660c5c37085750ae219c43af91cf20213a0682b83b520bd39ae1ad89dd023e044c740808f1cd602fc163850d034e08340168d2911c93aae76683a71d9d39ae908808f13ba044c7408301054a0b641048623234a3aac2fb8e6b1e2d3aae15286230c264b9c5d8850d018e333c1a94e9780b639e40ce8efd1da23a9c1f383a7007a422487f8f0893bb4a7c18249c1938a10cc4ee838313813a060478550801b3a0474b8eab1e2a3c2478e80d900193b667858ed584621a3634683b5075e41a2346c68d20dd39e673b8e7d074e39e2744ce751da603647448e9d1d9e003476a4ed19db23b4276dcc3f2665) (q (ReplayFast.packedGroup 6 0x107e31b911a882f15ec55a836686ef00ac1bb43e7819e030c16d417382e61ff21efc52b08e50f366478e4f19110e769119291005d0e4e17583310202052a1bbc3db25090db63dc8c0b128e30549858b7086bb16cc0f0435387ae1c9a1a1c50f07250cae6118ddd18c507d622781f4862f44942a14313982e0dfc5f3430187020e0c50c42ad87020e0c5e241d18c7218fc31b8005170a0742155c6171f3509fe1c58f0684cf333c61e4231a2ce13fa10fc4a91e1908362a186c7038d075e3d48c96820b075c08283ab076a42620ebd0931dce0ebc848417f82fe3a520e3c459038e0edc1d98f12838f3bec1dc90bc81e310bc4da400d801a03c414b8308801b046c00641a783724d5a0cdc38322a103c6006811b01e105fe7e683b51f8d041677483a71dd50036455800c81b715ec2d28e8c80a3090c11c91fa801b0034082805101b60c248a2814302fe0964176928f04560d5417b8243047230246898e1b211d0416160805081b70a5c00640b1810a0f5c0ca400d80a20b3c02880db251e003416680b1048a2ee49ce84a31f6a0d6c0cd810481634e7400680db04b202c425181a706b502c606d80b10ac9069e7da91c30337456c0dc84fa8163036c184813f00a208ec1608d65059a028c12c914505da30249478aa90456003417b8edb24060d6c195831f0d86189c1aa91e1071602c4735819a81b7014416780da820b0abc06840db80a208d416680db1aca00343098fb506b603c41c5811306024a3c08284471881041608786371d4e17cc2238f0704a614c41c986ff1ab1036e11f805181960142047d0e917fa30bc47c8c7e80a3023c006857b0c6e0d54309805101e2047c06d914504b20b241ad86010bea17fc1768e15113e0b4c09a91bb21a63ed40518ec706d6075a06dc08f00a203c4089811f001a15ec164835b01b617242d2831f038e04140d341c781064e146ac41a78dc614441064105a07a3c1a07ecf1b046241ea028c00d011e15ec028914504b217fc17682c90b8e302423940518af603c416485c700a2044c06dd1f503c1023e047800d06aa4514184825905da047c06d81351d8e3ed41ad838b24d626cc44f819c81b7155c0478259001a088489340b98afe39041eb927a811f036c667800d19520144089810f011e094c9698ca900a20bac309923d034e0e4c0e3831e811f036c667800d19520144089810f011e0bac91e9397066a400c968838b22c23c1a047c0db05d6003431b855906aa184c17b85570aa214742848623195248f4301805101fa403c4189397066a04140e18173234a3a3c61f80b9094a3fa422d80ab088644e404783e7043e093677c91d51e09087e10f8229a75a2c3210fc79f1de20e74779408f811e02c20fcc2ad04cd036e06d800c83c311cc1cf8085021d036e89386370c261e1a05cc5090afe1bec344837707c101560298390801b015405c800d00aa184c07880db023e451417685fb06aa0b24167835b05a604d419580a31d8e1be41c581d7936606768108fff1f161b9477d40db80aa03c416780da81e327741ad40db80aa0b240eb861300aa036c00682c91a32078407880510339078621d85cf0c8618e41d08f1681e3015400682c91a320c04028861303c203c40e3c253227214d478b837481e30154164800d00a2346430981c701e1078629f820d03b700b489c41c78b9e1724321853f04a63c5a06dc0db0945067618f80f081ef020406840db80aa003471283650bde0b24028831f01b603c610f8f0681b7184c384400d80aa003405cc29706120114167919e801b0154167800d228a17ec02a85cd18d100360fc805523f200342e682531e2e31a2047c2310d7a0c4c2ba86711ba63da41da8f6e801b01541648051043e0c048fc92450ba2171c2e6808f05ee3974251835b027e00342388c68801b02c4272805b05920afc3db83550d0e3cc470a80b9033a39e406d8eb301e245740dc937b001a1dec21040f181ae47ca06dc295053a3b9205cc0b1046208a435e80d501b63d1a047c05506aa184c17b8627187e151c047914504b20c242b286010bf617d417782ed1c2a042c08f848506b604fc0f0802f05920aac19582d30b8e1744051831f01e23cc41aa80f706fa0e2c91180b9164211b438f872b038e08b41188e9b1d763a1c7618ead082e067407982952431071e4e789df13ce276422784cb231902e61aa918b134602e411989c081ef02c45908e6b1cf21c543af8383045a1d044bd40f1863e042c31380f706d6071c078836d1cea16741168996838f03c476840f7816203c43af822d039a12fa047c05505924b7497b80550592023c90d854700a2083410f802d001e0b24028820d005a151c6be85d10b9a39743158b2101ee327463440f78c160b24028820d005a009408592dd0c263c5c42181da811f015404782c903ad023e04780f725ba4bda07bc0550a8e023c8fc81eb0c4e184c028835b027e083410f91f5005a17342e385d1248a44a41aa889f001e0bdc20983df038e3bf474b80f71b6e2d8a0e3ced9006200dc18b40f787ce2c32047c2c900ab0154047835505ee05fc057835b052e039c152914504b20c2498e815f008a050c158822b0486423a065c2970d91015602a8c3f06b62774085808f015e071a02ac08f00aa0ca45e086650a5e31446168d0b18f9015602a808f06ca38942fa83050216) (ReplayFast.packedGroup 6 0x19cc07f86031c0e1824184914502160b849e2852a820f023c9d3800d090a128408382b90c0625742e6418195e60cec56f4113811e041c9e08d65022607fc0c18181032a02fc22384fe85a312fc89e42ad8c020bbc2d1418383d610dc2ef8d570305044e006810707fa4f043048d650612451408581130c020b842d187a30e4605dc0c18497070624c42354183801a18242ad8657279105de1c5834b0cca03fc3019094820f023c250849d090a041c0f586650c0644f2083c08f0942127424286091aca0c248a2810b022618042d186650c060db2047c08f0306041c08fcbaf0b0217bc3624107820e023c0bb82ad169e003495e8d650306047c1fe85ab06960b440ff8be50a02093c5a08433163a124c854918f099a2302168d2bd0696184c18491450216044c30085fb0bea0bb41ce81e5049e2d043d1851f08661c8c33385b9163a23042498ddc855b3594083800d011e060c304919121fa1e8c339811f07fa0ab40f581ff1a0e14045748d5722d90ab6304855b0cae1e8c391867306124514085811305c20bb41ce93c9040f0e0c9e2411f820e05dc1568b4f001a4af40c184850696047c0ff820717ca1404168411f820e05dc1568b4f001a4af40c184850696184c18491450226047c30085fb0bea0bb41ce81e505a32d0421982d1049f182c6f0824f18410b464f8918e855b023c006818324060ab40f581ff040e140430487a30ce6341c5748572855b0034304855b0cae041c0c1848506124514089811f05c20bb41ce937d2791060e0478177020e0e2c15681eb05a23f641fe844303062d0458e88f91619060e30487a30ce610dc683850512d631e45e5818317ed0b46006808f05a24af41808baf0bea0c140a186230a9a041c1c5834b063e4eba168c08f06022ebc2fa8305028612141568107001a2ebc311850d0c12464487e87a30ce617d4182810b03d60e2c1a5831325160c8460082d086430c7c08243138a861ef48b64301890a05dc15681eb020e00341a5844306420c4c1808b4f16820cac3d191910e4643f45ce8b8310cd0cae305874d1c110c8695e8301886e141489e937d27610ab60478107071605dc006834b0c260c248a2811f0c0217ec17085f5015607945d7844306560ff428682ad169e2d04219904921423dec840827310650ab6221860906020ab41ae87a30a3e289c339866717962c8c190858b16d50d761808493055b1824297862d0f4619cc5a382ad0d123dd48d1909312ba0fa45fb4301a0963df4841830121290cae04791450bea2ebc221800d0612041c1c5834b02860c4c28681050bfe180412993cb001d0a8e15182448627480c0474177811e05dc08b81ff040e173c0588baf0be2105a08bc6370612451408f86010bea17fc08b4177811e1a1c0bb8fd907fa13a4007832b03fe081c86980810106008c0648df90626159c1ae44e9811e05dc1fe8687020e0e2c287831f0d3a1a34189c1eb011e3f6422183fd020e0e2c006834b09ba15cc72e82412156425c27483128d3b023c0bb85648d133a0c15691a317d10cae18491450226047c2ff82ed1bf200ba0bbc687011e041c1c5800d06561a240ff82071266434c0118e3f22724a449018baf02ed1a261c586888657023c343810707160034309802b0036143c3c580ab0656480c18f81770d1b0f6c22d837a82ef07ac221834b02ee15cc08281431b0a248a2b9c4370bae15ca195c00d06961a1c00d808f0c26041c3c5802b090a0c248a2810b0c02168c26e868d24060cac30586eb1c250cae3d191910e4643f460f8b8306551a3690185430c12464487e87a30ce614545e68b8322da4cb45e4468986124514089811f028617d42ff82ed005e2ebc6fc91390886152c7834687811e003408392030a19186615c8b568b9b30b45fd922118a10606015802703011676015818187b63ee4942408f8b3a07ac2e6808f030114061ce92230046434a047c5cd011e167410381ff0a0202c420b850f10ba434a280c5cd001a03fc083808f0b3a081c0ff81eb069614041c584210c6e07fc309841707e21c2414b8104811f16740f585cd011e06065ad8e4f16a1023e00685cd01fe1674083834b0b9e0e2c2218181011e4284849860315011406280850f086e236c86945cd820e17322e7c20703fe02c42be81f90a1e36a486941f98afa1c9c0fc83668b3b06048a282ed0bfe17d417085fb0c020c24085800d020e173c19485cd01fe18642958b5b0b3a386c979468386fe0e0c5fa4619801a03fc08f81130696105c08b8bb316a2180c70d90948c070e041c18bce8b9f06048a285ff0bea0b842fd86010612047c08385cd001a03fc19485cf0a561e8c3398b5b22422d422e7c00d065203fc1a581170716110c5a8808f230a424c3ba85c11799173670d86648b474a1404283db032916765c6832114a114ae2958a308303041c25141178c2602c42be91ba820f00341a581231fa60c140ff86010bea0bbc2ce919701fe1f3408b8b1106ee24cc0838a3309ba384c7fa8fab1efe06044a88abb12b10dde58883770f9e4a122cec12310162de22b9c609249a10dc2818c328a8718242ee91851b2a1ebc8b6453f81ea4bea295cc2d06422dc207ac63701e9143695e8ae92276140c28a9205275913ce8508eed075e426a180c273060112fe1c08228886f182492344218a92313488585a51871)))) (q (q (ReplayFast.packedGroup 6 0x4bec06280a3081a0df465781fb0c2a04f43d7864d02ff16341e6413d8ea2146c7a58c2481a7003402880bd1a3a184c067853e811f02c40288ccf26a20964006810501a60a5c047410580560bac0b9845b09c20f12069c0511952050c24280b1017a042c12c81eb199e4d4401691751a3a0bac6b2800d019e30d49bb92fb0afa4784287858901a617cc30a837b06fa128c311862b26021724082846d0e4a1c7c2cc90fd0c9a27c43838c32820b1bac55f40d380a2333c9a88d1d017a02c48ba82eb195246cc31d861306de10342518baf258102c605e8051199e4d440158d1d05d6359400680b107aa4bec0678172817b014468e8ccf26a20bac31d800d0c2606041b88375032a02f431a80d3027a1892069c05122ea06040ca80bd04b2359414b9161041902f60828181032a0144175863b0c26333c9a883750c2a0dcc1b88ca922ea3474006822b0942050c09f81830a6214cc09e8485071600ac1f387fd02e60f149538cb70b0e0d0c05e8d2701a6465408b817f1df641b48dc9096832b0144175863b0c26333c9a883750a5a0c7a0c1c4a10c4906060288259052e014404781810306014465491750c76184c0a1870904fd06060828183022601448ba838b04b207ac65486130482060472e863b0b95060608584850301060e0289175071604146548d650306333c9a8802b005a3474175800d0c2606a40eb8071088e36ac0ca90bd075a42ca0d4c63b02863c1c321915b09ea161c72981728307014411f8258820b014468e800d0c26041415e878b25f506060c0818308da1c9431785990f2e460428d8b5083032c1458e90f3164904f688582bd25f504160288d1d04b207ac6549175020a060418f8443071609fc0a1813d088636ac2498489032a2f4c500842f217904f6221838b1b5604f40cac3b30752432a0c0cd1d04b2090418f844322ea0e2c72e91751952042c12c81eb090a06043dc813d940604f459141818302060e1c1837f161906065828381163904f65828b1d1636246c04584311f4d041602891751952333c9a882eb0c76184c082854b0c460ff41c5844306ea041e0a18f06820b014412c91750716110c2518e1b047e0a5c22c40bd88b64cdc131939501a1023e994839280a3023c6a480510bf644c205cceef21460ebc84f4051811e080c0288565001a023c1018fd3244a35242fa8051175e02f490180b908860e2c1a58143064102f6250856481734af40c08ae90c120e0c7d640a58b1a30ba028c08f1a9217ec898808f058a023c912810b04063f4c006834b071602f402882b9022e02942a78c8b0b56430a052cd4905da080c6b282f70a3a411c138822b056a49ac1378f7520fe00ec0e781f70d6615c432c866d22e6374c833815f1dcd0146006808f04063f4c912810b017a0e2c05284e51a920bb41a58d650afe36bc0ca818326e2041c9b880b90afe042c05e838b06960b0c09e876f06e201442238104827b0ca42c48206820f09c42a782c30546413c7fb90971dae04f40208f81203606a495140b98afe17fc2fa860101721dbc1b88545047614ea05cd26b058615fc93d810b017a0e2c2728271069602e42d4837b033214a423a824502864ecc84a8f7d2096368c80c80410ea5029604782c5011e3524052800d1aca0bb428082031fa64894085834b017a041c15c84a31c36137451990a4820f003404782031fa648946b280a51a9216146d78195058617fc058835323c2112c08386972256042c05e834b00a2386c25184f2840f46148ff8b5c82ef332c3ba41078502103205ed2bd01fe06040bb838308da1c9431785990f2e18a42eb8514814b023c1018fd31a920bb4006834b1aca02f415c80a501fe0e2c2218107022f180c3418c24820f424c8748815202d02f60478d490afe17ec634408f811e02f4083811389423f62083c0bd011e00341a58613020e1be421d81170b0218e400282b90ef603fc4878138820f023c083800d011e044c6b280ab274e0ca43d186730a1a0e2c1a581ff0c06468c7ba8bf914ae022c4b741ffa7661992089c00d011e4e9c05e842105a215241c5800d057203fc04793a70696180c84b40bd811e02f408b93a7001a044c0ff84a10aca07ac5f2834b040e4af412787a30cee141a103ce4f227a10dc1c18503184d07fe00682b906520ab208bd3a71aca02c46f58117032a07fc28781f88227023c180800d017a044c15c808f16a24e9c19487a30e4619cc15c80ff040e07ac7278c2d15a23142103c3290612451408582e1040e14aa089cd650162142408b81ff03f102f604793a7001a0d2c05e92bd0626044c25085650c6a09041c5832b1c1a32f41db8dfc8657464487e800d257a2d2c5c18b4e8627023c089830189420ff2168c2b916a1044e05e808f020f4e9c58e81070cca2d42083c489092e312a05ec08f274e00340838113017a0b442b281eb0c121e8c727913d0ce60e0c5e542d185721824156cc8b01fe464487e8d5d0c31060e2ce8194817b044c0838d65011e4e9c1c580bd0aca45c40f585f30be238fc18f819506f60f04304852f227a10dc3168bcd0a063a0c5e440bd811e4e9c05e81eb05a105de07f8497030102f600681130a9e023c9d3838b020e3594055834b0612451417682ad05464dc40bb8071027a14342239097076602f2089c107011e4e9c006811307fa182415c87a30e46) (q (ReplayFast.packedGroup 6 0x11bc9808367083e162424585bb0dd107765c985f303d22e541238279097d069e2be8097032218441d18c5d06fa3c049868367083e16a4312416782ca02ec08e81910202052424286170026059c1be83a326be0d6a0b3c6290f1e1d4453f851b12a629ba0b2c0bb27520d6c9b18337090a05946d3895e82cb4ea405d835b1b3a13cc0b2801f02220d1c28b810f0a56138c20b4165a75202ec9b1848506b640ec9af81b9034e042c27d81650852059c8c0878f0e4214cc0ee41679a964602088c167022206420b2d1c3223206e40b24535929a0d32299c7210dae4ef21d1c19118ba0e8a298c03725d914b62f788fa8a57478469d8265005d08962d4822489e7046404e44c587b21362112cd3b044a0342190c0a1032627d488e8d9d08f20c840d98d4e86432dfc9d242f9805a1e42151c4f318d5040e1ec9390817702ec08180510c2e0a8c081805101764e9c5db83212301040e33280bb09224e2a05dc00d0a5a040c29586170c121e8c8c891950ce6121498d80bb0c12393c17c84c48a5b19942958491107a17e2081c103035214ae3328b6f0cca14ac24286171a2620dc91b88528a574ea40818deb0cca12146894529859a149637f835a8a1b392c28645178afa32dc1ad85eb231114365b08a6e8a1718240f99106873b0984630835300fe027c690839d1eb5141e13081828a03377c1b944f384ca3d6a25fca07141a29f450244798c6e16146f586430bda0c4a1b9c58507b24cf42f585e9078a0f243ee81b30b4e4b6c21f93828627213c163c2c70dfd077655e81dd15450c062c482471a75040e0818051060200349058af083bb0e0c189410382060c0406c81eb21162c2a081c301220a040c1b98301162603640f58a3b0eea11e40ee85df086d11e689684290b81077606c81eb0c0e13cc0ee410386020b3c081437394c20c0606c81eb247d0366313837300a20c0406c8fb686e70c0423c830d06e62aaa23cc0d906022ea41b9c4910cc90d0e1c2846a860303641a1830111450d0e06c862700a225d41a1847919290d0e02880d90c4e12fc4ba8343061a189c0288c8d0572181c41391850f4614bc9cd87750ce618b4284838106e61f5c2bf89fe868703643138051191a181c8c2877500a20d0a279c919021a2c1225fc0d90c4e01444ba82b90c0e12fc88585a50a92306c47683c102be10a4279825d070a1a3a279c49d09d304f427c44bf8c4e01449dc86270933209c4ba4479893243ca23ac5030ce619dc2928d0682072984187899481b311d4081800d01b2199223ac10308ea199424c890488eb0b04332849908ea1994081849117a511d6332849902062824303851f0b3229ec332810300a24c6a231cd8108f21ffa220c5030da1040e0818459001a110222dcb9914d51106220836f88b60c3c4ca836f132d116e531836f14c11106081844108b312748968d1b057e04f2220c441163a0dbc5864441858211046518b05140607cc91f444180a2110454e836f1519110622080510582181c6518a87120e27bc2178fa48883040c0288aa306de2a4a15fc0e9088d040e167835b057e0cdc33284851b5a13f48f781b52386040c22043538a1e0d4a210c45720d5107e31b91ba882f36749ac440d9c5a394a0d1c1a318ed0fa630f919c873b038c941439381061bfc109420d8326065c07d8bd6809f098493e804f041a005c00d8cbf06f617fc40e8bac86f70f7496943758c220f1a1b7c49706fe0dba1b9ce33241e16246f34371a1d60c3498d436f8c0e46143c7916b0c510db65ea89db16c90d762278d96869f4e4466b87c706d6330a1a4c49d1a364e4427140af828602ba1a1d3b714c10d06931899c81b34c6c18790ec81230364048432b8b86374a027d27d009e3182194c3d926010c8624b82de8627125c8e94301801a01447e98ca305bf265c1888af285a3186c3fc404d809a359a161c72d1aed0ad608d8309032e0ab602682de855707bc21b42a3a1de465213fca3d01162f62137cc1d070a2fb2131c219081d093e13093be848b187c30e8c44820b0e6c08242418c121ac2106d27d00963182101c0150405081e2e58e5c8407009c1c88cc683f70d3c1a483e2839f073c94941f7805e0f6c97741cf8bfa32ca0d4c57d083d06561d292350d3504960b5936f0249060e19792b106a106060758743237a0b6a0bfc49f1fb105ce988874a827b2a6c541405180a2046c5278191020208f40a241058a06148c671851681a7152c6b440bd8a3e1ee46c8859908c502c628792e106a502be0708196811f0a9c16d407187060aaa028c00d0c2635940288ccf05d634749a88259005602f4058807106d20dcc04780f525f6031406780a302e610341e284f5052e2a0a047c00d00a2347405880bd199e4d4403882eb0c76184c1ba8105019e4bec8f08535063d01c605880bd00a2333c9a8802b05d63594006937901a605cc09d845b078a023c038818123c2096405786350482052a057c00d0572333c9a882eb0c76184c05786250a9e322c1b790d721ca0ea486140af8992333c9a8845b1952042c12c81eb005a45d4285834106f618541be813d0f5e19340c1817f015d060e0bf81fa8303196c030832e80e301c40a5408f817a023c0588051199e4d44006802b05d6034c0b9845b078a13249bc8ca9021609640f591751a3a18ec6b28613090a128427a80f50572) (ReplayFast.packedGroup 6 0x46bc2e8815c801700b409a801b01d218e42fb85ef0c6e00ac01680211e2e002c8a38bb3063a15140ad91af075203ac225815d037612842aa40218c7218dc9088cd31a520014153802083a3475c00140e98c7604dc15880e92352074213dc4a11c3209ec31a43278c161ada13dc6230aa109ae250936284c715fc92581df1d2507664d8833b135506a6009826a81a3059415c40cda7020764108805123e9026624788fe812f393c5ad404d90ba0f640268b5d22162d5c04c8a13012e2d44281877b019a0904592837d08aa436204bc097164a2d44066c099142601345ae83d922162d5c281877b0dbd025e04b8099142601345ae83d922162d5c804837d16a2140c3bd8240813301345ae885d06e5025e0268b5d0afa217431b8c6914e60dcc50980d1012e2d240b38aef05c60f640268b5d22162d5c5a885030c3a1dec51d8e2f04821d1c226837d08c240b204bc3d9009a2d748858b570afa18dc28091bf073a2ccc51f8c6914260df47d4816714e62c94577844f16a21c1c2818d970e9d01362db804d125602641ec857d10ba18dc32180cd0bd2136c231809681a3446c59240998ebe2d245a881a924522c92026cb5d16a201345a4875f013244ec068837d23462d5c28480608257150c6c040d1a2122dfc0d984c907b215f442e91571ace10a407280d1064e45545ab409988aa2c9459984d1090e27dc09587b506fa18f44b89156809b0f6442e863708e6142488592d116ba0dd40ec8099078a17ac2f9860108ba3ee4698804c813311cc1ec910b16ba0dd40f5850925a2091c96585890afa0c9c42e84db0ede16a413187af010e0264337827b142511ce0bd839d07b215f498085e9196d0e761ec857d08761404998840e86eb11cc5a8860906ea2c0c1ce80ff0ab62bbc32b847914e64c7c36a814f02aa091c97a8b3e88f34d94239437596a218242be863706ea31a4592847914e6043457787a322be4bfc0f882c1134d11ce509857d0a1218dc6348a730c1a147c3338b510a16091c4ab84728f5330d427143018b7a0c04883479f975a17fc96947918a0a440c4c487388f13113c24491e28f0f17b419a477d88e22cfc0aa8d6a8ef707cc0f78a730eef01444d3470783e61c1a3b9c3c107911dbe26489650c9903367d48b2509f64d3c4af842916b62d745a8838301991d7e2c4858d0b222d6c9938b5684ef07cc13b8d508ebb033c3ae447b9f7a11ea3aec0c305b91d5614582d68307060c15288308ea71a142a2446d8c1211b229dc60d15810dfe1bf853a849b21a412683af076a42c23a6c63926a91976268865c8b1712342c546fb89a210cc37d474b81ce4aca32ec61f0f8a397c32e4741891a319a387c31f219d173e68587b525e1162e53e86310b15168672a8db88a6712342e7442b892610aa278cd0b0b1614ca215c4d11a1614cc8a787b50e5a19d421a842b13ee08dc39087490b4233bc278810d0e1d1cce26886fa8e2b18342e146fb89de238c6c0458b8f6a19d43a4858a8def124c60143df8a1202a41ef46f3885a2fca374c42f18e91b96305860d15391b8e5d9840e8dc316342dd46df87060902127c50f18ae093a36cc45322251b4622784891b291b2630491908d8f04344e346c394620434480455f819a256c2af46bd8f620d5c64946b7890e14fa312c3850c491ace0f88e4e8d37124c34d46b183e2301a34ec4d10ef911d630e859108ea1ddc2dd469b87064404219870320ba0efa34bc4d10c3e2b5205ec60901791a3e7d88ad08d1b261c37b81ef13e51a263048383017904160f981048d0f0e0c5434683870616aa33bc6212242338c32e45e78702179c90246258c1244f43d182fd0ce61c8c9e246199fba22322e6c5030b99181e2448e368c07113c24489388bbb10bc80545d788660fa228ac3830a29173e2198c588a2f110c1c58516825704ac4fb45cd83e610da2e5c7470f5e162a2e1c5910b7916ce2c88db88b57124c2d1c61d2625167638f872121fa1d1c2c5c4d1250e08da28ac6090f461c8c28f85990a2a177440c458784a61b342084573a3461d443ba85678b2216ea2b2d1ed0a8749248d1453f8c3e134490387c88a7710b48a84533892614ae2278d108a2f045c25f84a31c3642e2286c43309a24552262c54f21bd12fe8748e4518fd122e8c890fd0f8901865bf87dd25a2442498881b300c111be24f83fc88db257489e8fad14de07cc52943298afa0ca2231cfb3043105f60be9298883f07cc20bc60912690e8e3a886d70fb61f5a1b8c13705620124209423384660caa1b7c37d1f350c8631b938e85470dc446142259b1a0e920f4c75d0f5e118a0eec2fd08d902761c880550139069e06b86f2812f15f420783670e4e025c030410f8bfa043c0b4910882cf15f431b9117098905960068111817604440b28d9d05920b045c585f906de0c842864165822202ec9d4811d177a1b64787810101361ccc0a24111817604441ad8d9d25520dbc16690f7036226da088c0bb02ca059c9dd811082cf160451591191c2a4e6408e82cf0322040487c411182ca02ec08e8bbd09e62c447248191012e059c0d381110546058c087852b068a08942d941a782ce15f40b280bb0c2e04740c8810102921214314878d0e561e54333878f0cde1d445de8145026e021c7248b1109e6184431381a715160584967810f052e090c11c81dd1e02))) (q (ReplayFast.packedGroup 6 0x12241cd844f0c1a140c0878383132a08bc17d84c68bc312241c1868e869f45c42fa863506b64ca40a4834f054a090c0738101036a005c99c82d926ce358c8f44595821605222c9cd6d0b9a2c8c256c2c914051176535810d12450d3e361835a818f117487882b91a3617e40638dd709c5048609e919b078604848914349a776346c89684e3069235fc1a7443d887a44b222ec0d1270d11261608a4c87bf2d541cd8b30860f0c140a282ef1005098e7dd85211f91008e09d80290046005c9c941cf96ae05949dc41bda47e2c2c24f9197193e4c142f98b430aa210542818a2b02161b6c57241a38346073c5859171165217cc2fa8623168606f496a8b35095a2d1c0e48c071635073e0d1860f245606f49828b42837b2b940d185031a0e1b6c3a7810b0c3a365c22684151652113c58d41a3893e2c6c6038b2882e7282c0b28a1281a713440698173091a388a0b9c0d307ca10c40ae85950b2613942db81730892073c0de84e1036606dc6ba81a31aa5073e272817301a60f942db8449086236620b9c0d307ca10c427284d10b6e39420aec48d08b9034e0ae80d3060e134430f81730c121a4c2c681cf17d62d6a0e7c0d302e61824268861f249a0cec349858d04c600340e7426390fe120c5d141cf82e61824268861f0d261634364926101a629bc79b8483164105ce0698433091a073c5a6415d8a1a034c268861f02ba1824349858d16a505766408433091a073a069c5e102ba05cc31187070a1215f418c8433091a11742c491e11a760d9c4729139229a0f7c069826282e714345a5860926162ce20aec5e10e0e16dc0bd831909ca0f640b983290bfa2dfc988844b044205720b9c3d90c1e15f431b85090c46018430084551fbe112c96081728bc31c1c2be86370a1a0c1c2728b570a1217841ec932700c216242f585f30c0211547ef8e1b085211722f0c4d10ea21d1c2f04751860e1cdc51d8de318c9175e24685d68e0f1344219848d09de1d1c51d8b0c8c37123462c45e18866283a2eec02900460e1c036439d873a2cca2dec02d23c21f7a2dcc433220243ea0bec17d21c1169e06f81a28af30e042ee4501899a46c226cc58910e1135e3a893c716ea146a256c45309aa45546c087af0ea21cdc25691a287ef12e41fb44798322065c080927888c70c2c03941f78c7207da04cc61b0131116e30d92368883116c451443f8e0e2b62107cb872342083a1a4d3bb06910f5625084ff09f204f489191ef002e200a1cfc58d14dd0dde0b28c9486b32674191caf9061629a20e9c55b0cae4c8c1918cbb09ae17840e98d1724e10c06306852e856b323417b805100e509fe4fc85ba84cf0e0c117424f84fe2542104ccd9040338e41d58e2683d3409481083ab1d6d073e2c6845c82ab0554509416f8b2211042bc85b8821f2b4444b92048207108400790cf09ba11540498061246a043c081416d870a140c8d18e0b0ea207a2094c1f1243903362318a72813f27ac4bf897703e6267a049c581019a024c04f863918d224441ea8ef70251024e2c083d9039e4bd496f839f02de05b42d392db087e024a0aac77b16a104a63c38642819b18e42c0809f07b2033432188dd0bda30d41988d3f05a61ff2066c6390976190c3098910813f160431c86430b0217ac9ca83c5013e0334207409f8bd60f149ca809f019b10ec270409f8bd6136404f85812661027e2c0863924be190a04bc58d0b0a1402039cb5114e60334509812900e62bbc17582591952099c0f5824f012d01ce006860910ba05545ae8209162a16141008b251e961dbc28f8cf30eea0df43bc84290b7601cc2098b5b0b12027c1eb825f21a50826304897882ab2c0c094892b0632182442e82b5162a46449308301164a048c7e983050412180417082ef15520c8c1bb8155167d0c061c2876e856b0c641a580ff025224ac30993470efa1be2094c11b195a0ad2066c9a704e203345ae8475127e2d5c5ad8509060224ac09485bd16490c0649f8b5b0ef6182423c8301162903363bd8609019a24ac3de8b251156048c8ba8b0301fe0d6489e81bf06fa48e45a447bd8ef6355a066c77b04e2293c727843716b6140c0668b568b7b1dec30485bd227a441c2c48385048e34ec58a47b7809a2cfa3daca6500a22662318cafd0b562bd2241c61f09a2113c243860b0f92030462c852f0d2649340cf80df0c62106c14f92b909051dbe304913d0a5e37240f5862f1c211d7e0c992e50d7f039435f4707959a0446088862719191b9608787dc8dbf182488946b78c4e1ada36ac9290b2224920c1d137030501161588017008a1b0e36081488d6f02ec7db45f789121a3a2d4c35b054a0b62062c0c5054e2e3a2afc32d173515569ba84dc852715b41494543a0ea0382283cd351a66190a280c50501423c84214855e894b183c915445b8222116a23dc48906e907de31d87a5233105be0b781f688f318249b64473870631b2159c507109e0acc43840cd819a313218bc61f0b1a2a420e3c317038d060e175818288c724ac0868b2488c311ec7df445d89a2464c4fb439d861e29921bad38b16650dce30486e4863b0d6c0dc8d9d136d07b625284dc83772fe46c08bfc82bb15f48ed415b8d8627f2074c20b1b8200864be802103da1c144fe402193ca07b4528400b803600b4074800b026a3c5c31c8637003600ac01691471766) (q (ReplayFast.packedGroup 6 0x32ec4324283a2d201e403e8b7283c701f403b87a103c61c448b488ac83ef05ac0fb842d00f201f403b807b050622044398cbb07e618b4378428380f201f403b807b0f421c4493081e310de32ec43f41f780f201f403d88751122223c5c087690eda221432b816b1976217a000c18d0c1e0f1c0fb8643051e0c2400040658c1e01e403e807b00ca08840fb86c505060a3c14383291fd6063411081f705650ca611081f72512496c9a942838c1e08840fb913305063cc484e832907424272141c22103ee0a0c36242b386120aca194c4bb11c10bd67b28fa30a423e4a125c7a50a6907de03e807700f618e4019824b19e207dc67e424b80662e1c31c80a10496157c1d08004849700cc35c807d00f635146f6824b265637d2032c07d00ee01ec032803305d233c46f691d7265613ea032c6c505ea01942508197080e13fa032c4a105664c1c1c5834f01c2183c194831b00ca13fc95d8ae0869f0bd40cb4329a4b213fa17ac11b05650aae155885b05bf128402241f7929a07da168c47100650ace00086c485570aac15982d111620acc15582d105ea01f403c88c705be22943c287390cea1c8c24387d309620e9c96242f585560acc16884cd118d0b7e15582b305a222ac41188c700f201f45b9863306010b46006883f008a127c000860f05a21cfc32b82f51e6e44a416f42f585a21ce43918811101a114c40c881685bf0b4439c872310c2114440c886a85a301e403e878521ea224a159c2ab119e22d4454804500f201f435a87390e46127c58d8ad111910aae42d800d0547183c0008cb683c701f403b807b0f422df45c041278592075a04cc2eb056501c60b282a30132059402882df092e02ec52781eb01320594028807105bd02660b286170176026402887a710b243bc0f5836e813302ec313816501a215641bb8375091e134457691810b121e5c31e82ab18be44140938099101e4a443724099891e46043cb863d09a2317c3c6872b15da1eac14f8617258a026453e81e3073215da155c48f23021e5c31e878d0e561e3c39b8aed09a21eac14f86170c4e113422a82d10902203c212929922a6169c66d422f932e152c58f42078f361eea0ebc083010a03246e141bd8c764b620a3c14716a105be16288d282db26c447981bf13c1043e28182aa820b28f40b28a3682033ca423e8f9281f31154271409f8c422682032c20703ad0116006804514ca18d404f800d0a9a01140828065260a03e43e8898b073605b453484d10cba12342f38a6f1302040c060898281f3027c0068045020a0b24535850313d610da04fc00d008a29ac04f8045020a299407c8a69073605bc8868429099213da07cc045020a1434532409f801a0114566810114de027c08286770cba29a407c8aa282030114080800d15990406006804502023fcc549809f008a29a42f38104813f01140068ab0808b043c04f8045045e4c145988b23169e0f7c2448383063e42ba087c0450d9d027e16482f70c6a1534105809f021e05b4082930516560bd45a0410f82da18d42a682f7020a019498282c90416043c0de841f03e2281417ac39b091a0c7c82d41bd837a371c50441bd83e21d5c31781bd16522b4458d410f8a9a0b2420f8976808b043c31a854d0089043e17a822f05ee041403291710be24c148928c490736043c1a78faf06ba31d43f1865d219e321498884dd08960ca437990c686bb4d8c07c92b6869f3124246848918ea03e461142f5820a140c1be8dc8845f1c54082410f8bba0bd2082d30500ca0414087822f1fb20d3c1ae83d0882f0cdc2eb43d1858229521aed305020a043c1178fd900ca0d3c1ae860d0866186c1608a3886bb0b04523434f869e107c638434f8c1a107c6228533190508be98289a1020a01949828b4b03e2105a087c10f01f303e48b885f3074a18d4397814a821f043c0b6c6350a9a0f52087c10f260a2d52080c101027a18d412183d4821f043c2cc92170209043e08791710bea30dc689410f8b6e4d8c082806522e24c1458f810f169624943068417083e07c4117862502d908be2f892e3065228e450a930b148105b64dc82c1143d043e30a8b4b021e4b8c0b6862517ed05b693b8b0e821f0bdc2368417083e1b242898a3906ba2852082c00d020903e68b885f3261e03e40db8100820b4c140829305001a2b24006810f0c121a5c534410f821e4c1455688ab1809043e982810f001a2ab2087c00d00ca043c6878a68821f4c14082c81b1a250406982863509fa0f449ce404586b64e74073804480cb01941a78101021e0434494891d260a1b5411791710bea042c182845d0c2a05b448c92e3020a23d2087c22f021e040458e860d0b9a396450181f10582265a1a7c10b00ca0d3a117c10f020201940859305163e04341a78924821f45c42f9810b082904068b8810b0be610548b885f502160c14531930522e217d41828a6d14ca242c5354065a2e217d408583050c2a4c1431a854d00ca2994536897f14d60e6c4b985e114c501960858973260a043c58b8b1f163a04040328b1b09a2164a080c10f163a4c1458f8b17021645c42f7860f160a0e2c1c085e716364d8c48d8595020205342a18f34821f18d42a691710bde13b40878999160e08bc595410f8c6a15348b88615260a043c4d08b4b161e08be0f8923e821f04340878923161a4d8c1bf8b40821f) (ReplayFast.packedGroup 6 0x40b2884a80030004155882a800300243f48047000e01e403b807b00a60144032800104f21b4c32385e30efe1e6c53488bd163611bc03a400180ca014c0288007000201f44048a691042081c2a68fd90cc6121447b881080fb019442280470f361a94076807b00ee4854425406580a6001c032807700f609e4323877f09420ff403ac56707290196089885680a71f5402981ef1095014e03b807b04ea014c02386d30bc601e403b818680a7001c032807710ae45bc029884a80cb011c03b807b04ea1b4c2f1879b0d9643f40038357108a2e0c70c86230729014e1ca8503265d011e00087be801300242bf800700020b4436240338c1a4642004c0090066214403e807b17021dac3168887105d00ce003800105a200cc94488e68067001c00082d1251201f403d88a111ad0026003800105a24d52003c0070c122362003c9a900120aac44180010f9601e403b81890f36042c4678e67114a22f4003400980021f2c155888300f201dc46380090f36233c0c4810b008e00cc452404780f201f43c291690d922362004c07900fa1a7c8b48008806744b424e92391a461e0488f84f9038619fa004c4b308a622c2000c00110b5001e411805108c61f92000c2ab00ca000441f800700fa2114403883b099a183436c4007a2fe001a000c001000e004c15182eb0249001e412800710560d2c03e833b1c0a01e403d809a800f20ac1a58009000e130c264807900fa01dc03d882519760c9419d86f10bb23ccc31984b5008e413441f40099056001c261882500f201ec19d8074800f2094003807b00f2002430f83251055002643b800700f6014c19d834b2109001e000800900a6001c1ca803300ee01ec8b7834b1ece33ec80984eb210100ce415833b1049001e0008007001201e403d84d10c3a218c5248876800f14741f88053000e02541a5864b00f6404c6f08033210213ac056409580ee01ec7b585211ebe192c38e8f6680a7001c000860f00ee0ba40548293125a014c0d4824b019e05a425e81e50c4604ec1f88395012a0bd4059864b1ec214847bb40b39f063e54795847f1489025600082e9008e1b12029c007000215a417486c4800f000402982930002014c0548079016609b401681e711ca0e541f880b50186084c03c8ff9000e134404a40c3842602a403c80c30a42192c7f040c3842601e43258ff0816b401c7f18521200102ce029800100f201dc2b4856f01663cf401980b48167014c000807900ee02cc60482a101d62abc00c82db0a9a3cfc05bc3fb19cd02ce029856f0ad2000403c807701663cec05ad3432542174c2a692a48167014c2b78569000202a405988c90c1202b2059c07900ee13ac05980b52542174c2a692a51e5902d626888ae8167139c21880b5016621d426687dd10f102d63f687dd099a1fd2059c07700f609e4365866f21fa0a0c9a283db11ca172c1b640ad80f201ec43d8ae5013719a465d407586963f92029c07900f63fbc798800100f201ec7ea800909d63fb4019c3fb01ca1112004c07900ee01ec43d8ae50fee32ec37780ed04f1001e03c807d00f621ec57288cd197637342b140018002014c33f807700fa01ec7b680ad000e24b47bc400780fa014c03b8001000e01d47ce4007800201dc03e8053015a19fc3538f79006642b479380b31f32025423f8f8f063e01dc03e8009000e02d405b851d0a6e3d8c39e821c80eb02cc04d4053816602b4019800100a6030c798807700f633c403a86a71ece04c42768759256a03ec0b08100826301ec03b8f31215a3c8c7b891491ed611fc04a410189da0f5c0fe875c81f70d3401580fb195a0f72061c0ad06960004059813080a702cc0568033000201dc40f80530c460d2c1ca83f10492030c17a90ad03a5014e0568033103e183c0298add018634e48f2824b0c6e4c82061c0b3000201e403b8fe680a702b4019881f0f4a04049b3863709da478412f80c3000201d40b08197005e014c69541d383c60782080c0b3015a00cc0008077229244fc1ee802b03a642b45eb81e1012a078c7c98f89020207dc955887a83ef0a0c3a28ce483c7025403b864b1f2a11fc79541e180ee3dfc7bb8f2508fe22a426688a683a702cc056800100f201dc79e8f410c960d2c79940b380661372056c4a5015a00cc0598261074102ce01980011e62058c38d80b3074104c603b807b1ee63dc43258f66816701d4630826113da2104798856b02c60dec1f582f8815b000403b807d0cfe01ec7b6832d1ef2058c130803300ea245403b807d00f63db453a84df1f3a026e3258f98806718e49aa8032812b21dc19d8862806718e49448001032608840fb88448003000401980a1012a160c98c904d105e026c03c807d00ee02b445a8b1b0f0a0e1466f40ad8c1201f403b80ad24262252056c07900fa01dc5b9873b0b3e0fd41c28834813701e446488b7113a13348bb4095814209c405680b3016a02dc03c807d00f60acc42b8095013621ec44488b515ca32ec0e986f10baa21b204dc07900fa01dc03d82830e221e841478874812b00041598857012a026c050884500ea01e403d81e3175a15fc3cf826105e633ec0f08fed066604c47ea84eb1fdd078e03e81e3110a1da444742b38002028442282b310ae01e403d843305023fb2159ccfb07a63042147c85f110a362465d428380f201ec930828310f2))))) (q (q (q (ReplayFast.packedGroup 6 0x786308864101d60784101844683c317a42f284230ea5070e2f48641038503a6307861301d1074e6458e688387303415c41af888200820d1c3b51c4d06266ea8e5b0a4238c20c3ccb5198a148466e41698b22194a0b0c2f1268104c63db8b5a8253098c7e74125852a0a648084121a30a23da008c5e924dd00060008010821f000424140598002016207dc0010e19036e00092ac8187142406d40ad9692123459940a9a4822d5a03ec6c1028901e62198d2e80ef2a8411b407387021a1a026c07700fa01cc115804d015101ce11582f7001a01e403982b9015a030c08d8a4f11a20bbc176819703224e0409b81af1a720c1c20640c3801a1ada056c2f700e6003490486b680fb08ac1ea407984560f5403bc0c300ee02b40818079168e2c6c8b78b430c3a2d041c18b29230e17da03cc0c3015a040c07d807700f22c045798afb22de0e0c3184079818602b4081807900ee01f45918b4f01fa2cc203ec10322de01f45a58b2d163e03f6246859d15a101f6081807d0dee2c742788b2a80fb040c03e8e43104e2c1458382290b5501f60878a050d06280a03cc079015a030c03b810301fa2d1c58d916f168618745a08b29230e01f409040fd818602b4081807901f601dc26680fd16022c8c249845112822c4c5a78383103226b43928721078216643a3871319c213bc50893a3125103f603c80c3015a03ec8b7810301fa2cac58b9227165e18dc2bd8c6881fb123422980fd16962bf458f859d103103f630f848d073629f42c5873115e6099c57d40ad81f6030c31380ad00ee297c1918a7122de29b407e8a650b1601e207ed16f14da297c5358a65091a0e6c2f38a6101260c7c1a58a5d0676173c84d849f14c503ee0618627015a01dc006804514d229c424f916f14ca298c536868314d5030e115804d00e6030c115804d01f5030e0068440809b0c3c0264077845601dc0068441015a29cc04a80c280ef08ac03b910f01f73edc038807280ef01dc07e812501f5030e0618a68824b03f403b85b70456127c0818a6914be29ac3048d9f12060b5c08e838e8207232c8cb40fd81fa040c5a0919708ea188c5a14103891a2cac30491970c46170c59640fd81fa10cc2498b1d0c1233ca07ec07714d22d0458d83830edd03ee07d80c301fa2bec5958b1d0b9e1af44f18ae681fb10cc304869b0c362c5a061ca630d3629aa056c04d00ef0494081809500ee45bc056884716562c7403d8b4a815b0494081809500ee45bc022848503e20b240568a0d165a134406140ad8b9a1f9c502807b140501de0928103012a02b403b84d101f902b60568b4e80ef040c09282f700ee02540f880ad008a12145988b2301860dfc508874d1625040e092830b15f6040c58084750d362bf45f58af282070c2c09284e502522bec4978829105a45bc57e8af5091a0e6c03d865d0bce2bcc57f8af1093e040a094c12506162bec0f8812916021a6c579849f08aa0892094c30b024a2bec41684e50c1a45bc57e8af50cba140c2f384d1091a2bfc578809315b60b8c350844d089e0184579904104ad049608082f704560f541ac412189124c52080c045090a025425080fb963602d69be8b40809b0bdc115804d00ee443a056c60d19ed025624f8044809b2d440f886b316b6013491f8b1480ef01dc022822b00a601dc022822b088202542468489169202cc5924095845601dc022844100e602b459280950167346c090912c812b01dc022822b088201e45a484cb012a1374871409580ee01141158094815b08ac03b8045088202cc039407780f2121403b849f094202b45a08a6916362ca40f8838315a2068c39289210b3203ea056c0ad016a2cac07ecb310d362c5a05ac373099602d407e8cf7169d03f607e8cf7164503f62658a89244e04a45ac8ff3162503ee28c85df0e5102d65318a71151229aa056d16f015a132c05a8a6314da458c53540b5a2de02b4265845306e602d458f8b1d0a064634992872d05f61b5c25640b5a2de02b43588b4b108e01ea056cb2b165a299458b81f10706140c22889370a3101de11580ad016a01dc24280958aae0c3c5a8822b012a014c07d82c902e503ee03c84cb03e2030e3068c5911aa28ec21b83a7058502d611580ad061e1274592805301671ac45a840ad845602a6220807280ef08ac22080a9059201dc0108b51015a01dc054822b08822d241648021041601e402984cb09ba418a03bc0790942389494e807d00ed02a603c80a90942389494e807713e2274423a8c3280ef08ac8fe8076815308ac2208b5d045611045a8807303e202a45a480ad893a2c946038052815308ac0ea843325d6014a04dd1ad085e33b4392409586822d2203ec4cd09aa2ca203bd07b045a01dc831407980f201f459f8045166e003453381f1093e2c9c6038b1880fb01e4187800d14cd01ee000842a80f308ac57b831108c62cdc03d8b3500f2386203dc22b15ee0c44231807b22de2ce41858a6700fa17d459383050216048c35e8b1880fb2cdc8cb8b19070616ac593407b966e2bdc115831108c62cf423a8b390c4638648cb8b350d362c6203cc623167211d42f7860f167a209c37c8b0880ef0a5c07e40758882269a032c6c7131d014e1ce8998808f051c1c1825c801301442a4854d059e4ee2003ca951226022c4fe4001800e00041868311100e01443ea40079056) (ReplayFast.packedGroup 6 0x17607585ed0c1e45ec36e835505b606041f38743038603fc09d8d4680b700dc01a8db08083361c6c181251a7a086c6b04001808603ac11580150c22017411d85d124ea0a9c2118d4323a2456c1ad84e50b621c040dc86ff036205140588055000233e465083ab19e90006308915b0162015402d81990bd2496c8d981f902f6072c0008cc51b6a364c73d8d4c800302bc6588cc119aa329c655835f008203cc00040af8756372c6d8884d1b1d017668486990411010e1218239015e01746848043016d017630786110c8237046848ddb1c72391c34c805d039a0d8c71383a900820342057c239048603ac00a85e90bca190489c8253063e00b429e82a70b92350c1ad86fd0dfe3022049c039015e024c1218e56812702bc0128039009209c40498ccd1c620ec472b8e4d04760502057c0250072012413880af012649b401c8271004a0124057823b01de0506308860f0946121401c8271004a012407181411756028c00b9368828300e413880250092024c07185e90bca183c308861309f6132418e875b04ba051c1ba8545089e0e0c3ec81ce81df183c309939d09fe04f445c8c94815f190448780e1015e094c074d24f081502be11c82430bd217942a08e390486183c30886410c260eb473084a3028613ec283831d24ae01fe1cd93b8809318443208d0100fe33d41c58587081e33e41b583af07220124650407f876a34241218ca080730094138860f0c2200e403f80e901ce1cbc09b81ef19ea340408b83b301b202bc68240e984e2009401c809d0c1e184c06ac1af196102763088641004234041d783b519f233d42c3838a8043183c30980210c1e184c1d78093035e36d2049c0e30c82094c927840b23b2029a03fce571a1204dc9368cd9249e068a01cc27103e201fa012c039004a09c430780930aae154c2f2860f0c26234c0ef835b05a6030c1c9409384e200e403fc613088203a201cc02504e2024c0438039013a03bc71c807f06fa0352077c2a1002a19042c3913904a61a1418f802d22b6442c13440d58542183c320823b0ba2153c0f0915b0b0e10447209274813b0a8400a85e90bca190412182391c72161c89c8685063e00b48ad853d0b4a09a201cc093010e183c30886410072395c71c85870716389c1da81170766336406c80af1cc100e604980870c1e184432086130476090c01c8413013a333466083b307da045c668897501b2031e251831d09f502762f486411c3a094c38b836703b61f7a01cc0870c2219041c583e50b0e103c6628db51b9e0dac06a867b00aa19b469292530072364a049c22b0542021c3088641072e024c03480d507560ebc03f926d1c4236ec11d838b1baa103c33d836b0cd60e4432c8019243e062203fc2a1002a184432080eb013a01fc713409380be0e5c043860f0c22190404981e30076031c66c807f0472389c6ed83a906be0734068ce610946050c27a81410a0e398c6d28d5b034203bc000c47f0001031e07582a1002a18443208243013b174416d92750846456c1ad8e410e020d1c208814525c20152049c397054218443208083048633341d38cc10716103c1b580550722329400c925704d20e6c2b6800924e9020e30886411cae33641d38e27071601b494d80490dc501fe07582a1002a17a4308864107164a6c1fc8c0904d20d9c2928d42804b1904043861100fe0e2c2c3802501061d2c04983af013a09cc6e081f11b7502766fb81f11bdd024e65c82731961020e32080870c2201fc1c58587004a005430786130106121470d8d1308f60972041c0830c1e2d4404180c70c8218441c5858704e200542f680d1013a024c0fd92b1065e14a438d41fb8c2201b41c585eb24464a141c88d0d009249b495a92748127183c30985eb059e0af404981fa813b18441c5860f0c2617ac00f809d059e0af40fdc0ff06ea07ec70b839b00110276308838b0c8207f4207836b013907f600a860f0bd603ac8c183c5063a112c35584f501fe383a068c60f0c2212541be860f01a224e45ad40c78c8218441c5837d0bd2183c1a983e107b201541c883c1092a065c024814d090a031c6c880d18c1e184430988d51549031e3078611184a31945b4896916bd020e308838b0c2e020c1a98055032e02ec9c391948107184430b838b06fa17b432080c70572034416782bb169e18a43c787950e42199c2e084290866103c0fe836b09f60d6c96b8ef726f647a203fc0870c82084c03f85870106009203fc5e90c1e1844320811700fe009412983e10439020e10980870c820eac03f841303c609cc6fb80831971078e6e08cb10107090c0f8407f87520eac138860f0c22045c06c807f04e636f40578cb080ff37cc0578cb8804b36d41398de8802b1844309802501060054013807f0722078c10882070406084c67a42038c22190410180830bd202141f0860f022e08760638664842736c41398de4840f078c3088641010617a404283e10ff620043f986030fe1078e013913903c618443208203017e497c1488447047e08f493641e3802a020c012807f0ee217b461b8e1505a906266ea81892286396a0e9c1e30bd2179430780e924be0b7415380c503a507f63088b1b0fa630ea0fbc613088102f61c280bc83e3183c92e4021888200846dd41ef8c820dc20f3c60f142507961f393c30bd217940758423158e0b6a0f1d3730eb9)) (q (ReplayFast.packedGroup 6 0x2cdc01c8185009211bc0bf8b2706fa2cd459c85651679012638c860102121ea44704047967e01740b28b36808316242c880a88073010453380470082203c024803909423f6470c8623167a1c5459c4049966e01240368069009a2cd44cd8b2702fe03f458c406d808e2bda034cb3d166a01a448f8ae301a62c9a034c049123e2cd40348b3b167a0104533860d230a1ebc9d08b2680d30104533804715ee2cdc026899b0c1a485c29785990bc618bc0348e59167211bc5b38b1880d307ac17e81f30316281c0438c6080bb0104407405b80024c22024c049167d011e023804981762cda023cb3f008a12840208095166a011c54c8aa700922af4219819b156d012654c916f156e1a0c55c4047966a011c0248c311a160c02024c095181d011e04a8b19166a0e0c02680430f822524477807b24062552021c045090a04343dc404180a200e6026899a80571444014826505e20584968881c804b013403a402182220c0a00ac04d134900460dc83508013029461640018012183c00880010476499a000c0110002057c66c4011804a183c3098011002a0c7c0108e3900560b04082839b039e2932015c60f0c2601fc1ba40218012183c2e3854e802b004400080250c1e005411f82430a9232c402080090b12183c3088613191a051c12e8375089e0e0c24491c518de29cc17e827f08d1005600885e90bca183c30886130a822e541b48e27002a008416080468043000466c80e7001200943078173011d005601285e524be0b3c06182b903cd004600085e90bca004400a8b9519b2006c8cf40158012183c933401180120004307831f0aa638e466c81370106172489540098002183c30980110012154c66c8e6901ce0ac400c801b0446003c6ed8e390a4211045ab40098002002411d80208013004418f800904860044012860f0c2638e47348ddb0a424ee40e784488013004400085e90c1e190400a804306ce094c0c38cd90012153a00ac0110002183c5ab831f030d004600080250bca183c320851d005600e4115823f0476090c2a480111d2633746588cb504a607348a18cc90d76490c12a8cb9008600542c382810b7a44e2021c0250c1e0ae4020c2c102e500e601580010bca183c320861303e2155c92f820b00723a4c06a86130416183c073874b026e07bc02140398056183c2ab925f02be184c10580010c1e0352015c0010bd2179429e893d005600e466c40158002183c30880148073039c95f402b8002008611c8cd8802b0e2c08b8cc08003000432080390b0e493c12980410ec2184c01082c1002a0fac2f68281256244e401585eb250a17a41f0860f0c0a0ae407f83751576203a020c0010c82094c01c8587249e102c89c80870042184c03580408073008411580010c220e2c01c823f04761c5c385805b0dea012202dc6110716000401c870b159e094c32085e90e2e0d9c010823f0c1e0ed408b8e4d01b2031c15c40499c4236c46e58e2b01ba477a01cc611071600e48b08048807318441c5805d0042000412980250c1e497c167831f221600e415c8a31252a28f2010c0010bd2179401080eb03e244e418f802d00b6111c2e481350a79016e308860f0002008436681f100ba3984251831f01d6094c00a85e90bca46fc02d82d926fe031202dc001004244e40f8860f04a61844366805d1cc2128c8df86410b0e35c42f483e1005a0c7c07580150bca07dc0e98d4f026a334c29e40218002094c320802101d2161a010c0210c220e2c024c1a31cad008600082530c1e184432086130aae154c92f910b041600842c3838b008700e40d78cea8073009430786111432288c50e8a2108b6286a000c0250c1e184430980010072010c7188e1d07720e2c71c8e3507ca155c25185b724be171c272820b1c7a36d404e841b006a0242021c0390002009430786110c260ebc1d58e571c42155c1c5925f07ca082c04e82331b7500e600081f1009a00e2000c025002a183c1158039047e08ec0218db51b9e01242e8854f24ea1474211915b07ca364c1958f39000233e433582810cb2085c6f44049845600e411f80431b6a08ec6e781cd0c2600d401286110c8238c470e80dd071601b403783e50cd619b419591eb0cb215c467c8215239a0e347008d2526061b04096818d1a9a13046b74043845600e411d823f004a183c3088641075e0ec41d580431b7638846ea8e4d006a0e2c03684a307ca0cac2728049071a4c0c049813b1aaa01a430886131b36051402d86dc8127139430980690c2206646cd84fb109a2b0c02dc17b0259010e1d583b1075e08ac01c823f004a005430786110c26174493a85890846456c1f2832b00020b040a38c8d04ba05dc2df403980d20094308820107160f94936840506563422012c5e90bca18443098271004a01ac10582970e6a08fc11a8b95001e0822012c271004a00e411580930086000489c82530d9a0c7c00d851d008232846588cc11992339c1f28cd904761c5c65a8cdd0b7a450c65c83610d750106000913900360c7c36680eb0456183c308805b0082017473084a309ea34247318da501462b840d0817b03ca0d54097405d876e389a020c31f0a3a44e400d802b01d6190411d85d10e2e1c2c99985bd0b0e028c0bd84e501d608ac00a805d015e0aec1ad89b70e0206c402040af81d617b430782db03021d0c0e180ff1b15) (q (ReplayFast.packedGroup 6 0x82401c845500c1082621981d525d60622103ca3b03e1001e306800719fd080e9188d1f111908060f981f0837705cc26889f7274206ec2c48df1028d07fe24e838681fb081407e415f82be06fc08e41fd932e043c4ce41fb85c604420f7c04d03dd07de2828975070237220c1c2c9058a234c16282cb0592060c12c41cd9c9e07c20b7c4c9122e0732046c08d02dd07d63d7865080ab0154928405d80aa0172004c0550011007602a801c83e301545a841ef80aa1dda020c055008104c602a8130800f015400341e780aa2b12066c0550199019602a8064815b0154056416d80aa05b20aac05502a9079602a824e83c7015415a415b80aa056a0f0c05516ad076602a81d8837701540dd41df80aa2b5a0edc0550a2d074e02a926883a3015413741cf80aa12fa0e6c0551465072e02a83cc81ff015407f41c580aa2e920e1c05510b906f602a88b28373015418a41b780aa302a0d1c05518a5066e02a8b32833301545bb418d80aa310a0c4c0551565061e02a8bba830b015458a418180aa2a520bbc05517b105ce02a8bfc82cf01545f6416580aa23ca0b0c05512c1057e02a890082a30154542414d80aa29ca0a4c0551549051e02a8b5a82830154581413b80aa2c9209ac05513c104b602a8a30824b0154525411d80aa285a08bc05518fd044e02a8b4882230154577410980aa2dc2083c0551425041602a8b5c81fb015449d40f580aa26aa079c055147903be02a89d281d7015448940e980aa263a06dc055134d036602a895081ab015449540d180aa271a063c055128d030e02a8c2e816301545ad858d16b902be02a8a5b0b1a2962052c39f087d028622a8038813b28d44a24091997e00e2046c03b2631021e1e2803880e347c401c405d96ba2d6c6748b148077017431c80390c6e01c40508087011a00ec1d08002811b01749328070810f0adc31d868b06b501c631f86370c762f1c5c3819280bb17ec16088d10512083c0c9403b8c7218ec1d0939f0009007e9dd82c10092007c02689b2803f4eec024838b058209ac272827102f60d541648557204238a40e2807b0d5a494c1468f8b01ae023401d803120aa0a5c77d401d96a2013400e801f26c64eec0248001058212144dd89e9138e07d44e9401f803a0bdc00f8b8904b9007e17b801d003e023c6468b5104e201340bd805d090a0dd41c1805b12ea1bb421786910e4a1c0c2cf83f7077d017600e801f221e367402e936702c60faa02ec2f7003a007c0478c8d16a225d41c2805d12ea117c1ba838b085e122485c405d803a007c047915b003e007404782bf1505007e17b810904ba03fc00e8b5115de0bdc30491910f46147c93087230b3e1e740a7819103264d9c085808712ea0e141a18c6d07ea11343b98038803b01c417b8b51003e121424e801d015e02445a8804d00ba02c438289bb0af22692048c25d06ea0e0c3c4837912ea059c01c405d8162017200fc2f70122065c0a680e1014a007a048d363023a0974048803906ea12243c4801d02ce25d2048d363023a097408586090f461c8c2394071812201c404e84ff09f2136c0d9936103264b9491786bf037a01ea04ec2f700e20d2c07f810904ba2d441c1809d00f62e146ff409d96a20bdc038810904ba0e0c1ba844f12ca121407f863f013a031a048c2f700e2042412e8b5101fe0d2c06189650706024431f80d1013b0bdc04e80bb191a18645ad40d186ea113c24280c7913625d2048c07b012206f445d8dfe818701c41a5810909fe031c061807b01224d8491781bc818f01c412e837509120e0c9c4909480e340ec1ad9363037206c49b5912700e21d7c27d4093899a410c8c885d923ed006600c8092818b3a842548ef2800300041e340c3800232da05dc00101e902de0008230816300049ad40af80024d72054c00120e902960008a2481470004915409d80021be204dc0010f15024e00086e681230004609408f80022ed2041c001225101fe000870880f700043214071800244a4321835b196e083481d939f24fe00e49af84fb0286074202ac1ff00aa02ec08e805500e22e8405d40759a3606dc24e814880bb0b3c166831d088e13ea02ac66509222caa024c001195a44cc5f09366808f01344c840398072017457b403980aa012401c804718c6303c04d8c30808f00e402682cf13ad00e6024804d0072015402382cf13aa10b403f404780ea011c02a83e50072110c1c0838b00f6011494e90bb13a216e4375407f809a26fc0cd89c880f701d402380550702013401c8b1b13aa316c901809b17222cb203ac03900aa10b42178c5a8073011c135803880ab011c01c826b009201d403d807f00aa00e41ad8479041a449c0c6936680ab011c01c808306ca0b34901800d06b60c74160820d063e08ec121876700aa112c0474055800201546bd8f170551023e12686eb166a043c5934083a4060114315852d06b613cc106903b063e1afc204810726bd01fe0248047008a12145e1937d17b901ee0068047008a00e416782c904162cdc3468b0908f213b40a1815080eb00040248047007248ac5ed8bc300ea2f741c18bd10b5645bc5ef4075800200e49158be3000200e49158bdb17a201b620b835a80d3340c06d405d808e01344cd805d09424d4c470811307fa10a42648b3d22aa2ce202ec04916322cdc59a80fd164d0126026899b008e) (ReplayFast.packedGroup 6 0x112c04290cb06fa0e6c5c881a2818f153c0f080290156071486a839b22aa068a055c21700c901fe01480e508b2039400d800f0a9e073c22181e121960e6c0d185910b41006e00d850f0052115c9e581f106fa07848d1859900aa075428f401b8052115c1b58839018e0f5c10a81ed038a006c16481cf0989006e1b5802908ae2e4c41c80c707ae08540f681c507e2006c0f080ab01ca073c864807f1f3d031e1eb86370052110c2bd911a810f013407480ef026a077c306861a80ff0e6c0f240658142021a031c59717e10156455802880a7033c270402980ca00a4006814c80530154029802915ca036c084405380a6051c30691850eea1b8407c405380ca014c093806280a7014c014860d024a1eb4068405384020522014c02900ca0046160801080530194002812d02760bdc0328005029e0194306851f0b3e014c002805501f201fc36881bd06b60d140148347275631ec0bb405380a6019400280c70da2036202ac06501a6015417b81390582053a09cc60d05c6156c32480d300aa0bfc100812d825a1b44079405580a60194002805481a7014c06d80f9018e034c0db40d180a60bdc096815b19de03ca029c13900ca0b0409c8065003e0bdc02680d1026a043c029414f809a014c36880d0827304e40a4c1f10c1a147c2cc851b070604ea09cc01d03e207cc0968515024903e6082806501cb0b3c0084039a4aa00e206dc51503e102ee0f7814c80cb07bc0a68065028207bc12e8b9f064e0dd2032c1ef04ba01940f780bb0c0e062205dc01d028201940f78b450a5e18bc10280bb0335019603281ef04b902ee08680ba81ab45e43e940cd8fa637ec87340c382e2086a05ec167039e3e92058c223262d02a625781f0813318ec02691cb132204e2040c4d51659018e0008d411a9e00060c18001028e078c2c681f10a0a18244b2809900a2053490b91910f46472434985c521fa0f042648203010218040318086813307c428286090a3e16640f7814d11be036a049c5df0481021610b840a8103177c17085db0405019e219810480c329a4219843e8083401486f84a921b500ce815902709523f6a004c03301460022008c04d01b50026004803303e2004402081f3039204ec0c28e1b0179002601980092552076a020c04100c20024954406180820024019801303e24824897818903a605240c087d30e421d1c030857b01050186534843f0862249a02ec00d00c101060518033a41200ca01cd2c909f1004608380098072004400f800902c61c6a004c0110012010422688be808300e40b5814f03e2010419782e112ca016c02e8001028d017630485050d021ce48818184808300e40b5814f0c7602a40f8824704c2051c282805b00ba1dac2e286330f66440c0bb831702e50026020884f065e091c12d81f10c760044054801f007205ac004814702c6053c33e86091a2e14143048c991b8a0f04114821914ed00260a385050c12176422880c30012326c2e287b30c9a129c64c404180820042031c9650d02114c0cd405d8ac2376411440398326004401c804185d600ca01cc011066a0a148a28033803a0532008c0a3030607c40008147006605ac4b28039066e004410d8601066a091c0588066802300e4019816b0022242404286fe80730044019816b1a5a0332008c03302d6020c008803906650046000803302d6004401cc2870325004619b814702d60cd430085f50bfe086c01c83c10f32004432d8063055e15140f040338306041405180330082051c02e816715d6063202ec14703e214143048ce902ee33a42db84530c3e06ec3d787650f062124918404183e216dc01986090afe09845d681d7066601041758337058e05342808b9e806700cc02e804d058204d202ec1830066045c0a7863b00b601740a6805105d6020488d8755118902060f8816703a22c6c22884d70f221dd40a384d90b7501765cf8033830600cc051805c806702040a6814f012627b42c480328127053c0f88609066e024a040c18301020bac06a83130131035602d805c8067368401940cd9212064c37f82810665004600883328177113c2354075811601d40f080bb02d207c205dc2c100a207c401080bb039501d6045805103c2053416081f10a0600740aa810701aa01d4351408b801a0092014c33705be25940e185f900a20b7c5a28aca8033083c284802903f217cc30080a1003101fe368819880eb041c045818480cb0e0c0f8400585be0014032805100ea0332032c075000a003416f804d00ca0592002c10b032e367400f819100fe03e427d80e502f24dfc0ac91d72332001400b80a7054a08620bcc10b032e03e427d819102b2475c85f41598216065c07c84fb003e01ec20390dc81f30c74085807f0322065c07c801f026e08b431b82e9265619540ac81790aba051a07cd36309ea4d4a03fc10b00fe06440d98d9d22b901fe04d810b0322007c0cb84fb15c2226400b807f23ce001203acd1b0216348c03a80f8845b01ec071828d0b5108a62c68172843f3c6c10f8ea8844b028420a4029842e07e410d808700524452111c38103e100e61f18038843b0f2c01c421b879200e210bc3d9007108561ed80388427136c01c416b82d600e2107c63900710836117813a8413013435441278afe049a0dcc04d03710186534806109a20622030c43f14d210cc8aa81e10a12)))) (q (q (ReplayFast.packedGroup 6 0x3e1218e6c801345c400040078956000600c8001038a00f40f8860912ca1e8c0cd867508a6033a000c0070032004400d8001001200744ba800f03e20e040088609085a018a00ec029000e0004008805104b22efc0918090803707bc0128051000e00440f8801b003a008424c81e0804300f4003910b0a9203fc1a58253213d006e00c801103e2182401481cf0a5e006c316838107de0f0402d401d800e00440f881f7028d00660038019000200740a681f1002206141c08db30ce61f5c083401d8052001c00c80010022014412c8bbf024648e200cc1ef029a004400381f10c1200a400e837501fa00e4088849d261602840ca4011807a07c43048007004e00840088af5007e0182008c0190022001c00c802703e2182464a80ad0a7d0086003804f005207c40508021000201540288ccf04b207ac62a92dd00ae00bc0158e4f028d0156003802703e218248c2872d001e01541ba848d0f9101560278027000e015400780fd0052001c01080010142009c027803d03e2057c0df8af5007e13446bb87e10b5d0156013804f03e218240038a6901d605440c4848d1009008601080548033013c00c402185ee001c01381f112ca03fc0104055809e00640a64027809e001c02a8001004e44e401cc0390221009e014802d004e07fa02ac04f0032001c02a80bf0192377c16d405583e2041c014849d0842013c00381ff06ea25940a680550a2244e401c811104ca1c9c1e0821708a6135436f405583e600a43048055028e00a40038375093a028426a91b5191a160421d9015087a12dc8ed404f809e00a494b814c809f002400e804f000e0bdc1ba810700ba3252027c04f064200a2027c007009e0bdc01481f1028e017c046809703c5017e0f8800900be0442030c7a30cea4b1202fc6090676017c29d8abb01e5017e01480a117260df413b8106809f0074004800715ea061c027811d00bb03fc0f8861f0052182411b90430f5e02841d1404f800e002401e858501fe0d2c701807a807b02ec01e8007001203fc0f882f7003a0dd403b8c94807b00a400c81f1000e0e5c01c81110002041c0a6804f014207cc1ba86090f46457c02a8c9509a200f42d782ff0a0a042c0a382250156121470f8974807b07c43048007003200a41cb80390222000408391850f5e0dd40a681f3009e028402a8c95046e27dc14f84250ab6191407e805f0bbe0b9c17282fb048205040c5835f007a0cfc04480fa80ab18243d1915f093a348c1d2810b06fa024c17f404f800e00641ba84d508a60e5c01c81110002041c4b281f101fa05040f9805f0c121984926851f0dbe1a4c0d2833d01da0d8c20e850b135e09f42ae83cf011201a201cc00700320dd418c80ff0072054c07e4039800e0c641a580ff005200641ba896503e2008424e8039099201c43b184608073001c07f8965040e07d2010c00706ea18248668c94803300a44b28007009a01448ba812320b203d40ec80190142089469b848502da222c09a401981de054c0b24011800e0dd2007cc95000f001c014800f01060084050820f093a44b41d28403016d003e0148021000e00e404d8011005200840508007001e013c0a38839225a4eec22c83f90031013e0148021000e156401cc49d1a36084c1a440218052001c24e803906b5001e0cd8007004201540a6860d022607140338a42800f013c01080550052004402e80070156051c0a681fb00c20df44ae81f080c300a4055860d0ab619240a380a10122042c17f811501860f040f891c903e602ba003c05d00aa004401480a10042110c0e78e65000e01d4030405d805202845c9837d00ba07c44ae80ab028d017601480112551016e050855500c9013e02e805b00fe0174007850925a637c42c48127005200240278055029a18344b280290d2636fc0e283370142085442780571a4101fe0a38055029a0084082860d2322163c01489650b1a1a4c26481c500ca0f04054405d80ba01fa031c61b03ca3d22030c1a30c36045a02ec02100aa00a4031860d00ba0182031c1130042018c033861a80c7008402a81f1031203cc0f9913d01160df4085808680c302940308062811701540ea8021005207c408284331b72107c02e80a4810f00a41e18091090a0714033918e80ff01540ea81f10042002404381cf00fe008402a81d500121a5c03a81a2810f46143d780f3024a35e411b407580aa0754010808700ea006a043c05503aa07c4092807f817a058203ac05503aa01fc03a861b01b101fe30d80f280eb01540ea80b080430b3c0104063831205745344021801e008402a81d500c6051c88583c1042e066c0e286d880c70b2402a81af0399008602a82cf010d006e0bb861b02cd003e02a81e1001e051c00d80210592075403a80f300c6049203ac055001e006c01081e1028e07548c8858f03e200a430e85970d26193c0b781e68043003c0a3808b03c201540f882c11c9e0ce4010401b81160b3c03a400f80360784007807f0afa15ec0f880750a9e110c0e790cb073605dc0d18381172101fe014807f018e4e3402a814d005201fc0638a2b0156066c22981e1073607140f8850300aa075430e81fb0f061cb4067c0ad090102ae05082170aaa02aa063c07f00ea006c007854f03e2078406380cf038a07b486a839b074e04ac0d140cf8ab204c2063c54f03e20784063931103da) (q (ReplayFast.packedGroup 6 0x77400fc7250e3e1664395852b2346252a00ec0010086002a00bc1010001005616780138002013416f899d0002009402680050006002c02284850032265c4d088e9013e13441cd916516d90016000920322de005400092030016183400c804d00260014219802b0c3626f2002c001009a0014901801905be00a2009c0010016480c001804d11e200644e1810d0da22732002c0050006002c00c8b1b021a2482008c61d0c3e2cb2001c003002600e42218017002600e414b8003009a00744d28011001a082c00081ab05161b1200ec001002e0a5c00982ad001a01340bd8019008a0d5490182c1047e0c743b3813f063e09440f487eb1e26007c00e8f90803f0ebc7d0801d806200ba00bc003002e0b0401d822d0002011400b8021032e04fc0018013003e0b040bd804d00320e2c22183550039008600080170582009a00bc00100260d6c1528045002e03840738143031e4b3407b40178002000c1ad8013002e0b7c0109161054a0b6400c838b02f60d548d4934d0d82013400ec9a51366004400e40218006004c01c844306b6005c00c838b00020c7401c822b02f6002c306804506aa1d9c09f8021005a008c01b802f1e9e40ac80684b903e633cc3f1402f825e4bb40d08fca80473c4473e8eb50342035c0e080230d5d00b601c800d06aa0ed401681331ce239cc73f84eb255d00b633c80238cbe06e2010c00b06aa00740108e771d7a3be475892e9034213ac8e081a703e61ba2010c021006a00c47ab402181ba01bc33885750371007677a901f1f8a4d2c829401781c6029c00b804b00f9004e00080491fe60d6c001800d0032011416f84f3005e0c7400992c103624d7c0c981430046007411f821100d6008200ec001005e0c741ad80130362064c011804526be050c16f80032582480c7f98019003a08ec97e802d00434a6c29c80208047083c03d840104390076000804506b6004c9af81430362064c0179203063e0b7c00192c1063a00741ff8401049a01ec04085ad02ae14840ba401d800201141ad801326be050c0d88193005e480c18f8ff30006334c0da82df25820c7411582a5009206a40bd83551e2e1b14204824d010200f4094801d006614c401140138026000201ec03d018a03741d790511f863fec01a8694807b0ed41d38eff09523a8a017c0010092000c9bf801385be028c81d40038002004c08f84ed06b613cc001401380260b3c012c04d1331004e000801305be1534026801903f9004e00083650bea49cc1ad82a505a61c0400082df06b60b241698013059e45bc113800d041600bc763801913660e2c1aa81450232029c012819c8027026c009402f80020b3c013c045026e050c0cb400b8002003400c82df14d200bc167800b152e2ac40158aaa8017000400682df14d2002c01782cf00f2480c00c8045090a009c01e8a87019a2a3a01ec001001a0b7c5348027005e480c00c8045090a00f455185a315a500f600082df001a29a42168001001a0b7c5348027005e480c00c8045090a134439984ef01aa2a7a017c04d0002009c00c800b008a12140068981130a260c4c587d30e4a1664017916f25f22632017c001003200344c182df14d200ac4d240278016003400c8073084d002e000800b001a0b7c534843300320dcc679400b8016000400c800d1fe629bc0228485059e2a8c55889431599002e000802705be028c279835b009200347f98a6f000613b456689fb134a28a453c40038c7e002c8cf8002804f009c006802f007e00f4566403fa2de000201ec027001a00641b98aab153a1b446798005086629a2017c027001a006454e8001004e003401e837d00821604555890d159209141cd802f0002113c3058045090a00342688dd109161cb433a8a6f0e421cdc3a4803f08cd01060008027008a1214006803914d22aac56686fb159100fe277817d0852021201ec001001a00bc0008027008a12140068aab15920914989403985be0002013c027059e0034026897e805f0b7c53440278002003416f8a69004e00ac000800d00322a5c02284850d3900ae0008433008a12141c18ccb21f5009e000800d05be29a400c8045090a2ac4551844f070611940d6872514de1664013802b0a96269471d822113f500ae000800d05be29a400c8aa30706009c02284851562113c23287250b6a166c2cc855115a608ac310839b0a0648cc1dd83bd0a46149c28c84cf09a610d401a829d00b1009e0008019001a2a8c5588045090a38941b28ad30c2a4c4a001c0011ae61b149cf8025041e32740014023a16a12a47fe4021843e42dc1da8040803b3b847698e9104123a9200cc0950001004621980f0801b0044006801900a2008404c8023003a4b048608c00803b00ac0138021003a0c7c02880b90aa2160c006809918d100ae0118051001a2ffa013c001001a01448b7875d0047008c013402993961b4458d4027804e00a42428021029500a6000801900a20134081800d003a00840a2810b023600a44e580c1163500a602880290f620e2457a402995e606fc475402780320144026801d004e0004028804d020600644cc899d090e265a013c99d19222662012c1b12075004600680110695008602880ca803b00440068051008d006e0008547063d00460088019800201441ea4011800232a4081810b009a003402882f713261ed44ce86bd132d) (ReplayFast.packedGroup 5 0x2c96084771505003e214802d006a003c013403ba3161c3a01ac429005a00bc27f803500762d0c01cc43316a900d6017842909fe00b41be8039224a08ac81180df007e426c0cf803d038e3c0c09e823f0476433c82d9071083200d414d8058807f00bc016837d085213fc8928039265200f639790d0807300e4015403b874e0e6c0154039891a2d0499f8b4280572cb459885731655001e003801900564d22001c00306b100061ea8000806f000c4c8403380062aba018d353000100be7ec8000805b0ff4000402b86360002014c4a10001009e31a80008047188c00040218a9a000200fc003069500662a58000802f127c000400b80020064026800b002e2c7c1068e24802f0064006800b14c60dcc00b85b316460b1458e85cd1405002e000801702fe11bc000849f001a1b3c1be800b0c1a147c33385c116aa4cfc5a74017800600040068019000a127c00b84ff06b1005e000801700320014012849f091a0fa41ab90288033000400c804d0f6a00344bf8017003e29a425083fd004d007e02683270f6900660118489003e113c0268018803f000490180010046007c01484a1091200845a586fb168100a6011802789120c7c863839b26fa2d2a011c01f004a000430585b3165a0ff4242937d165500861c18b910a2a2d0a00fc04d003e266400f8021058a2cac3c98a0480432cc400fc0010912005c305845f009a007c68a8021004614fc5a3402380023454244800d058a008c5a092af0d11008e19380168043000468a804d03f9007e0008489004226948b7899f003e2682010c001091215342a58b55169e007e1c180cc803341144cf40178006007c00c801715e9007e02680030002188c516899280330004982800300322bd418f90c707362bf200cc0010006003400c862307fa38641ac848d15e90066000800315ea12245798019003e126c2648b0122aa2bf200fc003091a2be200ec0010006003413d83588033000c000804d22de2bd400b8fd91325005e0008003090a127c5798afb07061f4c392859b21ce000c57e401586ca0002009c39b0aa24342005ca6b14e22e445364005809a265a001c015000600141c1801f169d001600b801d0032004c00a82c1000a0084005400380260b0400a8019000a002c001801f004330a451785cd1845007e00b801d800a002c3068433003a01b400b401d8b662cb2001c017003a000400a8005001601142428003021a10e443e85df0a322cac5a586fb169d000e0008015003200140018045090a00844b6801f0139008600080050006011424284330056258c399894a803b000400b801305820014001800b008a1214006801d11fa))) (q (ReplayFast.packedGroup 3 0x2003c023000a006400a40058002005c0008485000a003c4098024800700a4000c013000e0024005800d0006002c0004003804a00b41cd831f0006123426890cf00a600ca009c0070012002c006804d004a25dc016839b0062000c246820b001e0c7c82d81f312fd00260058007009a00940168013004e006c1cd8009000a122400f400980260024006800b000e009c00d85f50166007200fc08f003e00dc84d401d805a00941cd804d0006123426890cf0076138484d81b3066200da009c00b000e00b4012801d063e004a016c04d134100760058025091a0072007c04d133d002e0058027048613a2005c02f001e) (q (ReplayFast.packedGroup 2 0x2e5a58001090a0e0c01c8b7a800b0014004822b00160e0c00686070f6900360058001000e12140048005070638dc59685cd058a2812005c00900062cac0878b408013000c00480051636002c010800d06e600042428b1702421d042c08b04801700240018b1b000e00042428b17163e1bec5914009802e) (ReplayFast.packedGroup 1 0xe0024002800116560e0c01540018006001400480070002004424280b500021214268800b0df60e6c9198383169d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36721 : (runProg 6 (evenMask 217) (s36721,get4 s36721 0) p36721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h88 h91 h94 h100 h103 h107 h110 h114 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36721 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4240,Z7380,(R u1 Z4 1)⟩,⟨Z895,(R (R Z5211 u27 27) u91 91),Z895,Z895⟩,⟨Z1960,(R Z5754 u107 107),Z1960,Z1960⟩,⟨(R u121 Z2963 121),Z6574,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4459,Z7655,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1105 88),Z5345,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2210,(R Z5853 u114 114),Z2210,Z2210⟩,⟨Z3382,Z6730,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),Z4935,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R (R Z5440 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2507,Z6082,Z2507,Z2507⟩,⟨Z3647,Z6864,Z3647,Z3647⟩⟩,⟨⟨Z657,Z5077,Z657,Z657⟩,⟨(R u36 Z1724 36),Z5564,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2812 126),(R Z6296 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3833,(R Z7007 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4303,(R (R Z7466 u52 52) u80 80),(R u65 Z27 65)⟩,⟨(R Z964 u91 91),Z5264,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u7 Z1993 7),(R Z5775 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6610,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z293,Z4574,Z7787,Z293⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5378,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u76 Z2287 76),Z5954,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3452,Z6771,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4959 u27 27) u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5469 u27 27) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2632,Z6138,Z2632,Z2632⟩,⟨Z3708,Z6892,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5097 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5611 u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z2843 63),(R Z6338 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3875,(R Z7029 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4340 u27 27) u91 91),Z7506,(R u1 Z45 1)⟩,⟨Z1012,Z5287,Z1012,Z1012⟩,⟨Z2076,(R Z5799 u107 107),Z2076,Z2076⟩,⟨(R u126 Z3204 126),Z6656,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4634,(R Z7815 u52 52),(R u71 Z319 71)⟩,⟨(R u88 Z1219 88),(R Z5397 u114 114),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R Z2344 u110 110),Z5998,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3505,Z6800,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z581 76),(R Z5015 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 Z1568 63),(R (R (R Z5488 u27 27) u91 91) u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2663,Z6180,Z2663,Z2663⟩,⟨Z3754,Z6931,Z3754,Z3754⟩⟩,⟨⟨(R Z779 u12 12),Z5150,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z6394 u52 52),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,⟨Z4089,Z7262,Z4089,Z4089⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4383,(R Z7562 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R (R Z5316 u27 27) u91 91),Z1058,Z1058⟩,⟨Z2138,(R Z5824 u114 114),Z2138,Z2138⟩,⟨Z3325,(R Z6694 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z361 71),Z4699,Z7847,(R u71 Z361 71)⟩,⟨Z1235,(R (R (R Z5422 u27 27) u91 91) u107 107),Z1235,Z1235⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6030,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3582,Z6824,Z3582,Z3582⟩⟩,⟨⟨Z626,Z5040,Z626,Z626⟩,⟨(R u1 Z1666 1),Z5517,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6234 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3789,Z6962,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z851 65),Z5176,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u103 103),Z5728,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u57 Z2947 57),Z6457,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4170,Z7323,Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4271,(R Z7398 u80 80),(R u1 Z13 1)⟩,⟨Z907,(R (R Z5215 u27 27) u91 91),Z907,Z907⟩,⟨Z1969,(R Z5758 u107 107),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6581,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z261,Z4527,Z7672,Z261⟩,⟨(R u88 Z1114 88),Z5365,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u36 Z2244 36),(R Z5860 u114 114),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3388,Z6751,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z431 65),(R Z4943 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5456 u27 27) u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 Z2544 121),(R Z6094 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z6868,Z3661,Z3661⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5081,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1756,(R Z5572 u114 114),Z1756,Z1756⟩,⟨Z2825,(R Z6304 u80 80),Z2825,Z2825⟩,⟨Z3840,Z7013,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4317 u27 27) u91 91),(R Z7479 u80 80),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R Z5271 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2030,Z5780,Z2030,Z2030⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6624 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z297,(R Z4595 u107 107),Z7793,Z297⟩,⟨(R u71 Z1167 71),(R Z5383 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,Z5964,Z2310,Z2310⟩,⟨Z3458,(R Z6777 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z485,(R (R Z4963 u27 27) u91 91),Z485,Z485⟩,⟨Z1484,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1484,Z1484⟩,⟨Z2645,Z6148,Z2645,Z2645⟩,⟨Z3715,Z6914,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z722 7),Z5107,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1820 36),(R (R Z5619 u107 107) u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2864,(R Z6348 u80 80),Z2864,Z2864⟩,⟨Z3879,Z7112,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4346 u27 27) u91 91) u114 114),Z7534,(R u65 Z65 65)⟩,⟨Z1025,Z5294,Z1025,Z1025⟩,⟨(R Z2080 u103 103),(R (R Z5804 u107 107) u114 114),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u63 Z3230 63),(R Z6668 u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4651 u114 114),Z7824,(R u71 Z325 71)⟩,⟨(R u88 Z1223 88),(R Z5403 u114 114),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2401,Z6006,Z2401,Z2401⟩,⟨Z3524,Z6805,Z3524,Z3524⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5021 u107 107),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1600 u91 91),(R (R Z5492 u27 27) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2699,Z6200,Z2699,Z2699⟩,⟨Z3760,(R Z6937 u80 80),Z3760,Z3760⟩⟩,⟨⟨(R Z784 u12 12),(R Z5157 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1885,Z5712,Z1885,Z1885⟩,⟨(R u88 Z2914 88),Z6416,(R u88 Z2914 88),(R u88 Z2914 88)⟩,⟨Z4106,Z7273,Z4106,Z4106⟩⟩⟩,⟨⟨⟨Z141,Z4393,Z7605,Z141⟩,⟨Z1072,(R (R Z5320 u27 27) u91 91),Z1072,Z1072⟩,⟨Z2160,Z5829,Z2160,Z2160⟩,⟨Z3341,(R Z6710 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4906 u27 27) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1254 57),(R (R Z5426 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2461,(R Z6044 u80 80),Z2461,Z2461⟩,⟨Z3589,Z6849,Z3589,Z3589⟩⟩,⟨⟨Z632,(R Z5045 u114 114),Z632,Z632⟩,⟨(R u65 Z1689 65),(R Z5545 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2755,Z6248,Z2755,Z2755⟩,⟨Z3806,Z6974,Z3806,Z3806⟩⟩,⟨⟨Z859,Z5188,Z859,Z859⟩,⟨Z1928,Z5733,Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6466,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4195 u27 27) u91 91),Z7336,(R (R Z4195 u27 27) u91 91),(R (R Z4195 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4279 u107 107),(R Z7422 u80 80),(R u1 Z18 1)⟩,⟨(R Z915 u114 114),(R (R Z5219 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1975 u110 110),Z5764,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6588,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z270,Z4543,Z7769,Z270⟩,⟨(R Z1127 u94 94),Z5369,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2250 36),Z5878,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3425,Z6759,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z467 76),Z4948,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1412 28),(R (R Z5460 u27 27) u91 91),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u121 Z2551 121),Z6108,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3671,Z6875,Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5088 u27 27) u91 91),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5578,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2830 63),(R Z6320 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3860,Z7017,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4328 u27 27) u91 91),(R (R Z7488 u52 52) u80 80),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),Z5275,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2044,(R (R Z5790 u107 107) u114 114),Z2044,Z2044⟩,⟨(R (R Z3120 u92 92) u128 128),Z6634,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4615 u107 107),Z7800,(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R Z5387 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5974,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,(R Z6785 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4975,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1496 u94 94),(R (R (R Z5478 u27 27) u91 91) u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2651,Z6160,Z2651,Z2651⟩,⟨Z3721,Z6920,Z3721,Z3721⟩⟩,⟨⟨(R u71 Z745 71),Z5125,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1827 36),(R Z5626 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6370,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,⟨Z3883,(R Z7173 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4355 u27 27) u91 91),Z7539,(R u65 Z69 65)⟩,⟨Z1038,(R Z5301 u114 114),Z1038,Z1038⟩,⟨(R u57 Z2089 57),(R Z5812 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6677,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4675 u114 114),(R Z7828 u52 52),(R (R u71 Z333 71) u103 103)⟩,⟨(R u88 Z1227 88),Z5408,(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R u63 Z2407 63),Z6014,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3531,Z6812,Z3531,Z3531⟩⟩,⟨⟨Z605,(R Z5027 u107 107),Z605,Z605⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5497 u27 27) u91 91) u114 114),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6212,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3776,(R (R Z6944 u52 52) u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z823 1),(R Z5162 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z5717 u107 107),Z1895,Z1895⟩,⟨(R u88 Z2923 88),Z6424,(R u88 Z2923 88),(R u88 Z2923 88)⟩,⟨Z4128,(R Z7292 u52 52),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4408,Z7614,(R u76 Z184 76)⟩,⟨Z1076,(R (R Z5324 u27 27) u91 91),Z1076,Z1076⟩,⟨(R Z2183 u110 110),(R Z5838 u114 114),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3355,(R Z6716 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R Z4915 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z5432 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6056,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3595,Z6856,Z3595,Z3595⟩⟩,⟨⟨Z646,Z5051,Z646,Z646⟩,⟨(R u65 Z1698 65),Z5549,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2766,Z6268,Z2766,Z2766⟩,⟨Z3824,Z6979,Z3824,Z3824⟩⟩,⟨⟨Z879,(R Z5199 u107 107),Z879,Z879⟩,⟨(R Z1946 u46 46),(R Z5739 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2955 121),Z6476,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4216,Z7363,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4295,(R Z7457 u80 80),(R u65 Z22 65)⟩,⟨(R Z941 u27 27),Z5258,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1986 7),Z5770,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z6596 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,Z4563,Z7777,Z289⟩,⟨(R u7 Z1145 7),Z5374,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2259 36),Z5906,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3443,(R Z6764 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4955 u27 27) u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1447,(R (R Z5465 u27 27) u91 91),Z1447,Z1447⟩,⟨(R Z2585 u54 54),Z6120,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3679,(R Z6879 u52 52),Z3679,Z3679⟩⟩,⟨⟨Z705,(R (R (R Z5093 u27 27) u91 91) u107 107),Z705,Z705⟩,⟨(R u36 Z1767 36),Z5600,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2837,(R Z6329 u80 80),Z2837,Z2837⟩,⟨Z3866,Z7024,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4334 u27 27) u91 91) u107 107),Z7496,(R u1 Z40 1)⟩,⟨(R u88 Z1002 88),(R Z5280 u107 107),(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨Z2054,(R Z5794 u107 107),Z2054,Z2054⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6646 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4630,Z7808,(R u7 Z314 7)⟩,⟨(R u88 Z1212 88),Z5392,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2334,Z5982,Z2334,Z2334⟩,⟨Z3498,Z6793,Z3498,Z3498⟩⟩,⟨⟨(R Z519 u27 27),Z4987,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1555,(R (R Z5483 u27 27) u91 91),Z1555,Z1555⟩,⟨Z2659,Z6168,Z2659,Z2659⟩,⟨Z3737,Z6926,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z751 71),Z5143,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1836 36),Z5634,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6380,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3955,(R Z7193 u80 80),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4362 u27 27) u91 91),Z7547,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5308,Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z5819,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R Z6684 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z338 7),(R Z4687 u114 114),Z7834,(R u7 Z338 7)⟩,⟨(R u88 Z1231 88),Z5415,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2423,(R Z6022 u52 52),Z2423,Z2423⟩,⟨Z3566,Z6817,Z3566,Z3566⟩⟩,⟨⟨Z620,Z5034,Z620,Z620⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z5503 u27 27) u91 91),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2719,Z6224,Z2719,Z2719⟩,⟨Z3783,Z6952,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z843 65),Z5168,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,(R Z5723 u107 107),Z1905,Z1905⟩,⟨(R u57 Z2940 57),Z6440,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4154 u107 107),(R Z7299 u80 80),(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4439,(R Z7628 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5337,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2194,Z5843,Z2194,Z2194⟩,⟨Z3375,Z6724,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R Z4928 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1290 28),(R (R Z5436 u27 27) u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6074,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3619,Z6860,Z3619,Z3619⟩⟩,⟨⟨Z651,Z5065,Z651,Z651⟩,⟨(R u65 Z1704 65),Z5559,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2771,Z6280,Z2771,Z2771⟩,⟨Z3829,Z7003,Z3829,Z3829⟩⟩,⟨⟨Z888,Z5204,Z888,Z888⟩,⟨Z1951,Z5745,Z1951,Z1951⟩,⟨(R u121 Z2959 121),(R Z6488 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4231 u114 114),Z7369,(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4243,Z7383,(R u1 Z5 1)⟩,⟨Z901,(R (R Z5212 u27 27) u91 91),Z901,Z901⟩,⟨Z1962,(R (R Z5755 u107 107) u114 114),Z1962,Z1962⟩,⟨(R u121 Z2964 121),Z6576,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4463,Z7656,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1106 88),Z5348,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2212,(R Z5854 u114 114),Z2212,Z2212⟩,⟨Z3384,Z6748,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4937 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5441 u27 27) u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u57 Z2509 57),Z6084,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3653,Z6865,Z3653,Z3653⟩⟩,⟨⟨Z663,Z5078,Z663,Z663⟩,⟨(R u36 Z1726 36),(R Z5566 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2813 126),(R Z6298 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3835,Z7008,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4307,(R Z7470 u80 80),(R u65 Z28 65)⟩,⟨Z966,Z5266,Z966,Z966⟩,⟨(R u7 Z1995 7),(R Z5776 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6612,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,Z4582,(R Z7789 u52 52),Z294⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5379,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5956,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3454,Z6772,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z4960 u27 27) u91 91) u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5470 u27 27) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),Z6140,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,Z6905,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5098 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5613,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z2848,(R Z6340 u80 80),Z2848,Z2848⟩,⟨Z3876,Z7035,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4342 u27 27) u91 91),Z7507,(R u65 Z62 65)⟩,⟨(R u88 Z1015 88),Z5288,(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5800 u107 107),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6661,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4635,(R Z7817 u52 52),(R u71 Z320 71)⟩,⟨(R u88 Z1220 88),Z5399,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨(R Z2345 u110 110),Z6000,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3519,Z6801,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z587 76),Z5017,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1574 u27 27),(R (R Z5489 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2664,Z6184,Z2664,Z2664⟩,⟨Z3756,(R Z6932 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R Z780 u12 12),(R Z5151 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1873,Z5709,Z1873,Z1873⟩,⟨(R u88 Z2908 88),(R Z6396 u52 52),(R u88 Z2908 88),(R u88 Z2908 88)⟩,⟨Z4094,Z7265,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4387 u107 107),(R Z7564 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,(R (R Z5317 u27 27) u91 91),Z1064,Z1064⟩,⟨Z2145,(R Z5825 u114 114),Z2145,Z2145⟩,⟨Z3326,(R Z6702 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4703,(R Z7849 u52 52),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u57 Z1242 57),(R (R Z5423 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6032,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3583,(R Z6827 u52 52),Z3583,Z3583⟩⟩,⟨⟨Z628,(R Z5042 u114 114),Z628,Z628⟩,⟨(R u1 Z1672 1),Z5532,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6236 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3801,Z6965,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z853 65),(R Z5180 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u103 103),Z5729,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6460,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4178,Z7329,Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4274,(R Z7399 u80 80),(R u1 Z15 1)⟩,⟨(R Z912 u114 114),(R (R (R Z5216 u27 27) u91 91) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1971 u110 110),(R Z5759 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6584,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z267,(R Z4531 u114 114),Z7675,Z267⟩,⟨(R u88 Z1115 88),Z5366,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2245,Z5864,Z2245,Z2245⟩,⟨Z3412,Z6752,Z3412,Z3412⟩⟩,⟨⟨Z440,Z4944,Z440,Z440⟩,⟨(R u28 Z1405 28),(R (R Z5457 u27 27) u91 91),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u121 Z2547 121),(R Z6096 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z6869,Z3663,Z3663⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5082 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5574 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2826,(R Z6314 u80 80),Z2826,Z2826⟩,⟨Z3854,(R Z7014 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4319 u27 27) u91 91),(R Z7480 u80 80),(R u65 Z32 65)⟩,⟨Z970,Z5272,Z970,Z970⟩,⟨(R u36 Z2035 36),Z5783,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3105,Z6626,Z3105,Z3105⟩⟩,⟨⟨Z298,(R Z4603 u107 107),(R Z7794 u52 52),Z298⟩,⟨(R u71 Z1169 71),(R (R Z5384 u107 107) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2313,Z5966,Z2313,Z2313⟩,⟨Z3469,Z6778,Z3469,Z3469⟩⟩,⟨⟨Z486,(R (R Z4964 u27 27) u91 91),Z486,Z486⟩,⟨Z1485,(R (R (R (R Z5475 u27 27) u91 91) u107 107) u114 114),Z1485,Z1485⟩,⟨Z2646,Z6150,Z2646,Z2646⟩,⟨Z3716,Z6916,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z723 7),Z5113,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),(R Z5621 u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6352,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z3880,Z7142,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4347 u27 27) u91 91) u114 114),Z7535,(R u65 Z66 65)⟩,⟨Z1027,Z5296,Z1027,Z1027⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5805 u107 107) u114 114),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u63 Z3231 63),Z6672,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4655,(R Z7825 u52 52),(R u71 Z327 71)⟩,⟨(R u88 Z1224 88),(R Z5404 u114 114),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2402,Z6008,Z2402,Z2402⟩,⟨Z3527,Z6806,Z3527,Z3527⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z5023 u107 107) u114 114),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5494 u27 27) u91 91) u114 114),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2701,Z6204,Z2701,Z2701⟩,⟨Z3762,(R Z6938 u80 80),Z3762,Z3762⟩⟩,⟨⟨Z811,(R Z5158 u107 107),Z811,Z811⟩,⟨Z1888,Z5713,Z1888,Z1888⟩,⟨Z2916,Z6418,Z2916,Z2916⟩,⟨Z4115,Z7284,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4399 u114 114),Z7607,(R u36 Z157 36)⟩,⟨Z1073,(R (R (R Z5321 u27 27) u91 91) u114 114),Z1073,Z1073⟩,⟨(R Z2161 u46 46),Z5832,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,(R Z6712 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4911,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u121 Z1268 121),(R (R Z5427 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2463,Z6046,Z2463,Z2463⟩,⟨Z3591,Z6851,Z3591,Z3591⟩⟩,⟨⟨Z635,Z5047,Z635,Z635⟩,⟨(R u65 Z1692 65),Z5546,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2757,Z6260,Z2757,Z2757⟩,⟨Z3808,Z6975,Z3808,Z3808⟩⟩,⟨⟨Z864,(R (R Z5193 u27 27) u91 91),Z864,Z864⟩,⟨Z1931,Z5734,Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z6468,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4199,Z7337,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4286,(R Z7425 u80 80),(R u65 Z19 65)⟩,⟨(R Z916 u114 114),(R (R Z5220 u27 27) u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1976 u110 110),Z5765,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6589,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z286,(R Z4555 u107 107),Z7771,Z286⟩,⟨Z1129,Z5370,Z1129,Z1129⟩,⟨(R u36 Z2253 36),Z5886,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3427,Z6761,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z469 76),Z4950,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R (R Z5461 u27 27) u91 91),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2570,(R Z6112 u80 80),Z2570,Z2570⟩,⟨Z3674,(R Z6876 u52 52),Z3674,Z3674⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5089 u27 27) u91 91),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1763 u114 114),Z5581,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 Z2833 63),(R Z6322 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3861,Z7019,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4330 u27 27) u91 91),Z7489,(R u1 Z37 1)⟩,⟨(R u28 Z984 28),(R Z5277 u107 107),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z2047 36),(R Z5791 u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3121 u92 92),Z6636,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4616 u107 107),(R Z7801 u52 52),(R u7 Z307 7)⟩,⟨(R u71 Z1175 71),(R Z5388 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5976,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3488,(R Z6786 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z515 u12 12),Z4980,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1497 u94 94),(R (R (R Z5479 u27 27) u91 91) u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2655,(R Z6162 u52 52),Z2655,Z2655⟩,⟨Z3722,Z6923,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z746 71),Z5138,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1829 36),Z5628,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6372,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z3884,Z7175,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4356 u27 27) u91 91),Z7541,(R u65 Z70 65)⟩,⟨Z1044,Z5303,Z1044,Z1044⟩,⟨(R u57 Z2095 57),(R Z5814 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6680,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z334,(R Z4679 u114 114),Z7829,Z334⟩,⟨(R u88 Z1228 88),Z5409,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2408,Z6016,Z2408,Z2408⟩,⟨Z3533,Z6813,Z3533,Z3533⟩⟩,⟨⟨Z606,(R Z5030 u114 114),Z606,Z606⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5499 u27 27) u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6213,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3778,Z6946,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z828 1),(R Z5163 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,(R Z5718 u107 107),Z1897,Z1897⟩,⟨(R Z2925 u128 128),Z6428,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R (R Z4130 u27 27) u91 91),(R Z7294 u80 80),(R (R Z4130 u27 27) u91 91),(R (R Z4130 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4411,(R Z7621 u52 52),(R Z190 u100 100)⟩,⟨Z1082,(R (R Z5325 u27 27) u91 91),Z1082,Z1082⟩,⟨(R Z2185 u110 110),(R Z5839 u114 114),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3357,Z6717,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),Z4919,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5433 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6068,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3596,Z6857,Z3596,Z3596⟩⟩,⟨⟨Z647,Z5052,Z647,Z647⟩,⟨(R u65 Z1700 65),(R Z5551 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2767,Z6272,Z2767,Z2767⟩,⟨Z3826,Z6981,Z3826,Z3826⟩⟩,⟨⟨Z882,Z5200,Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5740 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6478,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4220 u107 107),Z7366,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4296,(R (R Z7459 u52 52) u80 80),(R u65 Z23 65)⟩,⟨(R Z942 u27 27),(R Z5259 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1987 7),Z5771,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z6600,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,(R Z4566 u114 114),Z7778,Z290⟩,⟨(R u7 Z1146 7),Z5375,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,Z5918,Z2280,Z2280⟩,⟨Z3445,Z6765,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4956 u27 27) u91 91),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1459,(R (R Z5466 u27 27) u91 91),Z1459,Z1459⟩,⟨(R (R Z2586 u52 52) u54 54),Z6124,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3689,(R Z6881 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5094 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1773 36),Z5601,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z2839 63),(R Z6330 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3868,(R Z7025 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4335 u27 27) u91 91) u107 107),Z7498,(R u1 Z41 1)⟩,⟨(R u88 Z1003 88),(R Z5281 u107 107),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨Z2070,(R (R Z5796 u107 107) u114 114),Z2070,Z2070⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6648 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4631,Z7809,(R u7 Z316 7)⟩,⟨(R u88 Z1213 88),Z5393,(R u88 Z1213 88),(R u88 Z1213 88)⟩,⟨Z2336,Z5984,Z2336,Z2336⟩,⟨Z3500,Z6794,Z3500,Z3500⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4989,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u63 Z1557 63),(R (R Z5484 u27 27) u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2660,Z6172,Z2660,Z2660⟩,⟨Z3738,Z6927,Z3738,Z3738⟩⟩,⟨⟨(R Z754 u80 80),Z5146,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5636,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6382,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,⟨Z4059,Z7222,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4363 u27 27) u91 91),Z7548,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5310,Z1051,Z1051⟩,⟨(R u121 Z2126 121),Z5820,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z6686,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),(R Z4688 u114 114),(R Z7835 u52 52),(R u7 Z339 7)⟩,⟨(R u88 Z1232 88),(R (R Z5418 u27 27) u91 91),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2431,(R Z6024 u52 52),Z2431,Z2431⟩,⟨Z3568,Z6821,Z3568,Z3568⟩⟩,⟨⟨Z621,(R Z5036 u114 114),Z621,Z621⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5504 u27 27) u91 91),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2731,(R Z6226 u52 52),Z2731,Z2731⟩,⟨Z3784,Z6953,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z845 65),Z5170,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,Z5725,Z1914,Z1914⟩,⟨(R u57 Z2941 57),(R Z6442 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4162,(R Z7302 u80 80),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4443,(R Z7630 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5342,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2196,Z5847,Z2196,Z2196⟩,⟨Z3376,Z6725,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),Z4929,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1291 28),(R (R (R Z5437 u27 27) u91 91) u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6076,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3620,(R Z6861 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z652,Z5069,Z652,Z652⟩,⟨Z1706,Z5561,Z1706,Z1706⟩,⟨(R u126 Z2800 126),Z6284,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3830,Z7004,Z3830,Z3830⟩⟩,⟨⟨Z890,Z5205,Z890,Z890⟩,⟨Z1954,Z5748,Z1954,Z1954⟩,⟨(R u121 Z2960 121),Z6492,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4232 u114 114),Z7370,(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4254 u27 27) u91 91),(R Z7390 u52 52),(R u1 Z6 1)⟩,⟨Z902,(R (R (R Z5213 u27 27) u91 91) u107 107),Z902,Z902⟩,⟨Z1963,(R Z5756 u107 107),Z1963,Z1963⟩,⟨Z2965,Z6577,Z2965,Z2965⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4523,Z7657,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5350,Z1108,Z1108⟩,⟨Z2242,(R Z5857 u114 114),Z2242,Z2242⟩,⟨Z3385,(R Z6749 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),Z4941,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5454 u27 27) u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u57 Z2512 57),Z6086,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z6866,Z3656,Z3656⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5079 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,Z5568,Z1729,Z1729⟩,⟨(R u126 Z2818 126),(R Z6300 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3837,Z7010,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4315 u27 27) u91 91),(R (R Z7472 u52 52) u80 80),(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R Z5268 u107 107),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u7 Z1996 7),(R Z5777 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6620,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z295,Z4583,Z7791,Z295⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5380,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2295,Z5958,Z2295,Z2295⟩,⟨Z3455,Z6774,Z3455,Z3455⟩⟩,⟨⟨Z483,(R (R Z4961 u27 27) u91 91),Z483,Z483⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5471 u27 27) u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z6142,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,Z6908,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5099 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5615,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2852,(R (R Z6342 u52 52) u80 80),Z2852,Z2852⟩,⟨Z3877,Z7059,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4343 u27 27) u91 91),Z7509,(R u65 Z63 65)⟩,⟨(R Z1020 u92 92),Z5290,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5802 u107 107) u114 114),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u63 Z3228 63),Z6664,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4636,(R Z7821 u52 52),(R u71 Z321 71)⟩,⟨(R u88 Z1221 88),Z5400,(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨(R Z2346 u110 110),Z6002,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3521,Z6803,Z3521,Z3521⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5018,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1581,(R (R Z5490 u27 27) u91 91),Z1581,Z1581⟩,⟨Z2665,Z6188,Z2665,Z2665⟩,⟨Z3758,(R Z6933 u80 80),Z3758,Z3758⟩⟩,⟨⟨(R Z781 u12 12),Z5154,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1876,Z5710,Z1876,Z1876⟩,⟨Z2910,Z6400,Z2910,Z2910⟩,⟨(R Z4098 u114 114),Z7267,(R Z4098 u114 114),(R Z4098 u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4391,(R Z7576 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R (R (R Z5318 u27 27) u91 91) u107 107),Z1067,Z1067⟩,⟨(R Z2157 u46 46),(R Z5826 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3331,(R Z6704 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z364 71),Z4710,(R Z7851 u52 52),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R (R Z5424 u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2454,Z6036,Z2454,Z2454⟩,⟨Z3585,Z6828,Z3585,Z3585⟩⟩,⟨⟨Z629,(R Z5043 u114 114),Z629,Z629⟩,⟨(R u1 Z1677 1),(R Z5533 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6240,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,Z6968,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z854 65),(R Z5181 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5730,Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6462,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4183,Z7334,Z4183,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4275,(R Z7406 u80 80),(R u1 Z16 1)⟩,⟨(R Z913 u114 114),(R (R Z5217 u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1972 u110 110),Z5761,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6585,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z268,Z4535,(R Z7680 u52 52),Z268⟩,⟨(R u88 Z1118 88),(R Z5367 u114 114),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u36 Z2247 36),Z5866,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3413,Z6756,Z3413,Z3413⟩⟩,⟨⟨Z459,(R Z4946 u114 114),Z459,Z459⟩,⟨(R u28 Z1407 28),(R (R (R Z5458 u27 27) u91 91) u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u121 Z2548 121),Z6100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,(R Z6872 u52 52),Z3666,Z3666⟩⟩,⟨⟨Z683,Z5083,Z683,Z683⟩,⟨(R Z1760 u100 100),(R Z5575 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2827 63),(R Z6316 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3858,Z7015,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4320 u27 27) u91 91),(R (R Z7481 u52 52) u80 80),(R u65 Z33 65)⟩,⟨(R u28 Z972 28),Z5273,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z2041 36),Z5784,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z3118 u128 128),Z6628,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4607 u107 107),Z7798,(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5385 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5968,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,(R Z6779 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z491,Z4971,Z491,Z491⟩,⟨Z1487,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1487,Z1487⟩,⟨Z2647,Z6152,Z2647,Z2647⟩,⟨Z3718,(R Z6917 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z725 7),Z5119,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1823 36),(R Z5623 u107 107),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2873 u127 127),Z6356,(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z3881,Z7149,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4350 u27 27) u91 91),Z7536,(R u65 Z67 65)⟩,⟨Z1030,(R Z5298 u114 114),Z1030,Z1030⟩,⟨Z2083,(R Z5808 u107 107),Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6674,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4659,Z7826,(R u71 Z328 71)⟩,⟨(R u88 Z1225 88),(R Z5405 u114 114),(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R u63 Z2404 63),Z6010,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3528,Z6810,Z3528,Z3528⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5025 u107 107),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5495 u27 27) u91 91) u114 114),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2710,Z6206,Z2710,Z2710⟩,⟨Z3763,(R Z6939 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5159 u107 107) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5714,Z1893,Z1893⟩,⟨(R u88 Z2917 88),Z6420,(R u88 Z2917 88),(R u88 Z2917 88)⟩,⟨Z4116,(R Z7285 u52 52),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4405,(R Z7610 u52 52),(R u36 Z160 36)⟩,⟨Z1074,(R (R Z5322 u27 27) u91 91),Z1074,Z1074⟩,⟨(R Z2162 u46 46),Z5833,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3352,Z6714,Z3352,Z3352⟩⟩,⟨⟨Z387,(R Z4912 u107 107),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5428 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2472,Z6048,Z2472,Z2472⟩,⟨Z3593,Z6852,Z3593,Z3593⟩⟩,⟨⟨Z641,Z5048,Z641,Z641⟩,⟨(R u65 Z1694 65),Z5547,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,Z6264,Z2761,Z2761⟩,⟨Z3809,Z6976,Z3809,Z3809⟩⟩,⟨⟨Z875,Z5197,Z875,Z875⟩,⟨Z1937,Z5736,Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z6472,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4211,Z7338,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4290 u114 114),(R Z7428 u80 80),(R u65 Z20 65)⟩,⟨(R Z938 u27 27),Z5230,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1981 7),Z5766,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨Z287,Z4559,Z7772,Z287⟩,⟨(R u7 Z1141 7),Z5371,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,Z5890,Z2254,Z2254⟩,⟨Z3428,(R Z6762 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4952 u27 27) u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R (R Z5462 u27 27) u91 91),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6116,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3675,Z6877,Z3675,Z3675⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5091 u27 27) u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5582,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2834 63),(R Z6324 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3862,Z7021,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4331 u27 27) u91 91),Z7494,(R u1 Z38 1)⟩,⟨(R u88 Z997 88),(R Z5278 u107 107),(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R u36 Z2048 36),(R Z5792 u107 107),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6638,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4623,Z7803,(R u7 Z308 7)⟩,⟨(R u88 Z1209 88),Z5390,(R u88 Z1209 88),(R u88 Z1209 88)⟩,⟨(R Z2321 u61 61),Z5978,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3489,(R Z6788 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4982 u107 107),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1498 u94 94),(R (R Z5481 u27 27) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2656,(R Z6164 u52 52),Z2656,Z2656⟩,⟨Z3733,Z6924,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z748 71),Z5141,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1831 36),Z5630,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6374,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3885,Z7179,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4358 u27 27) u91 91),(R Z7544 u52 52),(R u65 Z71 65)⟩,⟨Z1046,Z5304,Z1046,Z1046⟩,⟨(R u121 Z2115 121),(R Z5817 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z6681 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R Z4682 u114 114),(R Z7830 u52 52),(R u7 Z335 7)⟩,⟨(R u88 Z1229 88),Z5412,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u63 Z2413 63),Z6018,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3534,Z6815,Z3534,Z3534⟩⟩,⟨⟨Z609,Z5031,Z609,Z609⟩,⟨Z1606,(R (R Z5500 u27 27) u91 91),Z1606,Z1606⟩,⟨(R Z2717 u100 100),Z6214,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3780,Z6947,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z830 1),Z5165,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,(R Z5720 u107 107),Z1902,Z1902⟩,⟨(R u57 Z2936 57),Z6430,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4131 u27 27) u91 91),(R Z7295 u80 80),(R (R Z4131 u27 27) u91 91),(R (R Z4131 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z194,Z4427,Z7624,Z194⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5334 u114 114),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2187 u110 110),(R Z5840 u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3372,Z6718,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4922 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1282 u91 91),(R (R (R Z5434 u27 27) u91 91) u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2485,Z6070,Z2485,Z2485⟩,⟨Z3609,Z6858,Z3609,Z3609⟩⟩,⟨⟨Z649,Z5054,Z649,Z649⟩,⟨(R u65 Z1701 65),(R Z5552 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2769,Z6273,Z2769,Z2769⟩,⟨Z3827,Z7001,Z3827,Z3827⟩⟩,⟨⟨Z884,(R Z5202 u114 114),Z884,Z884⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5741 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6484,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4223,Z7367,Z4223,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4298,(R Z7461 u80 80),(R u65 Z25 65)⟩,⟨(R Z943 u27 27),(R Z5262 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6602,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z291,(R Z4567 u114 114),Z7779,Z291⟩,⟨(R u7 Z1148 7),(R Z5376 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2281 76),Z5942,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3446,Z6766,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,(R (R (R Z5467 u27 27) u91 91) u114 114),Z1461,Z1461⟩,⟨Z2613,Z6134,Z2613,Z2613⟩,⟨Z3696,Z6882,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5095 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5602 u114 114),Z1791,Z1791⟩,⟨(R u63 Z2840 63),(R Z6332 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3873,Z7026,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4336 u27 27) u91 91) u107 107),(R Z7499 u52 52),(R u1 Z42 1)⟩,⟨(R u88 Z1008 88),(R Z5283 u107 107),(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨Z2071,(R Z5797 u107 107),Z2071,Z2071⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6650,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4632,(R Z7810 u52 52),(R u7 Z317 7)⟩,⟨(R u88 Z1215 88),Z5394,(R u88 Z1215 88),(R u88 Z1215 88)⟩,⟨Z2339,Z5993,Z2339,Z2339⟩,⟨Z3501,Z6798,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z574 76),Z5008,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1562 63),(R (R Z5485 u27 27) u91 91),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2661,(R Z6174 u80 80),Z2661,Z2661⟩,⟨Z3739,Z6929,Z3739,Z3739⟩⟩,⟨⟨Z773,(R Z5148 u107 107),Z773,Z773⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5639 u114 114),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6386,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,⟨(R (R Z4062 u27 27) u91 91),Z7258,(R (R Z4062 u27 27) u91 91),(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4364 u27 27) u91 91),Z7551,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R Z5313 u27 27) u91 91),Z1054,Z1054⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z6688,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),Z4694,(R Z7844 u52 52),(R u7 Z341 7)⟩,⟨(R u88 Z1233 88),(R (R Z5420 u27 27) u91 91),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6026,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3570,Z6822,Z3570,Z3570⟩⟩,⟨⟨Z623,Z5038,Z623,Z623⟩,⟨Z1659,(R (R Z5506 u27 27) u91 91),Z1659,Z1659⟩,⟨Z2735,(R Z6228 u52 52),Z2735,Z2735⟩,⟨Z3786,Z6954,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z847 65),(R Z5172 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1919 u103 103),(R Z5726 u114 114),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2945 57),(R Z6444 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4166 u114 114),Z7307,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4454,(R Z7632 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5343 u107 107),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2198,Z5848,Z2198,Z2198⟩,⟨Z3378,Z6726,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),Z4932,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1302 28),(R (R Z5438 u27 27) u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6080,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3644,Z6862,Z3644,Z3644⟩⟩,⟨⟨Z653,Z5071,Z653,Z653⟩,⟨Z1712,Z5562,Z1712,Z1712⟩,⟨(R u126 Z2806 126),(R Z6288 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3831,Z7005,Z3831,Z3831⟩⟩,⟨⟨Z891,Z5206,Z891,Z891⟩,⟨Z1956,Z5750,Z1956,Z1956⟩,⟨(R u121 Z2961 121),Z6569,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4235,Z7372,Z4235,Z4235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4255 u27 27) u91 91),Z7396,(R u1 Z12 1)⟩,⟨Z904,(R (R Z5214 u27 27) u91 91),Z904,Z904⟩,⟨Z1966,(R Z5757 u107 107),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6580,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z247,Z4524,(R Z7671 u52 52),Z247⟩,⟨Z1112,Z5363,Z1112,Z1112⟩,⟨Z2243,(R Z5858 u114 114),Z2243,Z2243⟩,⟨Z3386,Z6750,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u94 94),(R (R (R Z5455 u27 27) u91 91) u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2518 57),Z6092,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z6867 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5080,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1743,Z5570,Z1743,Z1743⟩,⟨(R Z2821 u114 114),(R Z6302 u80 80),(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z3839,Z7011,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4316 u27 27) u91 91),(R Z7474 u80 80),(R u65 Z30 65)⟩,⟨(R Z968 u91 91),Z5270,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u7 Z1997 7),Z5779,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R Z6622 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z296,(R Z4591 u107 107),(R Z7792 u52 52),Z296⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5382 u107 107),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2306,Z5962,Z2306,Z2306⟩,⟨Z3456,Z6776,Z3456,Z3456⟩⟩,⟨⟨Z484,(R (R Z4962 u27 27) u91 91),Z484,Z484⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5473 u27 27) u91 91) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2637 u52 52),Z6144,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3713,Z6911,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5100 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1819 36),(R Z5618 u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2855,(R (R Z6344 u52 52) u80 80),Z2855,Z2855⟩,⟨Z3878,(R Z7073 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4345 u27 27) u91 91) u114 114),Z7531,(R u65 Z64 65)⟩,⟨Z1023,Z5293,Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5803 u107 107) u114 114),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u63 Z3229 63),(R Z6666 u52 52),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4643,Z7823,(R u71 Z324 71)⟩,⟨(R u88 Z1222 88),Z5401,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2347,Z6004,Z2347,Z2347⟩,⟨Z3522,(R Z6804 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5019,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1582,(R (R Z5491 u27 27) u91 91),Z1582,Z1582⟩,⟨Z2697,Z6198,Z2697,Z2697⟩,⟨Z3759,(R Z6934 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R Z783 u12 12),Z5155,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1879,(R Z5711 u114 114),Z1879,Z1879⟩,⟨(R u88 Z2911 88),Z6404,(R u88 Z2911 88),(R u88 Z2911 88)⟩,⟨Z4103,(R Z7270 u52 52),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4392,Z7597,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R (R Z5319 u27 27) u91 91),Z1070,Z1070⟩,⟨(R Z2159 u46 46),Z5828,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3335,Z6708,Z3335,Z3335⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4711,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u57 Z1245 57),(R (R (R Z5425 u27 27) u91 91) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2459,Z6040,Z2459,Z2459⟩,⟨Z3586,Z6848,Z3586,Z3586⟩⟩,⟨⟨Z631,(R Z5044 u114 114),Z631,Z631⟩,⟨(R u1 Z1678 1),Z5538,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2751,Z6244,Z2751,Z2751⟩,⟨Z3805,Z6973,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z856 65),Z5183,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z5732 u114 114),Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z6464,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4193 u27 27) u91 91),Z7335,(R (R Z4193 u27 27) u91 91),(R (R Z4193 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4278 u107 107),(R Z7411 u80 80),(R u1 Z17 1)⟩,⟨(R Z914 u114 114),(R (R Z5218 u27 27) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1974 u110 110),(R Z5762 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6586,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z269,Z4539,(R Z7683 u52 52),Z269⟩,⟨Z1121,Z5368,Z1121,Z1121⟩,⟨Z2248,Z5869,Z2248,Z2248⟩,⟨Z3422,Z6757,Z3422,Z3422⟩⟩,⟨⟨(R Z461 u12 12),Z4947,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1409 28),(R (R Z5459 u27 27) u91 91),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2550 121),Z6104,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3668,Z6874,Z3668,Z3668⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5086,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5577,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2828,(R Z6318 u80 80),Z2828,Z2828⟩,⟨Z3859,Z7016,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4327 u27 27) u91 91),(R (R Z7484 u52 52) u80 80),(R u65 Z34 65)⟩,⟨Z973,Z5274,Z973,Z973⟩,⟨(R u36 Z2042 36),Z5786,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6632,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4611 u107 107),Z7799,(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5386 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5972 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3471,(R Z6780 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z493,(R Z4973 u114 114),Z493,Z493⟩,⟨(R Z1495 u94 94),(R (R (R Z5477 u27 27) u91 91) u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2649,Z6158,Z2649,Z2649⟩,⟨Z3719,Z6919,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z742 71),Z5120,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1825 36),Z5625,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2874 u103 103),Z6368,(R Z2874 u103 103),(R Z2874 u103 103)⟩,⟨Z3882,Z7154,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4354 u27 27) u91 91),(R Z7537 u52 52),(R u65 Z68 65)⟩,⟨Z1032,(R Z5299 u114 114),Z1032,Z1032⟩,⟨(R u57 Z2086 57),(R Z5811 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6676,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4667,Z7827,(R u71 Z330 71)⟩,⟨(R u88 Z1226 88),(R Z5406 u114 114),(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨Z2406,Z6012,Z2406,Z2406⟩,⟨Z3530,Z6811,Z3530,Z3530⟩⟩,⟨⟨Z599,(R Z5026 u107 107),Z599,Z599⟩,⟨(R Z1603 u127 127),(R (R (R Z5496 u27 27) u91 91) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6208,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3775,(R Z6941 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z817 1),(R Z5161 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z5715,Z1894,Z1894⟩,⟨(R u88 Z2920 88),Z6422,(R u88 Z2920 88),(R u88 Z2920 88)⟩,⟨Z4123,Z7286,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4407,Z7613,(R Z162 u12 12)⟩,⟨Z1075,(R (R Z5323 u27 27) u91 91),Z1075,Z1075⟩,⟨Z2164,Z5835,Z2164,Z2164⟩,⟨Z3353,Z6715,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),Z4913,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R Z5429 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6052,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3594,(R Z6854 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z644,Z5049,Z644,Z644⟩,⟨(R u65 Z1695 65),Z5548,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2764,Z6266,Z2764,Z2764⟩,⟨Z3823,Z6977,Z3823,Z3823⟩⟩,⟨⟨Z877,Z5198,Z877,Z877⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5738 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6474,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4215,Z7340,Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4291 u114 114),(R Z7453 u80 80),(R u65 Z21 65)⟩,⟨Z940,Z5245,Z940,Z940⟩,⟨(R u7 Z1984 7),(R Z5768 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6594 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z288,Z4562,(R Z7774 u52 52),Z288⟩,⟨(R u7 Z1143 7),(R Z5373 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2256 36),Z5898,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3441,Z6763,Z3441,Z3441⟩⟩,⟨⟨Z476,(R (R Z4953 u27 27) u91 91),Z476,Z476⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R (R Z5464 u27 27) u91 91) u107 107),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6118,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3677,Z6878,Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5092 u27 27) u91 91),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1765,Z5598,Z1765,Z1765⟩,⟨(R u63 Z2836 63),(R Z6328 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3863,Z7022,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4332 u27 27) u91 91),Z7495,(R u1 Z39 1)⟩,⟨Z999,(R (R Z5279 u107 107) u114 114),Z999,Z999⟩,⟨(R u36 Z2049 36),(R Z5793 u107 107),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6644,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4627 u114 114),(R Z7806 u52 52),(R u7 Z309 7)⟩,⟨(R u88 Z1210 88),(R Z5391 u114 114),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2332,Z5980,Z2332,Z2332⟩,⟨Z3493,(R (R Z6791 u52 52) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4985 u114 114),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1553,(R (R (R Z5482 u27 27) u91 91) u114 114),Z1553,Z1553⟩,⟨Z2658,Z6166,Z2658,Z2658⟩,⟨Z3735,Z6925,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z749 71),(R Z5142 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1833 36),(R Z5632 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2878,Z6376,Z2878,Z2878⟩,⟨Z3886,(R Z7189 u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4359 u27 27) u91 91),Z7545,Z88⟩,⟨Z1047,Z5305,Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z5818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6682 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),(R Z4683 u114 114),(R Z7832 u52 52),(R u7 Z336 7)⟩,⟨(R u88 Z1230 88),Z5413,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u63 Z2415 63),Z6020,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3564,(R Z6816 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z618,Z5032,Z618,Z618⟩,⟨(R u28 Z1612 28),(R (R Z5501 u27 27) u91 91),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6216,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3782,Z6951,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z840 65),(R Z5166 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,(R Z5721 u107 107),Z1903,Z1903⟩,⟨(R u57 Z2939 57),Z6432,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4150,(R Z7298 u80 80),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4435 u107 107),(R Z7625 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5336,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R Z2188 u110 110),(R Z5841 u114 114),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3373,Z6723,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z405 1),Z4927,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,(R (R Z5435 u27 27) u91 91),Z1288,Z1288⟩,⟨(R (R Z2501 u110 110) u128 128),Z6072,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3613,Z6859,Z3613,Z3613⟩⟩,⟨⟨Z650,(R (R Z5058 u27 27) u91 91),Z650,Z650⟩,⟨(R u65 Z1703 65),(R Z5557 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2770,Z6276,Z2770,Z2770⟩,⟨Z3828,Z7002,Z3828,Z3828⟩⟩,⟨⟨Z885,Z5203,Z885,Z885⟩,⟨(R (R Z1950 u46 46) u54 54),Z5743,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z6486 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4227,(R Z7368 u52 52),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4299,(R Z7463 u80 80),(R u65 Z26 65)⟩,⟨Z950,Z5263,Z950,Z950⟩,⟨(R u7 Z1992 7),(R Z5774 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6604,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z292,Z4571,(R Z7780 u52 52),Z292⟩,⟨(R u7 Z1149 7),Z5377,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2284 76),Z5950,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3451,Z6767,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4958 u27 27) u91 91),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1464,(R (R Z5468 u27 27) u91 91),Z1464,Z1464⟩,⟨Z2629,Z6136,Z2629,Z2629⟩,⟨Z3707,(R Z6883 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5609,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u63 Z2842 63),(R Z6334 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3874,Z7028,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4339 u27 27) u91 91),Z7500,(R u1 Z43 1)⟩,⟨(R u88 Z1009 88),Z5285,(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨Z2072,(R Z5798 u107 107),Z2072,Z2072⟩,⟨(R u126 Z3197 126),Z6652,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4633,(R Z7813 u52 52),(R u71 Z318 71)⟩,⟨(R u88 Z1217 88),Z5395,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2342 u110 110),Z5996,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3503,Z6799,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z576 76),Z5010,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1563 63),(R (R Z5486 u27 27) u91 91),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2662,(R Z6176 u80 80),Z2662,Z2662⟩,⟨Z3741,(R Z6930 u52 52),Z3741,Z3741⟩⟩,⟨⟨Z774,Z5149,Z774,Z774⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5641 u114 114),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),Z6392,(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩,⟨(R (R Z4063 u27 27) u91 91),Z7261,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4379,Z7560,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R (R Z5314 u27 27) u91 91),Z1056,Z1056⟩,⟨Z2136,(R Z5823 u114 114),Z2136,Z2136⟩,⟨Z3323,Z6690,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),Z4695,(R Z7846 u52 52),(R u7 Z343 7)⟩,⟨(R u88 Z1234 88),(R (R Z5421 u27 27) u91 91),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6028,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3581,Z6823,Z3581,Z3581⟩⟩,⟨⟨Z625,Z5039,Z625,Z625⟩,⟨(R u1 Z1663 1),Z5513,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6232,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3787,Z6959,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z849 65),Z5174,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u103 103),Z5727,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u57 Z2946 57),Z6448,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4167 u114 114),Z7320,(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4455,Z7652,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1103 88),Z5344,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2207,Z5850,Z2207,Z2207⟩,⟨Z3380,Z6728,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),Z4933,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1313 u30 30),(R (R Z5439 u27 27) u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6081,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3645,Z6863,Z3645,Z3645⟩⟩,⟨⟨Z654,(R (R Z5073 u27 27) u91 91),Z654,Z654⟩,⟨(R u36 Z1723 36),Z5563,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2807 126),Z6292,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3832,Z7006,Z3832,Z3832⟩⟩,⟨⟨Z892,(R (R Z5209 u27 27) u91 91),Z892,Z892⟩,⟨Z1957,(R Z5753 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6572,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4239,(R Z7375 u52 52),Z4239,Z4239⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36721 ok36721)
