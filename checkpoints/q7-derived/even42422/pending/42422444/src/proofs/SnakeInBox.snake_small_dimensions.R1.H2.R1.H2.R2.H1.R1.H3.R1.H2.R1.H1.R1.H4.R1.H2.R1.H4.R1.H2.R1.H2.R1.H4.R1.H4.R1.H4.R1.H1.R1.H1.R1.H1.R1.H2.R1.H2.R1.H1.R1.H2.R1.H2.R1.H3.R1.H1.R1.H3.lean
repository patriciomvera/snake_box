import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s35960 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967089180) (lf 7305703363693911605260) (lf 90117)) (node (lf 26940786663433) (lf 7822194192156302082076) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 109959619084340) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 138004682342412) (lf 811091) (lf 811091))) (node (node (lf 42334217805837) (lf 981879286095626284) (lf 7674755343157132083220) (lf 42334217805837)) (node (lf 4362477613) (lf 8265123215508996046876) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 9150620988537844842550) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884832141406) (lf 1130531061228175402) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 14161240211) (lf 116553870163979) (lf 7453232293481722200100) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 105561572507688) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832804045) (lf 8265123235300205346880) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 693635708220506120) (lf 3506477) (lf 3506477))) (node (node (lf 516127) (lf 1008922873824018516) (lf 1044936280431722544) (lf 516127)) (node (lf 14295834821) (lf 864785694911365164) (lf 14295834821) (lf 14295834821)) (node (lf 135805726941383) (lf 1008922871877861460) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 108863999754248) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138823) (lf 1008892087766876188) (lf 6272568606372032331796) (lf 1138823)) (node (lf 90068884532267570048622602) (lf 7084369465202851627036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 1117012562409111604) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 138001058545686) (lf 958549) (lf 958549))) (node (node (lf 7527046286980976582794) (lf 105562176487476) (lf 8191102048734865047574) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 94561892663336) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 1035937872303685690) (lf 14832804037) (lf 14832804037)) (node (lf 3449251) (lf 111063023394890) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 8456192011) (lf 936849888569327652) (lf 954848892909928580)) (node (lf 106115691372703) (lf 1008922871206674472) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 918844282260521032) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 765694402843820040) (lf 3440955) (lf 3440955))) (node (node (lf 237585) (lf 1117012563415990362) (lf 909834889216999492) (lf 237585)) (node (lf 15503794375) (lf 8265096202707324796972) (lf 15503794375) (lf 15503794375)) (node (lf 8121032777) (lf 119855224012890) (lf 8121032777) (lf 8121032777)) (node (lf 3359083) (lf 1044942872669356040) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 9328558120) (lf 7674539170375017906196) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 85769020981276) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448519) (lf 1008906378532044854) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583272) (lf 1130512368456482842) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695879) (lf 9060565044) (lf 8560172038198548529174) (lf 1695879)) (node (lf 101717107957927) (lf 119852807651368) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843413) (lf 1035947767908483130) (lf 1843413) (lf 1843413)) (node (lf 3211535) (lf 138004682752062) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 918844284206678088) (lf 909828290939273254) (lf 50031738740763)) (node (lf 869299194305118384) (lf 136347495776296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007363) (lf 1008916276150272072) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 1044919782924828680) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 126453166194790) (lf 7674728344649111994430) (lf 12013838499)) (node (lf 12101532530700077006856) (lf 918834384642424884) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1941613) (lf 81372115009544) (lf 1941613) (lf 1941613)) (node (lf 3424627) (lf 6051198665889813790732) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 855785094202769428) (lf 1368199)) (node (lf 8707709976289488486564) (lf 8486403079600620503068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448785) (lf 900819989488533558) (lf 5436448785) (lf 5436448785)) (node (lf 1007707) (lf 1130507971215212582) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 1008906381149601846) (lf 828755800259641370) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 100064014286888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388194831515674) (lf 8265042170506912530496) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195173) (lf 138004683014238) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 954875280517398604) (lf 8560081977201117233194) (lf 15944730714125)) (node (lf 15235326147) (lf 7822239236948668891180) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 981896877409255500) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 999890383049900040) (lf 3457357) (lf 3457357))) (node (node (lf 30239724216359) (lf 85765799608348) (lf 8560226107782356140102) (lf 30239724216359)) (node (lf 58829979607107) (lf 900825483422728244) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315726417) (lf 138002668584968) (lf 7315726417) (lf 7315726417)) (node (lf 3473789) (lf 6272586616372495335436) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 155659) (lf 85765799510027) (lf 891813890684928012) (lf 155659)) (node (lf 57727649128485) (lf 819740897712701468) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124496039062568972) (lf 112157300195380) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056439) (lf 1130496974890811412) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017453136398098442) (lf 1035922479140667403) (lf 8560226080294565445652) (lf 81000834017453136398098442)) (node (lf 91880723694654925561987088) (lf 981870489130188828) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 1116992771602710582) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 909823889604427824) (lf 17249018081) (lf 17249018081))) (node (node (lf 46731190509587) (lf 119856096297018) (lf 6494019616045590200356) (lf 46731190509587)) (node (lf 1564735) (lf 1008916274136809512) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 981890280339488832) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 101165002031112) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 116555346771979) (lf 7453376415266868084784) (lf 6375596059)) (node (lf 13758931077) (lf 8265042159511796252716) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266394278) (lf 9150621005030519259220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244383) (lf 127555697704968) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1204363) (lf 85771235967004) (lf 7305586274501646270484) (lf 1204363)) (node (lf 11476942986) (lf 8043600157037493141532) (lf 11476942986) (lf 11476942986)) (node (lf 8707800064226900869260) (lf 1117015860944044084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 1130517865746268182) (lf 8121147495) (lf 8121147495))) (node (node (lf 253959) (lf 112159514787892) (lf 855785094336987158) (lf 253959)) (node (lf 1387172460461703204) (lf 981879282806915112) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1827027) (lf 954875276826345530) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 114361558327376) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856606773254) (lf 981890277923356679) (lf 7453340379872779288612) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 116556688949288) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321437) (lf 8265096218100487585864) (lf 15101321437) (lf 15101321437)) (node (lf 3211583) (lf 882787994900283400) (lf 3211583) (lf 3211583))) (node (node (lf 6510092317) (lf 1035951066443415563) (lf 909835988728627270) (lf 6510092317)) (node (lf 1646665) (lf 981879283881033772) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 1117015860944126048) (lf 16712016103) (lf 16712016103)) (node (lf 3506539) (lf 130855171833864) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000375941) (lf 105557411561483) (lf 8560027921910960783380) (lf 10000375941)) (node (lf 97318390292621) (lf 7527136358968959959068) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 7822284278442500816950) (lf 14966972619) (lf 14966972619)) (node (lf 141303956300009) (lf 138004682457114) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1140957193) (lf 136347495333899) (lf 8560181045397803286550) (lf 1140957193)) (node (lf 135802505339063) (lf 136347495333928) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040033) (lf 1035951066443415610) (lf 2040033) (lf 2040033)) (node (lf 3326223) (lf 1130514570432561222) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 981894678989979720) (lf 130854233096230) (lf 85232590957989897477251082)) (node (lf 1153027620231119024) (lf 864785690750517292) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638225061) (lf 109959619362888) (lf 15638225061) (lf 15638225061)) (node (lf 3293511) (lf 101166075904008) (lf 3293511) (lf 3293511))) (node (node (lf 15235080355) (lf 126452293746699) (lf 8191264200311683235902) (lf 15235080355)) (node (lf 14027399367) (lf 1035927976698888244) (lf 14027399367) (lf 14027399367)) (node (lf 893005) (lf 137998775795720) (lf 893005) (lf 893005)) (node (lf 3408249) (lf 828743704692031500) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760605864921497911300) (lf 9329164328) (lf 936849887495585812) (lf 79791760605864921497911300)) (node (lf 8707709976289488437388) (lf 7822338307344378200092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 918834386655871030) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 1130525563401519142) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 100064618692662) (lf 1044936278955327514) (lf 1812111379)) (node (lf 136902151184567) (lf 119852807700520) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 900825487046672448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 693631310173929480) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186381) (lf 1008918476045942860) (lf 7453340383171314171946) (lf 103914386186381)) (node (lf 15235375299) (lf 819749698637578284) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238713586335814) (lf 1008918475173527628) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3244369) (lf 855777391849848840) (lf 3244369) (lf 3244369))) (node (node (lf 88859811084653856798556166) (lf 954848888546983964) (lf 1071978770661621834) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 1008911876090232884) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317388120112) (lf 666609718516678668) (lf 202317388120112) (lf 202317388120112)) (node (lf 3383707) (lf 7453178237092054122508) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 900805696441352220) (lf 7453340366678639755276) (lf 548883)) (node (lf 10920940892388331913224) (lf 918820090991247388) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724082829) (lf 1008922871206674484) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 1130512368053829652) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 1116987273641295883) (lf 7010456384819777716246) (lf 112711552868493)) (node (lf 11879678096) (lf 1008892086894460956) (lf 11879678096) (lf 11879678096)) (node (lf 1531287650685304900) (lf 981890277923356730) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3162371) (lf 1130517867491098672) (lf 3162371) (lf 3162371))) (node (node (lf 46731190509573) (lf 126453166161978) (lf 8560054952304818077732) (lf 46731190509573)) (node (lf 69823350956079) (lf 109959619084328) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701903) (lf 9150620994035402981440) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506485) (lf 909808493555515400) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 1117009265149542484) (lf 1071984266475012144) (lf 10671579287)) (node (lf 56630151028807) (lf 900814491930394668) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 1117009264277127252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 909831583300042760) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 85770362912779) (lf 8559964871516177481748) (lf 1597587)) (node (lf 59926672416811) (lf 819740902544556060) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 126452293746740) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 1130494776270176282) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 119855827861556) (lf 936849887629803542) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1116987273641295912) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 1117004865827602490) (lf 2023647) (lf 2023647)) (node (lf 3326217) (lf 16846274744) (lf 3326217) (lf 3326217))) (node (node (lf 188437) (lf 1035933474257109003) (lf 828759099599880230) (lf 188437)) (node (lf 175926223028272) (lf 1117012562409111592) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821457) (lf 8265123239698251857992) (lf 17248821457) (lf 17248821457)) (node (lf 3408193) (lf 999881586956746760) (lf 3408193) (lf 3408193))) (node (node (lf 10625756967207314882576) (lf 123154631311456) (lf 936859785516154954) (lf 10625756967207314882576)) (node (lf 57729796874311) (lf 9150593961442522431532) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093896) (lf 1117019159881777254) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408241) (lf 130855440302088) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221666949) (lf 116557561364520) (lf 7674593213570546450452) (lf 13221666949)) (node (lf 103915728511141) (lf 8486367050803601473564) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 9150449851752004452406) (lf 16040845519) (lf 16040845519)) (node (lf 17249018089) (lf 1130512369127571492) (lf 17249018089) (lf 17249018089))) (node (node (lf 139273) (lf 100064886734902) (lf 1071967772055519254) (lf 139273)) (node (lf 105015642841255) (lf 900819985864507432) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950537) (lf 1117019159478976570) (lf 16711950537) (lf 16711950537)) (node (lf 3277083) (lf 1130517869235929162) (lf 3277083) (lf 3277083))) (node (node (lf 711654513434574986) (lf 1035937874518523976) (lf 7453376409769309945894) (lf 711654513434574986)) (node (lf 5033730115) (lf 981879282806980652) (lf 5033730115) (lf 5033730115)) (node (lf 15906709669) (lf 8486457149184428113996) (lf 15906709669) (lf 15906709669)) (node (lf 3490121) (lf 130852889853960) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 136348770959466) (lf 8560199085085080240196) (lf 1351717)) (node (lf 128107132035269) (lf 105557411708980) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941677) (lf 138000118136840) (lf 1941677) (lf 1941677)) (node (lf 3506553) (lf 7453151215494289850380) (lf 3506553) (lf 3506553)))) (node (node (node (lf 352267) (lf 94561892663307) (lf 7453340371076686266388) (lf 352267)) (node (lf 3154468903) (lf 9150503880653881835548) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 8486457137089800208438) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105581) (lf 101166479269930) (lf 2105581) (lf 2105581))) (node (node (lf 10134659219) (lf 1116992772475125814) (lf 8560172040397571784730) (lf 10134659219)) (node (lf 16644513974) (lf 136347495383080) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 918839884214009920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522857) (lf 792710503452475400) (lf 3522857) (lf 3522857))) (node (node (lf 990878240020267148) (lf 112157300195339) (lf 7674755355251759988778) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 94565114003500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 1117004865827848268) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 855780690384781320) (lf 3424597) (lf 3424597))) (node (node (lf 127005875298467) (lf 85769020833820) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300426) (lf 105561572507700) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958563) (lf 1130496974353940492) (lf 958563) (lf 958563)) (node (lf 3506559) (lf 7453223273088327909388) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 1071984264059093004) (lf 1138821)) (node (lf 58827831894059) (lf 1035913683047710748) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323589) (lf 116556688949300) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 1130493676490096662) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 100064886702132) (lf 7453223278585886048278) (lf 112711552966797)) (node (lf 3691421747) (lf 85770363551772) (lf 3691421747) (lf 3691421747)) (node (lf 14295916741) (lf 105561572507706) (lf 14295916741) (lf 14295916741)) (node (lf 3260675) (lf 138004682637360) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 136347495383047) (lf 7453277329477995986980) (lf 85771907383428)) (node (lf 96111964126363120197550110) (lf 112157300195368) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 1116998269160849472) (lf 15101321435) (lf 15101321435)) (node (lf 3424567) (lf 130851815981064) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 1008926172627337306) (lf 936853188446388286) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 918828889097732140) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274537) (lf 1008926171754922074) (lf 7047274537) (lf 7047274537)) (node (lf 3359079) (lf 891820483057057800) (lf 3359079) (lf 3359079)))) (node (node (node (lf 872488965) (lf 94567328481320) (lf 828747003763834900) (lf 872488965)) (node (lf 26941055082509) (lf 954848888547131420) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 864791188308705334) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 101165405528090) (lf 2023655) (lf 2023655))) (node (node (lf 1695889) (lf 123154631229492) (lf 8191210135125922136086) (lf 1695889)) (node (lf 11437512784544503578662) (lf 105557411659816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023575) (lf 116555346772026) (lf 2023575) (lf 2023575)) (node (lf 3260685) (lf 1130514569895690302) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 1116998268757737479) (lf 1071953479477887014) (lf 1269787)) (node (lf 141300197744825) (lf 1117015860944044072) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024035) (lf 981894678385999944) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 882790193923571720) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 123153758814219) (lf 1044949475108126800) (lf 2886000675)) (node (lf 44535120437257) (lf 1116987274044571692) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992207901063921706) (lf 138002668888144) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3506545) (lf 1044957166320730120) (lf 3506545) (lf 3506545)))) (node (node (node (lf 188423) (lf 126452897726504) (lf 8560054943508725055508) (lf 188423)) (node (lf 130304007577741) (lf 7527172387765978988572) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 8265042165009354391606) (lf 5436465225) (lf 5436465225)) (node (lf 1153058410315186360) (lf 138004682539044) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 663569) (lf 918834388870463542) (lf 6493992588950267789338) (lf 663569)) (node (lf 135802505322647) (lf 1008906378532012072) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 136347898544186) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 1130525566220091472) (lf 3522845) (lf 3522845))) (node (node (lf 981871590588432522) (lf 109960491778120) (lf 1071971071664193574) (lf 981871590588432522)) (node (lf 6644359235) (lf 819749694074175532) (lf 6644359235) (lf 6644359235)) (node (lf 129757943185572) (lf 8265123241897275113548) (lf 129757943185572) (lf 129757943185572)) (node (lf 3342667) (lf 882796790993436680) (lf 3342667) (lf 3342667))) (node (node (lf 10773096719422698307588) (lf 136347898544139) (lf 1071984267817189444) (lf 10773096719422698307588)) (node (lf 1663051) (lf 123151745237044) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 138001863180296) (lf 16040902862) (lf 16040902862)) (node (lf 3375485) (lf 1071938084570038284) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1400971) (lf 900814492534374444) (lf 7674728321559367811092) (lf 1400971)) (node (lf 3288719401) (lf 8486457122796149047324) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 981884781439172662) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 1130514568553513002) (lf 1941693) (lf 1941693))) (node (node (lf 10403111059) (lf 109960223064122) (lf 8560226083593100328986) (lf 10403111059)) (node (lf 32439015923739) (lf 981890277923356712) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 8486457142587358347328) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 891789696731021320) (lf 3260715) (lf 3260715))) (node (node (lf 990895282651824268) (lf 1117004867103031372) (lf 855785096081817648) (lf 990895282651824268)) (node (lf 13758931139) (lf 7822284272944942678060) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 981901274113589332) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 1044931877552914440) (lf 3359067) (lf 3359067))) (node (node (lf 126456052375686) (lf 6715389547731715719196) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388921925) (lf 1008916274136809524) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 1130514566540247052) (lf 974931) (lf 974931)) (node (lf 136348770959367) (lf 828755799320117260) (lf 136348770959367) (lf 136348770959367)))))) (node (node (node (node (node (lf 155653) (lf 85765396856843) (lf 7453277316283856453644) (lf 155653)) (node (lf 57727649128487) (lf 8043555121041219354652) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688531386436) (lf 954875276826345524) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811059) (lf 1130485979774369812) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 1008900883591462956) (lf 8191264177221939052564) (lf 80999653353768227677749252)) (node (lf 35737416572945) (lf 8486484144393913319452) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 1035927978309894198) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884832141374) (lf 138004682588202) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 7748434236364146507923) (lf 116557561364538) (lf 7674593222366639472676) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 918844280247222312) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 8486484164185122619456) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 738671705165299720) (lf 3522861) (lf 3522861))) (node (node (lf 778271) (lf 1008922874092453972) (lf 7453340386469849055280) (lf 778271)) (node (lf 13490495621) (lf 7527172396562072010796) (lf 13490495621) (lf 13490495621)) (node (lf 135805726941351) (lf 9150593983432754987092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539291) (lf 111063023042568) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204359) (lf 1035913683047514123) (lf 6493929535256949604372) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 7379517370382741323804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 119855223881780) (lf 130305886822541) (lf 130305886822541)) (node (lf 958517) (lf 1130507970141470742) (lf 958517) (lf 958517))) (node (node (lf 7527046286980775231620) (lf 105557411659787) (lf 7453250300183650320406) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 864785690750451752) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 109958276907066) (lf 14832803989) (lf 14832803989)) (node (lf 3482023) (lf 111063023444042) (lf 3482023) (lf 3482023))) (node (node (lf 116558702747780) (lf 9329164346) (lf 999900283352629284) (lf 116558702747780)) (node (lf 105565935550622) (lf 1035944469373550632) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843297) (lf 9150503904843137646664) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 792716001010696200) (lf 3473723) (lf 3473723))) (node (node (lf 532509) (lf 1117012562409111563) (lf 936856486981271620) (lf 532509)) (node (lf 15503777987) (lf 954857686116761644) (lf 15503777987) (lf 15503777987)) (node (lf 8121032745) (lf 1117012562812010586) (lf 8121032745) (lf 8121032745)) (node (lf 3391851) (lf 909835981346619400) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630618117) (lf 100064886702120) (lf 6125057704176870785044) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 1116978477548388380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 100062672142390) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988264583272) (lf 1130514567479771162) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695903) (lf 7113965579) (lf 7453376400973216923670) (lf 1695903)) (node (lf 101717107957911) (lf 123151745187880) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745097) (lf 119853881704506) (lf 1745097) (lf 1745097)) (node (lf 3244303) (lf 1130512371275055172) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 918844284475113544) (lf 936849888703545382) (lf 50031738707987)) (node (lf 9445602264933595545776) (lf 8456585256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 9150620998433449492552) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 747687700647411720) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 1117019160485757030) (lf 7453376422963449479230) (lf 15235063971)) (node (lf 114912455614661) (lf 954863182198259764) (lf 114912455614661) (lf 114912455614661)) (node (lf 893035) (lf 137998641561608) (lf 893035) (lf 893035)) (node (lf 3473779) (lf 6124985642184786214924) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 136347495235595) (lf 882806691967041556) (lf 1630343)) (node (lf 8707655931444491223180) (lf 900805694495195164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 7822338321638029361206) (lf 6510223433) (lf 6510223433)) (node (lf 1007675) (lf 1130512369261789222) (lf 1007675) (lf 1007675))) (node (node (lf 114361021636748) (lf 1008906381418037302) (lf 7453250302382673575962) (lf 114361021636748)) (node (lf 9076626847213796245654) (lf 105557411708968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 8486403099391829803072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 138004683096168) (lf 3162407) (lf 3162407))) (node (node (lf 1946329101) (lf 981896878281670732) (lf 909828291207708714) (lf 1946329101)) (node (lf 13624729795) (lf 8043600165833586163756) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8486511192379956658252) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 1044926379994693640) (lf 3490125) (lf 3490125))) (node (node (lf 56628540153895) (lf 864776894657396764) (lf 1071984267951407174) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 918839882200645684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315529777) (lf 138003608223752) (lf 7315529777) (lf 7315529777)) (node (lf 3506557) (lf 828747003226963980) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286731) (lf 85771235573788) (lf 909828289194442764) (lf 286731)) (node (lf 57727112224777) (lf 85765799706652) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531337228) (lf 1117004865827602484) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023651) (lf 101165002874900) (lf 2023651) (lf 2023651))) (node (node (lf 86321394720901) (lf 1035922481624170540) (lf 1071971070456234004) (lf 86321394720901)) (node (lf 106114751766673) (lf 8486511165991677591580) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 900825483422728250) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 909823890007081008) (lf 17249018049) (lf 17249018049))) (node (node (lf 3557007381) (lf 123154631229498) (lf 7305676355290286866468) (lf 3557007381)) (node (lf 35738356244535) (lf 1035937872303685672) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 8486511185782886891584) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 855765297221763080) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 116557561544788) (lf 8191264192615101841456) (lf 4228112407)) (node (lf 14295801989) (lf 8486403088396713525292) (lf 14295801989) (lf 14295801989)) (node (lf 8781695141208057757862) (lf 1035944470984310868) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277151) (lf 15973416968) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 1116978478555529244) (lf 7453160227091591118868) (lf 1335435)) (node (lf 1417261) (lf 8264961085922410414108) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 123153758814260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 1130525562327777302) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 116557292929076) (lf 882806692101259286) (lf 385055)) (node (lf 1387172460461703188) (lf 1008900880973791272) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728711) (lf 981896874993221690) (lf 1728711) (lf 1728711)) (node (lf 3178761) (lf 138002669437008) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 1008911876090232839) (lf 1071984265669705764) (lf 12282159251)) (node (lf 12819284126) (lf 1008926169741606952) (lf 12819284126) (lf 12819284126)) (node (lf 15101321425) (lf 8486457146985404858440) (lf 15101321425) (lf 15101321425)) (node (lf 3277119) (lf 891795194289242120) (lf 3277119) (lf 3277119))) (node (node (lf 532497) (lf 1035951068926492768) (lf 936857586492899398) (lf 532497)) (node (lf 44535120453701) (lf 9150566939844758159404) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 123153758896224) (lf 15638257865) (lf 15638257865)) (node (lf 3539307) (lf 936859778536783880) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 105562444922920) (lf 6494001592850987663380) (lf 11074117765)) (node (lf 130304007577771) (lf 7822284264148849655836) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 8043645207327418089526) (lf 16040714443) (lf 16040714443)) (node (lf 16712130793) (lf 1130494776941264932) (lf 16712130793) (lf 16712130793))) (node (node (lf 139277) (lf 136348770959412) (lf 7674755344256643710998) (lf 139277)) (node (lf 101717107859607) (lf 8456142888) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040009) (lf 123152416636986) (lf 2040009) (lf 2040009)) (node (lf 3227927) (lf 1130517868967493702) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 981894679258415176) (lf 7453340380972290916390) (lf 85232590957989897410068490)) (node (lf 1153027620096901296) (lf 900814488306352172) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906660549) (lf 1117002667207360584) (lf 15906660549) (lf 15906660549)) (node (lf 3342663) (lf 891802890870751240) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 126453166358630) (lf 7674737355146901635140) (lf 12013887651)) (node (lf 128107132035271) (lf 100062672109620) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 137999044263944) (lf 892973) (lf 892973)) (node (lf 3424633) (lf 7010429357724455305228) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138699) (lf 94561490010123) (lf 999900282278887444) (lf 1138699)) (node (lf 3288719403) (lf 8265060165114212745244) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 9150503894947532996662) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056429) (lf 130853024735270) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 100062672109579) (lf 7453340374375221149722) (lf 1812127763)) (node (lf 12886417590) (lf 123151745237032) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029675162) (lf 7822338327135587500096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 738667307118723080) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 1035940073541779532) (lf 1071961176327831594) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 864785690750566444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238713586335782) (lf 1035940071595622476) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3342673) (lf 891806189405683720) (lf 3342673) (lf 3342673))) (node (node (lf 88859811120682653817520134) (lf 981870486713860124) (lf 8560289163674697580624) (lf 88859811120682653817520134)) (node (lf 120410416439491) (lf 1035933474257109044) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317387923504) (lf 666609718919331852) (lf 202317387923504) (lf 202317387923504)) (node (lf 3408255) (lf 7674539165976971395084) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548899) (lf 900805696709787676) (lf 7674728317161321299980) (lf 548899)) (node (lf 1400875) (lf 954848888547082268) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 1035944469373550644) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056403) (lf 1130517865612050452) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 1116987274916986924) (lf 7453178242589612261398) (lf 95118293049477)) (node (lf 12886352016) (lf 1035913683316555804) (lf 12886352016) (lf 12886352016)) (node (lf 1531287650685304852) (lf 1008911876090232890) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3187075) (lf 1130525564072607792) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 9060565050) (lf 828759099465662500) (lf 46732801187861)) (node (lf 34638576148527) (lf 954875276826345512) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451407) (lf 1035933475868033088) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522869) (lf 936830091722391560) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 116557293273172) (lf 882809992917844030) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 7822338316140471222316) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1908841) (lf 8486511200076538052698) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 936853181466918920) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 85771236130844) (lf 6051225691885624573972) (lf 1597603)) (node (lf 24741897609229) (lf 864776894657544220) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 136347495776308) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 765696606900404250) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 119852807651339) (lf 1044936278686892054) (lf 1187979)) (node (lf 34638307581975) (lf 94566456066088) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826967) (lf 112158642372666) (lf 1826967) (lf 1826967)) (node (lf 3178765) (lf 1130512370872401982) (lf 3178765) (lf 3178765))) (node (node (lf 1543675913) (lf 1035933476740448320) (lf 7453277330577507614758) (lf 1543675913)) (node (lf 106115691421881) (lf 119855223881768) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564942032) (lf 8486484168583169130568) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 1044917583901540360) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 1117015861950873696) (lf 999910180299456586) (lf 1335331)) (node (lf 44535120453641) (lf 9150620983040286703660) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930564976683) (lf 136347898544234) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441009) (lf 999913472794427400) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221798021) (lf 119856096297000) (lf 8191102047635353419796) (lf 13221798021)) (node (lf 97318390243469) (lf 864776897476165660) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 7527172402059630149686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303956185273) (lf 1130514568150859812) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473609) (lf 864791193073483830) (lf 8560226081394077073430) (lf 3288473609)) (node (lf 105015642841239) (lf 918834384642424872) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354475966664) (lf 126452293746746) (lf 136354475966664) (lf 136354475966664)) (node (lf 3293467) (lf 1130525565817438282) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 1035937872303685643) (lf 7674737338654227218470) (lf 8043492070650799079562)) (node (lf 6644342851) (lf 1008900880973856812) (lf 6644342851) (lf 6644342851)) (node (lf 15637979301) (lf 954875278302806092) (lf 15637979301) (lf 15637979301)) (node (lf 3162443) (lf 765703198936973320) (lf 3162443) (lf 3162443))) (node (node (lf 29139809902627) (lf 9060728938) (lf 8191291225207982391364) (lf 29139809902627)) (node (lf 15638012101) (lf 109955995090996) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 138000520839176) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 7674512144379207122956) (lf 3539321) (lf 3539321)))) (node (node (node (lf 614411) (lf 94567328596012) (lf 8560145015501272629268) (lf 614411)) (node (lf 4228243499) (lf 918820094346887196) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 954863183674900534) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105565) (lf 138001058709546) (lf 2105565) (lf 2105565))) (node (node (lf 10403094675) (lf 100064014286859) (lf 7453376403172240179226) (lf 10403094675)) (node (lf 136352328261814) (lf 8456192040) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 9150503900445091135552) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 101164465094664) (lf 3162411) (lf 3162411))) (node (node (lf 990895282651873428) (lf 112159515033676) (lf 8191264189316566958122) (lf 990895282651873428)) (node (lf 11953832472922519257092) (lf 1116987273641410604) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777095) (lf 112158642618444) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 891809487940616200) (lf 3473749) (lf 3473749))) (node (node (lf 100066766635142) (lf 1116978477548240924) (lf 100066766635142) (lf 100066766635142)) (node (lf 981896882577490058) (lf 918844280247222324) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958547) (lf 138001058463756) (lf 958547) (lf 958547)) (node (lf 3539327) (lf 8560027917512914272268) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 981870490002604060) (lf 5682272796012252938260) (lf 1204357)) (node (lf 58827831861283) (lf 85769020932124) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 1008926169741606964) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 1130494776001740822) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 9060171828) (lf 828753600967917590) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 1116978477951549468) (lf 3959857203) (lf 3959857203)) (node (lf 14295916693) (lf 918844280247222330) (lf 14295916693) (lf 14295916693)) (node (lf 3293443) (lf 138001461477438) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 136348502523962) (lf 8560081973902582349860) (lf 954848892909928580)) (node (lf 96114251527134608856825886) (lf 1117004865827602472) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321423) (lf 7822338331533634011208) (lf 15101321423) (lf 15101321423)) (node (lf 3522871) (lf 693636807732150280) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 1035947767908483083) (lf 1044939579503476798) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 9150503889449974857772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755017) (lf 9150621008329054142554) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408231) (lf 909834881834975240) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483101701) (lf 3489988615) (lf 7010456383720266088468) (lf 2483101701)) (node (lf 59926672416805) (lf 981870486714007580) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989323) (lf 900819985864540214) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 138001058578458) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 126452897726516) (lf 7305793441184017317910) (lf 1302667)) (node (lf 11437512784544503578646) (lf 109955995041832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14161600663) (lf 1117009263874179130) (lf 14161600663) (lf 14161600663)) (node (lf 3293453) (lf 1130517868430622782) (lf 3293453) (lf 3293453))) (node (node (lf 50029725442067) (lf 1116998269764829248) (lf 855785095410728998) (lf 50029725442067)) (node (lf 141300197744817) (lf 123153758814248) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892579) (lf 8486511190180933402696) (lf 1892579) (lf 1892579)) (node (lf 3178821) (lf 891797393312530440) (lf 3178821) (lf 3178821))) (node (node (lf 6644129827) (lf 123154631475296) (lf 130855843856464) (lf 6644129827)) (node (lf 57729259970569) (lf 100059450884148) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355992207901063725098) (lf 16846274677) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3539313) (lf 130857453813768) (lf 3539313) (lf 3539313)))) (node (node (node (lf 319495) (lf 126453166161960) (lf 7453277320681902964756) (lf 319495)) (node (lf 103915460010125) (lf 7822320292945868685340) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 8486403093894271664182) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056315) (lf 1130496976098770982) (lf 2056315) (lf 2056315))) (node (node (lf 5436219409) (lf 954863185621057590) (lf 7453223280784909303834) (lf 5436219409)) (node (lf 135801968320663) (lf 1035927976698888232) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844703002698) (lf 7527172407557188288576) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178785) (lf 1044949470611832912) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 1117002667811340360) (lf 1071984265803923494) (lf 1286173)) (node (lf 13356277955) (lf 7084369473998944649260) (lf 13356277955) (lf 13356277955)) (node (lf 127558517031076) (lf 8486484170782192386124) (lf 127558517031076) (lf 127558517031076)) (node (lf 3375437) (lf 891803990382395400) (lf 3375437) (lf 3375437))) (node (node (lf 11611185315) (lf 136348771008632) (lf 7674755370644922777670) (lf 11611185315)) (node (lf 50032947060803) (lf 7114014772) (lf 50032947060803) (lf 50032947060803)) (node (lf 1958094) (lf 138001997414408) (lf 1958094) (lf 1958094)) (node (lf 3391869) (lf 7231799293808627335180) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1663115) (lf 900814492802809900) (lf 7453376399873705295892) (lf 1663115)) (node (lf 4362477615) (lf 954848890023739420) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 9150566945342316298294) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 936842188833816618) (lf 1810621) (lf 1810621))) (node (node (lf 12013723795) (lf 109960491499578) (lf 1071984264998617114) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 1008911876090232872) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305045) (lf 954868681233039424) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 909804095508938760) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 112158642372619) (lf 882806693846089776) (lf 1302559)) (node (lf 14295802051) (lf 8043645201829859950636) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526599) (lf 9150566961834990714964) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 130853695258632) (lf 3391835) (lf 3391835))) (node (node (lf 26940786663461) (lf 774704901707366428) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1035937872303685684) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 936825696159399948) (lf 974899) (lf 974899)) (node (lf 85771235426332) (lf 7305676342096147333132) (lf 85771235426332) (lf 85771235426332)))))) (node (node (node (node (node (lf 286725) (lf 85771235524636) (lf 8560081960708442816524) (lf 286725)) (node (lf 57727112241161) (lf 8264916049926136627228) (lf 57727112241161) (lf 57727112241161)) (node (lf 12248998395249496195084) (lf 981896874993221684) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 1130488178797658132) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 8560199058696801173524) (lf 81000833945388945089052676)) (node (lf 4362477609) (lf 981870487788011548) (lf 4362477609) (lf 4362477609)) (node (lf 1794259) (lf 1116992771199942710) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902398014) (lf 1130507971886301232) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1220629) (lf 119855827861562) (lf 8560036937906308562980) (lf 1220629)) (node (lf 12953559197) (lf 954873077803057192) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 981890278997311552) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 747678904554258440) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 1035944471588290644) (lf 8191210149419573297200) (lf 2080595991)) (node (lf 14295867589) (lf 7822320301741961707564) (lf 14295867589) (lf 14295867589)) (node (lf 131407143297191) (lf 1008922873220038740) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162463) (lf 114361557975048) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335431) (lf 1035913685531148316) (lf 828744804740546580) (lf 1335431)) (node (lf 11544125578) (lf 7527091322972686172188) (lf 11544125578) (lf 11544125578)) (node (lf 8707854109071898132676) (lf 1035951066443415604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 1130512368188047382) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 105562444922932) (lf 828759098526138390) (lf 253969)) (node (lf 12282388627) (lf 918828887084204072) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 1117002666804314170) (lf 14295802005) (lf 14295802005)) (node (lf 3514795) (lf 138002266783818) (lf 3514795) (lf 3514795))) (node (node (lf 3691175955) (lf 900825487650652224) (lf 1044936279626416164) (lf 3691175955)) (node (lf 12886466742) (lf 116555346772008) (lf 12886466742) (lf 12886466742)) (node (lf 6510338129) (lf 918844283602698312) (lf 6510338129) (lf 6510338129)) (node (lf 3506491) (lf 101165136265224) (lf 3506491) (lf 3506491))) (node (node (lf 794653) (lf 1117012563684425818) (lf 999906881764573252) (lf 794653)) (node (lf 15503843527) (lf 9150539918246993887276) (lf 15503843527) (lf 15503843527)) (node (lf 7047028777) (lf 9150621011627589025888) (lf 7047028777) (lf 7047028777)) (node (lf 3441003) (lf 936857579513495560) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483200005) (lf 9328607272) (lf 6493992585651732906004) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 85770363158556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 1116992771199549494) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161204) (lf 1130517866014703642) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 927828394321723526) (lf 9329000500) (lf 7674737329858134196246) (lf 927828394321723526)) (node (lf 105015777091751) (lf 126450682724392) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040021) (lf 1117012562409111610) (lf 2040021) (lf 2040021)) (node (lf 3260687) (lf 1130517868833275972) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 954873081225707592) (lf 999900283486847014) (lf 85231410240267290920763402)) (node (lf 1153027620231151800) (lf 136347898544168) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709731) (lf 1035937873914544200) (lf 15906709731) (lf 15906709731)) (node (lf 3227975) (lf 765702099425329160) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 1117019159478976523) (lf 7674737351848366751806) (lf 11476983971)) (node (lf 13490512069) (lf 981884780365135924) (lf 13490512069) (lf 13490512069)) (node (lf 7315742797) (lf 82471224000520) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 6272559594774731063308) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899020805) (lf 136348770959400) (lf 891813891221798932) (lf 4899020805)) (node (lf 8707709976289488486540) (lf 9150485866255372320796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750363153) (lf 8043699250522946633782) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056411) (lf 1130514568285077542) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 1035927979182309430) (lf 7453277323980437848090) (lf 1204243)) (node (lf 9076653869361651826838) (lf 109955995090984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 900825485704495168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 666609712007053320) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 1008918475777507404) (lf 1044936280029069354) (lf 1279038238836817932)) (node (lf 14161600707) (lf 819749697295401004) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 1008918473831350348) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 130853024088072) (lf 3178833) (lf 3178833))) (node (node (lf 56628540137507) (lf 900805692213231644) (lf 8191291228506517274698) (lf 56628540137507)) (node (lf 113813212455107) (lf 954868679756480564) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047094321) (lf 138004279394312) (lf 7047094321) (lf 7047094321)) (node (lf 3539325) (lf 7010456379322219577356) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 864776894657298443) (lf 936849886958714892) (lf 548875)) (node (lf 57727649128457) (lf 864776894657495068) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082885) (lf 112158642372660) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 138001058529300) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 94567328989228) (lf 8560289130689348747284) (lf 95118293082253)) (node (lf 105564995944592) (lf 1008892085552283676) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 918839882200645690) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 1130514568956166192) (lf 17248821441) (lf 17248821441))) (node (node (lf 5704491029) (lf 126452897726522) (lf 7453250307880231714852) (lf 5704491029)) (node (lf 69823350956091) (lf 109958276907048) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 9150593972437638709312) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 882786895388639240) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 1117009264881107028) (lf 8560199074089963962416) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 900814490588217388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 1117009263874359380) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3318163) (lf 882809985133166600) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 1116978477548142603) (lf 7674521155976508391444) (lf 1597579)) (node (lf 26941055131685) (lf 8486322014807327686684) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 126450951569460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 138004682424342) (lf 8523800679) (lf 8523800679))) (node (node (lf 647199) (lf 116553870114827) (lf 891813891356016662) (lf 647199)) (node (lf 11363716796102272647188) (lf 1035922479140667432) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728663) (lf 1008918473160097850) (lf 1728663) (lf 1728663)) (node (lf 3211529) (lf 138003608961118) (lf 3211529) (lf 3211529))) (node (node (lf 12282224791) (lf 1008911878976176192) (lf 828755801064947750) (lf 12282224791)) (node (lf 1581121) (lf 1035947767908483112) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 954873079279550536) (lf 17248821471) (lf 17248821471)) (node (lf 3309887) (lf 909809593067159560) (lf 3309887) (lf 3309887))) (node (node (lf 794641) (lf 123154362876000) (lf 1044943977549987910) (lf 794641)) (node (lf 57729259987013) (lf 981879285223211052) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 1117015861346893920) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 999910174259494920) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 109960223064104) (lf 828753600833699860) (lf 13221601413)) (node (lf 95119232770189) (lf 8043645193033766928412) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 8265006136212335362102) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 1130500274499485732) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473613) (lf 9060728884) (lf 8191264178321450680342) (lf 3288473613)) (node (lf 135802102669479) (lf 100059450884136) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101239497) (lf 1117015860944044090) (lf 15101239497) (lf 15101239497)) (node (lf 3277079) (lf 1130525565549002822) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 1008916276754251848) (lf 7305793449980110340134) (lf 120407194837147)) (node (lf 1597507) (lf 918828887084269612) (lf 1597507) (lf 1597507)) (node (lf 15235326117) (lf 8043735291414593568844) (lf 15235326117) (lf 15235326117)) (node (lf 3408201) (lf 909817289648668680) (lf 3408201) (lf 3408201))) (node (node (lf 15235113123) (lf 136347495776263) (lf 8560181070686570725444) (lf 15235113123)) (node (lf 15638012103) (lf 1116992771199516724) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 137999715434504) (lf 7315497005) (lf 7315497005)) (node (lf 3449251) (lf 7231790286609372577804) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 94567328546860) (lf 1044936278552674324) (lf 106507)) (node (lf 3288719399) (lf 8486421093999130017820) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 8043735279319965663286) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056413) (lf 138004682555430) (lf 2056413) (lf 2056413))) (node (node (lf 3422773267) (lf 100064887128118) (lf 8191210137324945391642) (lf 3422773267)) (node (lf 136352328261814) (lf 126450682773544) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029609626) (lf 8043699256020504772672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408169) (lf 747674506507681800) (lf 3408169) (lf 3408169))) (node (node (lf 121506572181645) (lf 1035940071326973963) (lf 7453367404769078444074) (lf 121506572181645)) (node (lf 1613893) (lf 900814488306401324) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 9150621000632472748108) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375445) (lf 909820588183601160) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120685952419553286) (lf 1008892084880736284) (lf 1071984268622495824) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 105560230330420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657384043480219696) (lf 1130484879725854732) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 3441023) (lf 6493992581253686394892) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820090991050763) (lf 7453376395475658784780) (lf 77978150488493595035746308)) (node (lf 58826892337187) (lf 981870486713958428) (lf 58826892337187) (lf 58826892337187)) (node (lf 112713566560397) (lf 116555346772020) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 138004682407956) (lf 2056371) (lf 2056371))) (node (node (lf 112710479093893) (lf 94566456066059) (lf 8191048005539336503318) (lf 112710479093893)) (node (lf 105564995944592) (lf 9150620974244193681436) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308434414017740820) (lf 105560230330426) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 1044931878425788464) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 7114014731) (lf 7010555471708161441828) (lf 117108525670547)) (node (lf 69823216705591) (lf 981896874993221672) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451359) (lf 1116998268758081600) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359031) (lf 999880487445102600) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 116556688949259) (lf 891817192172601406) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 8043699245025388494892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 1008926170412744794) (lf 8121032807) (lf 8121032807)) (node (lf 3490145) (lf 1044939574134423560) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 94560953106439) (lf 6125012668180596998164) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 900805692213379100) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 8456585268) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 1130496975293464602) (lf 2040055) (lf 2040055))) (node (node (lf 1187975) (lf 119856096297012) (lf 130854232965142) (lf 1187975)) (node (lf 65425170161687) (lf 100059182432296) (lf 65425170161687) (lf 65425170161687)) (node (lf 2023623) (lf 981901273039798330) (lf 2023623) (lf 2023623)) (node (lf 3195149) (lf 909831586185822270) (lf 3195149) (lf 3195149))) (node (node (lf 188425) (lf 105560230330379) (lf 7674638259462424887334) (lf 188425)) (node (lf 106115691421873) (lf 1035951066443415592) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 981894677043822664) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 101165404733448) (lf 3473729) (lf 3473729))) (node (node (lf 2617548835) (lf 1117015860944044043) (lf 1044946176573243466) (lf 2617548835)) (node (lf 57729259986953) (lf 1116987273641803820) (lf 57729259986953) (lf 57729259986953)) (node (lf 58830516477995) (lf 16845283336) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457393) (lf 1044949469739221000) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 8560036929110215540756) (lf 1105927)) (node (lf 130304007577765) (lf 9150449837458353291292) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 7822320307239519846454) (lf 1712209) (lf 1712209)) (node (lf 17249018041) (lf 1130517866685792292) (lf 17249018041) (lf 17249018041))) (node (node (lf 5435957257) (lf 900819990092513334) (lf 8560289131788860375062) (lf 5435957257)) (node (lf 100617327796375) (lf 954863182198259752) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 136347495776314) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 1130531063375659082) (lf 3326235) (lf 3326235))) (node (node (lf 981871590655615114) (lf 1035937874786959432) (lf 8191264187117543702566) (lf 981871590655615114)) (node (lf 5033746499) (lf 94565113954348) (lf 5033746499) (lf 5033746499)) (node (lf 15906414757) (lf 9150539935839179931724) (lf 15906414757) (lf 15906414757)) (node (lf 3195211) (lf 792724797103849480) (lf 3195211) (lf 3195211))) (node (node (lf 29140078370853) (lf 8456585227) (lf 8560226106682844512324) (lf 29140078370853)) (node (lf 15638077641) (lf 112155286782004) (lf 15638077641) (lf 15638077641)) (node (lf 16040902862) (lf 16845832200) (lf 16040902862) (lf 16040902862)) (node (lf 3187075) (lf 8191020978444014092300) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155211) (lf 864785690750451719) (lf 7305793440084505690132) (lf 1155211)) (node (lf 4228243495) (lf 8043735265026314502172) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 954863185017077814) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105533) (lf 1130507971483648042) (lf 2105533) (lf 2105533))) (node (node (lf 12013707411) (lf 105557411708939) (lf 7674755346455666966554) (lf 12013707411)) (node (lf 16644571321) (lf 900825483422728232) (lf 16644571321) (lf 16644571321)) (node (lf 14832853205) (lf 8043735284817523802176) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 855760899175186440) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651873420) (lf 1117004866834595916) (lf 8560199070791429079082) (lf 990895282651873420)) (node (lf 13490495683) (lf 94566456180780) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777063) (lf 1117004866230616140) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 909823886718533640) (lf 3490133) (lf 3490133))) (node (node (lf 126455045701766) (lf 85770363011100) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982089117834) (lf 954873077803057204) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 1130507969470382092) (lf 1007735) (lf 1007735)) (node (lf 9328607239) (lf 828753600296828940) (lf 9328607239) (lf 9328607239))))) (node (node (node (node (lf 1335429) (lf 1008892087498440732) (lf 6051207677487115059220) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1116978477548339228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 1035947767908483124) (lf 121510062301325) (lf 121510062301325)) (node (lf 1126035161941164210) (lf 1130496975025029142) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7526974222789667537028) (lf 3892740107) (lf 7453232285785140805654) (lf 7526974222789667537028)) (node (lf 3557187619) (lf 94561490010152) (lf 3557187619) (lf 3557187619)) (node (lf 121510330785989) (lf 981894675969933370) (lf 121510330785989) (lf 121510330785989)) (node (lf 3318163) (lf 107764488560708) (lf 3318163) (lf 3318163))) (node (node (lf 116558702747794) (lf 136347495383051) (lf 1071953479343669284) (lf 116558702747794)) (node (lf 96114251527134608588390430) (lf 112158642372648) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967070927) (lf 8043699260418551283784) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 738672804676943880) (lf 3359035) (lf 3359035))) (node (node (lf 999903581552459926) (lf 1035947770391609434) (lf 130854635896894) (lf 999903581552459926)) (node (lf 13893181639) (lf 918828890439909420) (lf 13893181639) (lf 13893181639)) (node (lf 66527500754985) (lf 1035947769519194202) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424615) (lf 936856480001851400) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630585349) (lf 9060122664) (lf 7305604288900155785236) (lf 4630585349)) (node (lf 59926403915789) (lf 1008892084880883740) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 954863182198292534) (lf 6375989319) (lf 6375989319)) (node (lf 2023607) (lf 1130507970409906202) (lf 2023607) (lf 2023607))) (node (node (lf 1695883) (lf 126450682724363) (lf 7453367393773962166294) (lf 1695883)) (node (lf 11437512780695877238806) (lf 112155286732840) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14966907031) (lf 116556688949306) (lf 14966907031) (lf 14966907031)) (node (lf 3326221) (lf 1130525565012131902) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 1116998270033264704) (lf 882806693175001126) (lf 50031738724379)) (node (lf 106115557171377) (lf 126450951569448) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 1008916274808094792) (lf 1859779) (lf 1859779)) (node (lf 3195205) (lf 909811792090447880) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 126452897759334) (lf 130857454469224) (lf 11208532131)) (node (lf 57729796874249) (lf 864791188308672564) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288167125515646877738) (lf 137998104625160) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359091) (lf 5534689831825006821388) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 9060565032) (lf 7674638249566820237332) (lf 581639)) (node (lf 130303739076749) (lf 8043681221830785957916) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 900819988146356278) (lf 5436448841) (lf 5436448841)) (node (lf 1040507) (lf 1130500274633703462) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 954863185889493046) (lf 828753601236353050) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 100062672109608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844703002650) (lf 7822320312737077985344) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277089) (lf 130855843307600) (lf 3277089) (lf 3277089))) (node (node (lf 1946378261) (lf 1117002668079775816) (lf 7305703380186586021930) (lf 1946378261)) (node (lf 13624713411) (lf 7379517379178834346028) (lf 13624713411) (lf 13624713411)) (node (lf 129757540286628) (lf 981896876067078220) (lf 129757540286628) (lf 129757540286628)) (node (lf 3391821) (lf 909818389160312840) (lf 3391821) (lf 3391821))) (node (node (lf 11611185285) (lf 85765396955164) (lf 8191264204709729747014) (lf 11611185285)) (node (lf 58829979623499) (lf 136347495383092) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 138002265882632) (lf 16040902862) (lf 16040902862)) (node (lf 3416479) (lf 7453160222693544607756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 918828891312324652) (lf 7674737328758622568468) (lf 1155085)) (node (lf 35737416605737) (lf 9150539909450900865052) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 981884782781349942) (lf 1745107) (lf 1745107)) (node (lf 1153058959399813308) (lf 1130517867088445482) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 14161207443) (lf 112155286781963) (lf 6494001601647080685604) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 105560230330408) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305037) (lf 9150539929242110165056) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 936825693675814920) (lf 3375405) (lf 3375405))) (node (node (lf 253979) (lf 981901276059746388) (lf 891813893100847152) (lf 253979)) (node (lf 117111747322053) (lf 864785693569187884) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 981901275455766612) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 104465953177608) (lf 3440987) (lf 3440987))) (node (node (lf 22542605918217) (lf 7379472334386467536924) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 109958276907060) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 1130517865075179532) (lf 1007699) (lf 1007699)) (node (lf 774704900767711243) (lf 7453250294686092181516) (lf 774704900767711243) (lf 774704900767711243)))))) (node (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 882806691430170636) (lf 548869)) (node (lf 26940786647049) (lf 774704904928591900) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688531386380) (lf 1008918473160097844) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 111830139851395718072385586) (lf 1130494775867523092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000834017446539126980612) (lf 1008900883859898412) (lf 1071967771921301524) (lf 81000834017446539126980612)) (node (lf 3288670225) (lf 9150566931048665137180) (lf 3288670225) (lf 3288670225)) (node (lf 1728707) (lf 100064014712886) (lf 1728707) (lf 1728707)) (node (lf 1720444884831944766) (lf 1130512369932877872) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 29139004465171) (lf 119852807700491) (lf 1071947981785448484) (lf 29139004465171)) (node (lf 12684992669) (lf 981894675969933352) (lf 12684992669) (lf 12684992669)) (node (lf 8265136760400524181660) (lf 9150566950839874437184) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211569) (lf 792714901499052040) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 1035944469373550603) (lf 8560145030894435418160) (lf 4228112411)) (node (lf 117111747289221) (lf 8043681230626878980140) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394310) (lf 1035944469642133588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211615) (lf 122058139484168) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597575) (lf 85769020735499) (lf 7231799298206673846292) (lf 1597575)) (node (lf 94569476931722) (lf 7822239228152575868956) (lf 94569476931722) (lf 94569476931722)) (node (lf 8117504253868195217548) (lf 123152416636980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523817079) (lf 1130514567211335702) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 109960223064116) (lf 7453277321781414592534) (lf 647185)) (node (lf 100067571941522) (lf 954857684640038952) (lf 100067571941522) (lf 100067571941522)) (node (lf 990909030104334484) (lf 109959619084346) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3547567) (lf 114361558278224) (lf 3547567) (lf 3547567))) (node (node (lf 3691241495) (lf 918839882200645643) (lf 130854233079844) (lf 3691241495)) (node (lf 12886466718) (lf 1117009263874179112) (lf 12886466718) (lf 12886466718)) (node (lf 193520556818512) (lf 8043735289215570313288) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522875) (lf 855766396733407240) (lf 3522875) (lf 3522875))) (node (node (lf 6509797393) (lf 1035951068658057312) (lf 1044942878038360132) (lf 6509797393)) (node (lf 8486430125394151096454) (lf 8265123224305089069100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 1035951068054077536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457387) (lf 1044943972181000200) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 105562176487464) (lf 7674584206371291693076) (lf 4630814725)) (node (lf 97318390292645) (lf 7379562406379015110684) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 7379562420672666271798) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144808) (lf 1130525562596212762) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1187857) (lf 136348502523956) (lf 8191246163922941165590) (lf 1187857)) (node (lf 105015777091735) (lf 7113965608) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843401) (lf 119855223881786) (lf 1843401) (lf 1843401)) (node (lf 3293455) (lf 138004682801220) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 954873081494143048) (lf 1044936279760633894) (lf 85232590831888008332066826)) (node (lf 1153027620231151792) (lf 819749693805723692) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638225093) (lf 1117002666804592712) (lf 15638225093) (lf 15638225093)) (node (lf 3260743) (lf 792723697592205320) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 1117019160754192486) (lf 7674755366246876266558) (lf 12013854883)) (node (lf 128106595147973) (lf 1008906378532012084) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742765) (lf 82471626653704) (lf 7315742765) (lf 7315742765)) (node (lf 3375481) (lf 6493920523659648335884) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4899282953) (lf 8456044555) (lf 909828289731313684) (lf 4899282953)) (node (lf 8707709974640019669132) (lf 900805695837372444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416017) (lf 8265060179407863906358) (lf 5436416017) (lf 5436416017)) (node (lf 208915397509228) (lf 1130517866820010022) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1543675923) (lf 100062672109575) (lf 909828290133966874) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 116553870164008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 9150485886046581620800) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 675616911396012040) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 1008918473160097803) (lf 130854233129002) (lf 86322065875085)) (node (lf 15235342531) (lf 9150404810258172526636) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 9150593979034708475980) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211601) (lf 792726996127137800) (lf 3211601) (lf 3211601))) (node (node (lf 88858040197222780681601030) (lf 918820090991149084) (lf 8560226109981379395658) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 981890277923356724) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317388120144) (lf 16846274568) (lf 202317388120144) (lf 202317388120144)) (node (lf 3359103) (lf 7305604284502109274124) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 864776899690758172) (lf 1044936278015803404) (lf 286739)) (node (lf 10920940892388331929636) (lf 900805692213329948) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323595) (lf 981901273039798324) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 1130507970007253012) (lf 2023603) (lf 2023603))) (node (node (lf 112710479126669) (lf 1116987273641295879) (lf 6272586621870053474326) (lf 112710479126669)) (node (lf 12886352044) (lf 9150593952646429409308) (lf 12886352044) (lf 12886352044)) (node (lf 1744981) (lf 954868679756480570) (lf 1744981) (lf 1744981)) (node (lf 141303889002688) (lf 936845487368699952) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 5704687637) (lf 126450682773515) (lf 7674611236765148987428) (lf 5704687637)) (node (lf 69823350956087) (lf 1117002666804314152) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034719) (lf 1008911878103760960) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473717) (lf 891794094777597960) (lf 3473717) (lf 3473717))) (node (node (lf 6375858207) (lf 1117009263874179083) (lf 8560226095687728234544) (lf 6375858207)) (node (lf 1630279) (lf 9150485875051465343020) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 116556689129556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375457) (lf 891817184522125320) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335443) (lf 1116978478823964700) (lf 8191029990041315360788) (lf 1335443)) (node (lf 26941055131661) (lf 819740901202378780) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 1117019159478976564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800631) (lf 1130493676758532122) (lf 8523800631) (lf 8523800631))) (node (node (lf 647215) (lf 116557561364532) (lf 909828289865531414) (lf 647215)) (node (lf 1387172460461588500) (lf 94565113888808) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1827015) (lf 112157300195386) (lf 1827015) (lf 1827015)) (node (lf 3227913) (lf 15973417077) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 1035933476472012864) (lf 7453250308979743342630) (lf 819742003734659206)) (node (lf 4362592305) (lf 119853881704488) (lf 4362592305) (lf 4362592305)) (node (lf 15101305041) (lf 9150539933640156676168) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 936831191234035720) (lf 3350935) (lf 3350935))) (node (node (lf 794689) (lf 123152416636939) (lf 130855172767814) (lf 794689)) (node (lf 40136939708425) (lf 1008900881645305900) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 1117019159479009382) (lf 16712016073) (lf 16712016073)) (node (lf 3375473) (lf 1044946171204288520) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074183301) (lf 116557292929064) (lf 7453232284685629177876) (lf 11074183301)) (node (lf 103915460059277) (lf 8265006121918684200988) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 864791191127326774) (lf 16040714439) (lf 16040714439)) (node (lf 16712130745) (lf 1130507971080994852) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957261) (lf 8456142859) (lf 8560199059796312801302) (lf 5435957261)) (node (lf 135802102669463) (lf 864791188308672552) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950549) (lf 123153758814266) (lf 16711950549) (lf 16711950549)) (node (lf 3195163) (lf 138004682817606) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 1008916277022687304) (lf 7674728331454972461094) (lf 120407060603027)) (node (lf 4765294659) (lf 954857684640104492) (lf 4765294659) (lf 4765294659)) (node (lf 15906709701) (lf 8265096220299510841420) (lf 15906709701) (lf 15906709701)) (node (lf 3457353) (lf 1044925280483049480) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 136347495776267) (lf 7674755369545411149892) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 100064014286900) (lf 14027399365) (lf 14027399365)) (node (lf 1941709) (lf 137999849668616) (lf 1941709) (lf 1941709)) (node (lf 3473785) (lf 7305577262904345001996) (lf 3473785) (lf 3473785)))) (node (node (node (lf 221195) (lf 819749699509993516) (lf 130854232948756) (lf 221195)) (node (lf 4228259887) (lf 918820093004709916) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 8265096208204882935862) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056381) (lf 1130500274902138922) (lf 2056381) (lf 2056381))) (node (node (lf 5570256915) (lf 1116992772206690358) (lf 7674728324857902694426) (lf 5570256915)) (node (lf 136352328261814) (lf 7114014760) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 8265060184905422045248) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457321) (lf 765688905285599240) (lf 3457321) (lf 3457321))) (node (node (lf 846763051944411276) (lf 1035940073810214988) (lf 7453376411968333201450) (lf 846763051944411276)) (node (lf 46734412161093) (lf 1008900880973905964) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643271) (lf 1035940072937799756) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 101166881308680) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120685952352403462) (lf 1035913683047612444) (lf 1071984269562019934) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 1116998268757737524) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974965) (lf 1130494775330652172) (lf 974965) (lf 974965)) (node (lf 3473791) (lf 7305649320498383061004) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 8191264172823892541452) (lf 1106053)) (node (lf 58827831877675) (lf 1008892084880834588) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 1117009263874179124) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 1130488178931875862) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 100064618266676) (lf 6493992586751244533782) (lf 112711552835717)) (node (lf 1466419) (lf 1116978477548781596) (lf 1466419) (lf 1466419)) (node (lf 1531287650685190164) (lf 1116998268757737530) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3252619) (lf 130853695823920) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 9329000506) (lf 7305703376888051138596) (lf 117108525670533)) (node (lf 69823216705583) (lf 1008918473160097832) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756454942) (lf 105561572851776) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408183) (lf 1044916484389896200) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 1008926169741606923) (lf 909831590682116158) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 8265060173910305767468) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274569) (lf 9150593986731289870426) (lf 7047274569) (lf 7047274569)) (node (lf 3514795) (lf 130854634897416) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 94560953106443) (lf 6272586620770541846548) (lf 1089541)) (node (lf 59926403964941) (lf 918820090991296540) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005711) (lf 136347898544180) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 1130500273828397082) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 123154362794036) (lf 7453340372176197894166) (lf 1302673)) (node (lf 65424633159703) (lf 3892740136) (lf 65424633159703) (lf 65424633159703)) (node (lf 1630359) (lf 1008922871206674490) (lf 1630359) (lf 1630359)) (node (lf 3244301) (lf 909831586588475454) (lf 3244301) (lf 3244301))) (node (node (lf 172041) (lf 105562445267008) (lf 8560081975002093977638) (lf 172041)) (node (lf 106115691389105) (lf 123152416636968) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 9150566955237920948296) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 855768595756695560) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 123154363039840) (lf 999913478834339920) (lf 2885984291)) (node (lf 57729796874309) (lf 94566456573996) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355992207901063921738) (lf 138001997799494) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3482023) (lf 130855843004424) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 123151745089547) (lf 7453250299084138692628) (lf 73735)) (node (lf 103915728511117) (lf 864776898818342940) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465229) (lf 8043681236124437119030) (lf 5436465229) (lf 5436465229)) (node (lf 16712016057) (lf 1130525563267301412) (lf 16712016057) (lf 16712016057))) (node (node (lf 401425) (lf 900819990360948790) (lf 1071984264730181654) (lf 401425)) (node (lf 105015642742935) (lf 981884780365135912) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 8456585274) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490077) (lf 138004682850378) (lf 3490077) (lf 3490077))) (node (node (lf 981870491076804746) (lf 109958276907019) (lf 8560226090190170095654) (lf 981870491076804746)) (node (lf 5570617411) (lf 1116987273641361452) (lf 5570617411) (lf 5570617411)) (node (lf 129757943185604) (lf 954875279644983372) (lf 129757943185604) (lf 129757943185604)) (node (lf 3260747) (lf 101166210138120) (lf 3260747) (lf 3260747))) (node (node (lf 29139809902597) (lf 136348502573176) (lf 8560289157077627813956) (lf 29139809902597)) (node (lf 1044949476249747652) (lf 116553870164020) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1958118) (lf 138001460477960) (lf 1958118) (lf 1958118)) (node (lf 3219847) (lf 8559955859918876213260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1269899) (lf 864785690750451723) (lf 7453367392674450538516) (lf 1269899)) (node (lf 1450033) (lf 8265096193911231774748) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 8265123229802647207990) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941725) (lf 1130512369530224682) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 105562444922938) (lf 8191264180520473935898) (lf 14161191059)) (node (lf 34638576050203) (lf 954868679756480552) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 8265096213702441074752) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 882782497342062600) (lf 3244331) (lf 3244331))) (node (node (lf 8117414155484147122316) (lf 1117004865827602443) (lf 8560226092389193351210) (lf 8117414155484147122316)) (node (lf 117111747289283) (lf 7379562415175108132908) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288199) (lf 8486484175180238897236) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539285) (lf 936845484885409800) (lf 3539285) (lf 3539285))) (node (node (lf 1035927981061849222) (lf 774704901304713244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 981894675969933364) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 1130512367516958732) (lf 974947) (lf 974947)) (node (lf 123154362793995) (lf 7453232280287582666764) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1597573) (lf 1008892084880637963) (lf 6124994653782087483412) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 85770363109404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 119853881704500) (lf 130306155323533) (lf 130306155323533)) (node (lf 991349) (lf 101165137092630) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 9328607284) (lf 7674593214670058078230) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 819749693805658152) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 1008916274136809530) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 138001998348358) (lf 3350935) (lf 3350935))) (node (node (lf 116558232961156) (lf 136348770959418) (lf 855785095276511268) (lf 116558232961156)) (node (lf 96114251522628260181950494) (lf 981901273039798312) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14967070879) (lf 8486421118188385828936) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 747680004065902600) (lf 3391803) (lf 3391803))) (node (node (lf 253981) (lf 119856096428122) (lf 891820490707484740) (lf 253981)) (node (lf 127007486189767) (lf 8043735273822407524396) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273269289) (lf 1117012562409242714) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457383) (lf 999906875724562440) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409392645) (lf 3489988619) (lf 7453178241490100633620) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 1035913683047759900) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448523) (lf 981884780365168694) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 1130511268944838682) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 126453166161972) (lf 7674728322658879438870) (lf 1302663)) (node (lf 105015777091763) (lf 116553870114856) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568218308758) (lf 1008926169741606970) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162383) (lf 1130531062570352702) (lf 3162383) (lf 3162383))) (node (node (lf 50029859659795) (lf 105562176995392) (lf 891813892429758502) (lf 50029859659795)) (node (lf 141300197695665) (lf 126452293746728) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859747) (lf 9150593976835685220424) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 936833390257324040) (lf 3342661) (lf 3342661))) (node (node (lf 11476967587) (lf 126450951569419) (lf 7305793463174249873470) (lf 11476967587)) (node (lf 12101532530700077023300) (lf 900819985864507444) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13355992207350703931434) (lf 81371712356360) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3391859) (lf 5682263784414951669772) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 9329000488) (lf 8560081965106489327636) (lf 1237127)) (node (lf 6936768500368374268044) (lf 8265042150715703230492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 9150485880549023481910) (lf 6510223437) (lf 6510223437)) (node (lf 1007723) (lf 138001058676774) (lf 1007723) (lf 1007723))) (node (node (lf 14026940557) (lf 981884783653765174) (lf 7453232287984164061210) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1116992771199516712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844702937114) (lf 8043681241621995257920) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178789) (lf 138004682899536) (lf 3178789) (lf 3178789))) (node (node (lf 1946378253) (lf 109960223506504) (lf 7453277332776530870314) (lf 1946378253)) (node (lf 14161584323) (lf 7527091331768779194412) (lf 14161584323) (lf 14161584323)) (node (lf 129757942939812) (lf 9150566957436944203852) (lf 129757942939812) (lf 129757942939812)) (node (lf 3440973) (lf 936839987327189000) (lf 3440973) (lf 3440973))) (node (node (lf 94569074278532) (lf 819740897712603164) (lf 1071967775276744774) (lf 94569074278532)) (node (lf 58829979639883) (lf 8456192052) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902862) (lf 114357061681160) (lf 16040902862) (lf 16040902862)) (node (lf 3441021) (lf 7674521151578461880332) (lf 3441021) (lf 3441021)))) (node (node (node (lf 42333143932933) (lf 954857688331354156) (lf 8560181044298291658772) (lf 42333143932933)) (node (lf 3288703017) (lf 954848891365916700) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 1008906379203444790) (lf 14698586323) (lf 14698586323)) (node (lf 69826975096895) (lf 1130525563669954602) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013756563) (lf 116557292929082) (lf 828753601907441700) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 1116998268757737512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101304989) (lf 954868682575216704) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 675621309442588680) (lf 3457325) (lf 3457325))) (node (node (lf 253975) (lf 981901273039798283) (lf 909828291610361904) (lf 253975)) (node (lf 13758963909) (lf 9150449846254446313516) (lf 13758963909) (lf 13758963909)) (node (lf 127008828350631) (lf 8486511196778003169364) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 107764488110088) (lf 3473755) (lf 3473755))) (node (node (lf 57727112241189) (lf 7527046286976412385308) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 1117002666804314164) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007667) (lf 1130525561656688652) (lf 1007667) (lf 1007667)) (node (lf 774704907143184412) (lf 8560054939110678544396) (lf 774704907143184412) (lf 774704907143184412)))))))
set_option maxRecDepth 524288 in
private def p35960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487e90f8dca906b4a7c97386090c2a0cac41b933905c64a2c9679335064e0cb43328ab315422aa441a85db0862112c222845126764a2406d8ed91da21364722533b828214547235339a5ce0cac16b85d70c12184c2c284bf260f11442ed52e7906e09dc30486130186065c0cd85df260e4b9a99bc44501894cd6135826d1cb54c261aa8014906f20dc9879335058a4c2299ad2a926674cc419553078b0a12fa703c1311c0d4b0e07992a4a50702dc05d9282a47b188c9834837a47a4aa494f80d7106e006c95292cf252a4ccc9618201262e372402781311b8520de41b9335252b017c0cb9294a66b4a7c41b92a5259e4aa406b923d0612199432d9333258608041018db51b92372c6f281311b86195c08f84a51bb2175c99a85db0f26112c228921f17594cd62d58573171e376c2ed83ab088a3782999d3211ba14b0e0dc932f258520de95488372663030c2ed4837805e4aa406b923d04da016c193832d03be4c5c41b9289265f10c42ed523d84da4a7c0bd80a5265e0cac19382b1058e0cb49989269005e006c0ef9317247a02a2983c29b260d4cc60bf817d1c2d4cbe0bd817d02fe38d49458e1ca65b02c495886f4a65714ac2905329826a385a993c19b01894c9609a8e24a647199473c923f1ced4c8609a8e1ca63f01e41128229045606cc961531d81624b5e96b928ca6371f14373531981d64b5298bc1fb04023732357c7c50d5d4c567029313826e372a988c6651bba48fc6ed530f832e4c36163832aa6134c2470d530b85624b52984c1351b9d4b5602c92d4a60f0aa492982fca60b1fa438e530381860caa980c66500f648fc1f88df708223b2a97fc6230552498432146b58fae1ad297ec2b12519483e3038667241e1ef2342d26b0d091aa635487e724ad4bee06f92f98096026a97bc07100b606e4974821f0dca4bd63eb86f4a5af4b5c37352f380b64ba2968c17d02be02c4042929b8d7e1f54359469f887e4a6a34ec74b01621a7c36446938dc61bac349869d0d561d2496852f18d8602c234bc0b10d7e1b0c34986970d561d14968d2d100d14bbe05883950d864bb63e28744a5d7016c02e8e62a5d306e40f4529b80ea199494d52e78cde19a430a860905c60d2c19252e586aa0e6a971c02f04514b8602d81e7251a06cc1148e6ea51701dc94552dfa47e3b3296ec08305121ad496dc7d70e0d4b6603d843f01891b2e3e286caa5af1f1436152d581621b0c34b86cb02514b4e0c281891c554b460038394a59f01bc0388e34a59b018416281f2a5971eb436852c9838a08a2963c337058a0c92962c2b1065a4b0291ed23d05114b0e136805b01624a24361832d0d2e0c9437382b103cd4a8695086e2a5830a2491e81e6a57f1f5437152bd8cde19ac1328269257701e40df8228a4430fdc332923f082a10447678ec71dbe017421a834f07564adc77084490a42148c91052b98faa1d0295bc43500ba062495ac0b10d861a5c3a28392a5671b3c958c7d70d814aa69548eb08eaf1b443d68756a50f02c494386daa55f1994956c07702a94a16942815f00ea3802955c337064e02dc14652a99bce4aa40cb92a6a5530cac16392a7826a38b2952c19324d14a8e078812e8d9b1b343d686e8a5431f54355529f80f2089294ec15f0ffd4a6e20883f0a45701ec91552998d3a1baa94bc7eb0f471f743d15295858e04ba949c0dd05214a4637580b10d3a1b1a945c66525154a3e03b928a815302ac054928d8372079a945c0f902b14a2614480b10e0a4a1e3ea86bea50b056c0ae815f1c2a3804941c04901354a06332843d087649fe767923f1dad49f605b832aa4f706f40f95279894a047a93bc061037a07d23dac5e90d471a8c3da52758c4e1a0c939d2010c8149c600f926f8066077a936c68324d71f9c35487d98fb2199a934c665240701dc0ac47938c4e480a38dc4630b421e4a353c6a70e35494e929871c838f071c0e4861ca4cf124c3ba86450d4b1a943e852658c4e495a931c4630a4d49863e4870b8fba1c2a350c7cb0d421ccc198525fa45a00d292ec62f0d091c563f48714a4b7149c92cc76f0fba1e4292bc65d0d0949563f392538fd21c22917c2ab0e1b199c917870ca4a3187c32247c18f82181a3b8c7cd0ee1493e3b687798fd21de2926c6a10e320aea925c7cd0e1948563089214a4930c1433e52478a02173c1c28424a48b197434085e70fce1fa43d747938c8211de29387cb0f9a1e4a236c46d017211da921c01b00620e32920c0f5023148fe03d844706c60fd291ec6e324771f543825239860619f291bc0630c720e9a91ac74724671eb43664577874e15be2b785770c3948c605e80c1006948be3e687dea45b07040e1861ca45711241fa52298cae134a913c45101891e163ea8784a44b13f42175223888611d2910c39308d21d043ea8764a43f377426c8de2a43701ec1ae921aa43b110403183c306b60e9a90dc40d087e0fb290cc66706621f6c3ee8730a42f1414183867ca42b0c14909c5050cf9484633083dd0b8a136c3338779241f1fa43ec520d8cc217141ee85baa41708fc904c6670dfe1edc3f0520789fa19f2902c66107ba1382901c6430d0648063e391ff8fd21f9a8fec61f0b4e191a8fdc61f23f318ac32244838902120c01a51f78cc60a8418582faa3eb172420151f383c6083a320c61f0c8147c622e84631acd) (ReplayFast.packedGroup 6 0x1f143a286c10fae1bd41d7834f072a15840fa81f903660ac410e936906314e867038e48a73f09cc741539d8a120e3c9cdc6090c2612fa9ccd331087a3b849cbc199254d4e369c680c30bb63a629cac15f14690f8613982f70022004c0a583e104451a5e10683b500ae1a5a98cd3191c394e4e91f8ed2a71b4d7406185db255219a4337834727264d1c703866b1d823924741938d04c206f49ae80bf03e63ac416592a6a727030c2ed8ec104fe0a0457180c30bb6381c9ae934726cd4e4676784391dad4e3e35f80b0a71b0cbc17b8b6aa7174dd41378e74a6bb030c2ed935ca70f0bdc65f535da6ba065c9c393899cda09d4760538781a24d740cb93871c0e05ec05d80571cda39247608ee1250201bc05886bf0faa1b7c9c48e83045208940d981bf045639640fe803b03b14e267038e4900de05ec02b928101621b043eb86f50d9e030c05b80bb0cca0bdc0dc821d04564a140a281490022000c26c8ed7247e0fc41fa8ecf07ee0d749688ec71c020ebc34f92b71dbd4b7e96f8ed2a5234a440f4538783324d7609a935c8f7f1f743df8606a70b06fc1345383861a2b329c0c1b905ee08ac10e4c3f8cca30fc185830f198d4dfe3328c4b1a120c54648537d809e04629bdc2f706314de60af8082a6ef3a0c9a08e58a6eb09cc1358e84a6e7030c21c8ecd1dc24dc62c285dea6df15840fa536d865a0a4a61fc66518fa0c3461f536b8f5a1caa703c1351c0d4da6196822b05194ac600a80b125621a5295dc78d0df5393672692bb1cdd4d9e9b38e48a68306fc9a0536785ee3a0a9aac18700de4d529b2c0f125294d861a382f4a6bf1cbc3a5535b866e0a4a9abc075049208929aac319028a1cb43c686d2a5374a6c058424d809609340df81dea6a71b0405852b385ee02c49598144a68f01e4964534180f2091c11352cd837a4b32706c1331c194cfe17b821ca4f7018493d533b80e20872994c61f26ad4c5693480f302f14c4e18683309c5f1fac38fc7dd0e3d386e3d686f89c0749a4079928b026a04dc7014e198b52196268bc193064d191605b829282ab05543228d171c6e372c1008e3b1c620b2c9944e178aea175a702c4c31829345e6e593292626381407886450cde19b468b8e3103fa38bc027811902ea037470d4d1782aa0b2c71d48eb8ed623a639786bc91cf1bec3c686ba8e3b189c286871a87b701d406e825325f1075e0e98c15021a286a0e9c10b021e29ea0aac1551c2e4c520aad3411c2e1c74322815526b619149a0871d1c2e04c40aac8e9190e0c5c3328c79251605540e981951c56143499f8e2c83a719a43378d17268e0c249a9834682ab199463c88eb11ce4a2c03b86690cde345c9a38309068e19b470c8bcb03a6075c0ea8b651c0e05549348179013200c4072824918d20fcc70e8e27043e0f6c37d80150f1a1a6a703d28b26b923a69458e0726ba23a270dc253052123a69458e070cd219bc68b934706120d1c4749269005e07cc70d93531c3207f46e44e0791d20acc99d9269005e07cc70346438c864d4633387c90fba1f6a99dc19525160acc70388e903f223a493d933aa6871c3c377c7b70ddd4cee30886090cd6184c2ac8579097d4a1e26282f09c2f4d0438e88e90c8a385c03b928b267603cc93480c3032a4a1c09a866f0cd636f49a882b31b9e49ec9648dcd1ba2099c1199342a6a3378c3328c8718f214346f3933fa6be31fa943c6090c2638ac6e48067097e4a1c18a8c5d1c5a0e842ef52879a92131c1e48dab0a4a38a24e9d287036123a64e9831511d1385e9aa805f01e204bc06185db1c911c7699f93511c2e4d8438e5363898232e29b0d3510cca330c66b85090a1a3924665935f8cda19a441b8532a6a34a2c99f935101e649a49aec0c30bb638b29a8d33f26a21314178934ea6a332e4945933f1c06043c5ed52678c3e11ec93346a58d4a1dd299fd3411a2e4d1c1848645267e19946618cd70cde19a49a880f324d206541a282f1099613246518ccb00ce14346f15351a6a24d6e09a8dc2a6a32f6c099810f197213149a85359866e0c929abc6270c854d069a0832b2682064c0cb9355a67e385a9a9c0770cca05640aa866f0cda00bc00d80f303be094c0bc477b8fba1dea9a8c2f11ba94b9e2d48558a4770a1419847cb8f9a1f2a711c6c70161217671e928b1c451c762598e468c8b2bbc5a1866f0cd21c74184830d062a2bf456e834505d22d04563861f0c4e0a6c42e86450cde19b4082810b026e27c40b9928b1b9121761748b410c3e2b1c97392612475191615587130e721f4c322471d8e3a4d0442e934f26a204dc9a982c71b914d4e5778b430cb62b74150862f05761c5c3ee871f05f94d469a8819725160b1c09780f11c094d4670b92c31c054d3e710934da51638ea3b7c7dd0edd48ee311813105551c76577923b0e3a1fa43848ac7269704c49a4c62305360aaa9a0ce3d2516388c09a8dd6a5cf0ba45a086270c8948ee577865b25cd345e1968d172682335a379c6f324760a229a3cd1719294d0e9a18b70a68b0cdc71d5343976e0c545b24d17a6860c2c18a8d16a687321c1868c4ea6830c3c62145d5a5d215842ea533f826a372a99ec29b05514a2e0c8928aa67701dc33280f302ce055a99cc2a1062a0bf2973c2fd05362b1a41bc4450bb51f9e3f487e724c920d69548837267220d472f82011ba9)) (q (ReplayFast.packedGroup 6 0x20dc9b64df181d6334e15992d4827704ec7708df10276395c6699323031201bc17b93ad04e64ecc940827300ae02c436287ad0e561b0c3e287450d7e1f543b286b30cca48fc7678e99274e4e5c18d828515e54e9e03d86650d3e3b7c117843f274e4ada9d9ce0727424a0402b80b10d8a1eb439586c30f8a1d1435f87d50eca0184332923f1d9e3b7c9cb831f05624ecc2b081f8a767015c05886c30f8a1d149d94cd38276334c99153af85620caa9d0c07b0cca4e82669c13b1cae37c40c4806f05ee334c9d6c0c901aa1a7a669ce6d037209cc3048665247e18442c8807b2502015c05886bf0d821b0c36287d50fae1f143d686ab0eca1bd43a2872b043a334c74c8ed5045e0d74700841507e5334e332923f1d9e01ec9408e0719a64e5c76f93a1887e038498ed31d07e94e5e02b83b3272d334e669831f03c62bca9cbc07b0cca14341c98469069a0fdc1f9535d86560b5c25f4df1827637c4991d2a91d814c3e05886bf0faa1cee39d83729dab015c7368ecf1d323b1c100803d075e01a26f8ce57027637c476a93471d0537c603d8e07018e034c06480d51be208a401280c5087e3a449ab8dfc9dab04ec18493891cae4a040c4806f00ae02c435f87d50d663b5295bc039010d3b5603d806f1c0e19947418225045208ac01981bf07e639641fb92210076021c7004ed381720a4a72bc4d902763b5a6ffc057251a080475283371d1904ee9d888370276176a09fc43300ae0d5409f414180ae04fe1d98394827705047698ed9017a113c766835507663b5475e813b1cfe04fc98792d282874a349428692827f381c19583b302823b4c1aa843300ae4adc769843301aa01bc02b87450f8a1b0c05882711cd20b5c0a1413b9c0e0cac1588ed901aa01bc02b92c9045239a40d981bf1cae07f401d80690d561f543488015027e04ec6ff4ed58282113c76683b306aa02f421980d500de015c0c38ed51cfe09cc05886c30f8a1d1495bc395250b15842eb4ed580ae4b241148e69037e09d49ae8e569ca74a1405841418bb6050426c86090c26113c22593ad097d050641b81409bf301e41148025272d05069d88e5304e63b5426c8189028201bc02b93af1da203ac06a843701621afc36086c30faa1f5c3e287650d9e1bd43a286e7028a37e42ef856127663b249b88e65056606e40f74df99da210dc06a80bd018202e42278ec907664c8c6fc821c9ca713640c4806f0cca394c95b807b0896009c1fa4ed5906e3b529cbc66f0cd601e41128229018a06fc9d04ed580be050495b8273276213640c4806f00ae3b4406a843701621b0c3e287450dce4e5c2ef856127663b249b885731cca3b5410292e8a76710dc02b83b307314e5e03784d91da203540c48057086e02c436187c50e8a1b043eb86f50d9e1afc3ea876500be02f405c844f1d920ecc991821d1bf205149b7c01107254c8e02b81b3002606e41ca936f1cc937e60ad866d0cd608ac6fc809b014201342124df99da210dc336866b085637e40408cb30a1a11a295bc4d9031201bc729939f256e4c8a729ced11cf210dc03c92c904524db40d981bf1ca54c7601380c482834ec40a05309845a20d20a0c141028704d49d74141828605049cb93091d7a4c3e9878eac9bff3b6403784331bfe39fc138931c9bff3b6421983d900de04e4337866d0cd64c7c74993571bfe10ac0ba83fb13cd4c2603782f71cfe01e4964939f045239a476981b3037e09d472b81fd00764c2441b8ed8a613015c06a8433252202c42b086c10bbe1f5c227869526123b329cbc05f272e13649d693b18896176a9d6ceb9261e3a929cbc4d9028201bc17b9397275a01e49648229036606fc9cf8ec91ca611042ed53a181be09a29cfc079045200cc332844b07e9394e02b8ec91da23994729844f01aa10dc13a81fd0bbe1584948539785ee050495b538d80f6031295bc837087a13640378e070cda1994335936d00f6112c1f883f500660d341ae842f00fa4e3495b82291be14ade03780d507664ada9c6c26f018a08a406e8e6ea6db015c73c8ed101a201e49648229076639940df82751ca64d7605881fd00764a1636186af00d11a7e700869f1dbd37c673f8df11cfa136434f8e789c0f03449ae8e0701864db49428e4126e24e829b9ce2d1d8203ac992c2f702954a16998939726ba4a1499880c326da4aa49cf5285a6624d749c6936d26e64c947039347259e05ec02b80b1250a4b1c0cb8e20a50b1b043eb86f50d9e4b3c0bd928502923a0c17b8ec0a50b05ec05b8e831d824a1417b822b0296003c10e46c98d9202c29d7ce2b09b2389a992d35d01864ebc0cc932526e24a9a992c19926494e7e9cf82731d664dc4760539fa68e39d473b9371273d4e4e9cf8ec0a64b4db49925373818619942ed92811d9a4dcc9c953afa6da4cc477084d924ff199493f53ada646136473f536da6da065c9c6935d258e388609a8e20a6db4db49988ec0a75708ac14853a9894a134a9d3c3f707e14e661fb81a508d14db69ae934726623a0c99893a11c0e4d749a392cf273205ec02b939f01621b043eb86f505ee4db410e822b274d4db699893a105ee381c9ae9347259e4e640bd8057273e02c436287ad0e564e3405b80bf03664d1c9cf81f305624db418c53a7a71a4e9605b8290a74707e414682b1065a0c629b4c05701621b143d6872b0d86) (q (ReplayFast.packedGroup 6 0x4d1c09d806f00ae19b433485330aca02c46fb85251d7a09cc73f4df78cca32fc6cc8d9504320c5c73a4565a50a1b0c3e287450d821f5c367813f02824f3c75c40a1814215942188df28acb15940508df386124f322b2c565255202822b2ce0701420c9c19b84451d5602840be844f1c0e0c9c19b8e9f0142381c19383370aca397a3a5c27125191596050844b1c0e0c9c19b806f0aca09c49428ea506aa04fc7038327066e04ec03787430fae1d541f183fb1ce64d5c6f945659c0e0cac158805701621b0c3e287450dce4a140a0801303dd028605093cd0e96028475d8445264502863a580a1086237dc2ed8564a73319942188e070a4214ac76545658cca10c42b24df7a65e4a0477040a18e9602849dc85db0cca159670393bb0a4102866fb85db1cda061c03780570e9637dc2ed9389016215941c7818700de015c05886c10fae1d5437a86cf0276199476f937724fe038417b81b907c20f8c4848149043a0fdc040815b045602847004565a712184430485911d9e1b043eb86f50d9e061c09d806f0cca196c7708dbb26ee0bdc0dc8cc3198e052c10e8cc10cfe03bc07685c70aca483a6fbc74b1bee4e249cc53b59d9e110476f5399830e01bc02b80b10d821f5c367813b0cca196c7708dbb1dbe4ddc21f8ed705ee330c9c3ccc7029616cc2da867f26df03bc076920e9bef061c3a5806f00ae112c222844f1da2399c765835504ea02c436187c50e8a4a141cd474b9bee1d2c9e393cca6031f5c3aa4df79bee3946218843508664c026fbc74b1bee176c9c484af1ca13b0e03c80c49ca3176c037818700ae02c436187c50e8a23a49db8e6287e301ec1f848e980ae0ecc4744df7830e1d2c0378057089a1144224938901621b0c3e287451bee398c9da8e649bef37dc1d993c29bef01bc0c3805701621b043eb87550dea1b3c35f87d50d5611442268449027637dc7648ec31ca20f8a6fbc06f030e015c05886c30f8a1d1436087d70d9e04ec6fb82f726de052a6fbc06f030e015c9bb80b08e971d2c6fb92df270e4f3296fc665086e10cc96f53879bee176c9c4806f030e015c72b80b0a703015c05886bf0faa1aac0348005252137de3a58df71d66113c9914df78e96015c09d8df7086201bc0c3938901624ade36087d70dea1b3c0c3806f24fe4ddc1f086c10fae1d543678187086202e405e813b00de49fc9bb83e305ee0fdc1fc83fb02923b1c700815b009a02726fbc187086202f4037844b089e3b24731827501621afc36087d50fae1acc36786f50eaa3b0c1f1800707c239dc9ab82251bee08ac0434ec384ea02e405e806f07ee0fe41fd8ec31bee4d5c0268e772702027a728c18700de015c00383e100d239dc0fe93411ca11d2e0378057086a0ecc3a585db27124e1c75e8189256d4e1e3a585db27120ecc21a806f00ae061c95bc0b10d861f143a288e89caf1154334866d0a6604ec3328ee126ee14949c348e987260d341aa93cb1dad1d2e3a58ebd1cc206249918435027601bc02b844b1d720d544748df5a50a04fa474c7430e8a1f5c3e287550d860f8c05883fb04e237d49ab8e748e9710d41c7845500de015c0c3874b2712114c05886c30f8a1d1436087d70d9e1afc3ea8765030e02f41d98435027601bc02b866507260d3400883f32732051a3a5c44b030e02f41d9843500de015c9e880b104e609d472b8e5b06aa4d5c11283931bde08ac3a583fb11d24ada9e8c0570d821b0c3eb87c50d9e1d141c993cf830e04ec037801106aa052c17b8e568d3f0b5c195413b82761a7c9e6c5db26454f2e33293c980f60fd209dc69f02764f1e2289322a76b0ecc02b93b4a77b02c436187c50e8a0ecc9dac35507251a7e068869ea72b0184062469f82764ef41ec84490d3e4c062ed927e9d8b1ab43eb873d06e51a7e762813b277a4ed417b8273086a1a7c910c4490bb51a7e03d8665027611241fa835d1c0e14841f8806f027219bc3368ec724421a7c76f83af08d605d49ca4ec58cca04ec70393bd08921484291807b07ea0d741a683f107ee48fc9da8273030e01bc02b80b10d7e1b0c3ea87c50d661d943a28ec51d8600f49e08e87278e4c041178086a78f0ee423453c180f619941fa835d004e0fc433593a1018a037491253b79be212cc7124ec580ae4edc1c983af0a563b129dec13b277a4f0421893c6a783199470384310a4210e421a93c0a77b4ef49e4813a9be3061c0378df0a7934f0c9e3c5db278b12bc76753c3889a114476753c18a563b429dfc0b905214ef609d93bd260e3b5a9ded3b504e601bc0c3805701621b0c3e287450d821f5c37a86cf02760f849db8e0700ae19949dc8521073615842ef93bb8a563b7a9dcc44308a23b7a9dbc057276d4ed609d8665276a01ec22483f5006608a49d88e82a6db4d1c02b83552772381c02b86650a420e4c1d9936ca773110c73e93b787660e4a9dac13b260e3b5c9da9391097a4a9a9dace8300f24b2473683092712061c037805701621b0c3e2874527663b3c25e8df11c594ece703866506aa4ecc1d98edf08864caa9d9c05707254dde36187c50dce3a0c03c92c91cda0c249c48e0700ae4ddc0fe81b50452079c012802f05620acc0978e2ca75b4eb47648433106e3b2a9d6c439086a20dc76853a784de09d472e539780ae398c73b8e8700f208a410081b303d14db62958e7c9caf) (ReplayFast.packedGroup 6 0x177c9b885610aea39dc34b8e80828705f4229806f00ae050c9c480b10d821b0c3eb87c50d9e1b9c1f09323271239b40be806f02760bdc0a580e50cca2414703805704024a34158812f26e5159606f809a87c3050c99181431cda028407681431dbe381c1f08df91d050f860a1817d2712114c05e8e8304520f84112414382fa15940a180a126ea114c09d806f00ae199405886c10fae1b3c37a85b51cc20bdc484814b0292003c0ad821d045608bc1168def25f6392a2dac6c30f8a1b9c2228057040217520a1c45301da04ec3328e6702863aea2b2c83708a603b47338e7d1d7609d403c8229044a061c1f0c1b304560f82229c0a11d32028407688371d2103b672880ec828708042da40ed88a64aa4229867f268e4e4c0378057027603b42b29323030e02c436087d70eaa1bd436786bf0faa1aac09c81428cff114c9918453271203b47678e6d096e37c471643e180de015c05886c30f8a1b9c09d82012512079c1588c3e828749fc741936707c2050c22e83e28acb028474c845381da381c2b2832b08a6176c1628e9e88a7028422985db1c0e0cac158806f00ae11442278e631d9a08041368189263e02c496b8e768acb03b4050813b00de015c332865b0aca19fc9a385db27161144225844f1d4a36dc7648ecd1d66327473b467f81da15942ed80a100de015c228844f1d4a398c7598275040202c436187c50dce4a14731805725d24e5a2b2c0a108a73a1c0a0c44f0bb503b60a092a902820df40a080ed268e028422940ed828203b40378057271215941be80b08acb1b0c3e2874511d105062ed80ed82820df405080ed268e050495484539d324e4c1d9806f00ae02c435f86c10faa1f5c35586cf0dea3a0c0a182f72645050e09d806f00ae052c001800f00d209fc10e414181da381c22881411d4a1a7c969414188a203b41c78e070c12184c9ae844b014201bc02b8565089603b49a383b3028103b6076837d014203b4229814304260ecc74c8e6d00de015c05886c10fae1b3c35f87d50d5604ec09c820100d2000c99193670295114e9549388828719ac33780a1017a11540768e83044a08a40df826900660e3c037805701621afc36187d50f8a1aac3a2814308a64ecc76b4143871e19941f984151da903b61d980a11c0e015c22880ed015606247528e691d260c9c1958201065a0ac433f81431cfd19fe05e8229044a06cc11592c081db028433f821301da1d0699a82711cb903b633f8e0701da0cac1588327089601bc02b80b10d861f1437387411bfe39923a0c06f00ae4ef233fc0ed089602f41d980a100de015c33f8229037e36ec6fb826d1cca392c01d820700d21aac3ea87411be937de05080571cba3a347268355007607f403486ab0faa1d041c94dbb817a0ecc7038327065a19fc112822b0896015c05886c30f8a1d143738dbb0bae4a242b08201027e39926ddce0706560ac405e8e5d1c9a07f4970467f9cde396c1368201250a4e022dac2f715d103b622580bd0766028403780570cfe16d411481bf01da39847428e4f04da080401d8e5281db0ecc050806f00ae4e9c076467f8896028403780570acb4dd42b280b08b6b112c0a0c0a100de015c7378e7504de03b69e880b08143381c05080ed086205042da85db25023b8425793988b6b0504218838f087210f42da93a10bb64e422dac6651db23b449e08520828310c4332843508664b7c93f852126e24f0476440ed82fa03b40a080a1268e018409d8e070cfe176c9918e830cca16d233fd3b5088a113c76540ed81da37cc07680a11c0e0cac16b867f255136e605893010d8119fe1c786090c2637da076c0ed0bb64c8c037805701424d1c0a080ed0bb64e4c05880610276381c33293770b6b0bdc48480c501c23b7a076c0ed028203bc9dc8ee081df11442228ed881db050405093470276015c6dc9393264601bc02b80b10d821f5c37a86cf0172050405080610276199432d937705ee330c6639369029619fc763800f01de03b46dd8edf2436087476b85c70b6a483a6dcc06f0cca196c22584451da23aec6dc8ebd1cf9327617b8eb8828305f40a080a11c0e38820a0c141193a395c2ed93c51dc132760a080a1268e01bc02b83b31cae176c9c980b126461b0c3e287450d821f5c36780a1027601bc70380570cca3b8429093c10726327400893249caf02849a3806f00ae4adc9c980b12646142472b52b78bb605060508e070282388619592c705ae388274fc44f1d3d37de22884be828305046fb81871d4a11347594df79bee4c8c05093471bee4e4c037805701624adc0a0cdf702820df60c39322828337dc99180a1268e37dc9c9806f00ae02c436287ad0e561b0c3e287450d821f5c37a86cf06fa02e4030813b26da0bdc0a58011001e050410e856104564e8a9b6d3471cfe112464ec6c30f8a1d149a3936d1cf10df61d98df7014201bc02b80b10d861f143a2837d273a4dbc74d437d80de015c05886c10fae1b3c22a838f0a12114c1d980b9017a0284030813b0cca4ddc17b9369193a05240a58ec702b60394074835d1c2a0fcc028837d02354dbe03082cb03f215841cc4df781424d1c09d806f00ae199432d84510896113c7528df71d6636dc73b8ecd1d923af617b82731d73330c66380b10b6616d433f86c10fae1b3c9b7814a9d4b061c0c48ebc9bef112c22884550142)))) (q (q (ReplayFast.packedGroup 6 0x1e3435d93788dc7428c09a8f6c8da3052c362c6c504451b1e290848509dd1b1670d86d08bab1e343964349a2fe08047c14341869219d41a043f58e5e1d620acc6c3014a02ae19b8645064d02961fa80ab014a02846ee81591bcd089603b8195027505660c08073268e018403b8665044a20dc70b85d50ac2177c0fa80c3005e0562361c0a11ba902ae1fa80a5251601dc0508dcf1bba372413a81810566379c039805b014220dc6f080ab086602c436187c50dce4a140f781b3037208a46e840a588ca03bc98380a48bab02846e880ab1bc2376c6f28273086601741aa83b125dd029605080a51bad16d605886c50f5a1e2c28b40a5814a03ba10ed32d044502960529347106e0872112c44f26e108760508dd105ee16d2052c46507ea03bc052821d00f2089411481bf04564cbc9d3818700de1a5c0508dcf01ae4c5c02d832f2511087699880a11bba175422286652656087234bc0a11ba519fe36280b0843b19a433780a5068e02843328dd11ba6487c17b821c8bab02949d3818700de02846e78de11ba2374c02d80db086602c436287ad0e56175232dc15b0289175617b8187014216d4197937b056612cc6e445b58cd219b429980a10cca487c6f18de10a4a32fa232c0a11b950fd60508dd686fb038422080c48277038422180c4814b03bc0508dcb0bb6113c0508dd700de04ec41b80a500f20894115935726824bac9d680a11bba02846e78de11b9a36f413a804107f6033c0a1d29b010d0296052813b06fa392209dc1431c7a4c1c09d4143a60e3a92052c0a501df02846f340a58bb602846e58451014203b40528de281db02846ee40a5889e4bac21880a9014a4b3c07787d70d821d0c3c380b109b2113c9758431106e02846f08ddb06aa03b428b40ef8dea1b3c26c80a10cca196c6e78dd71b6a06e417b9387044503b623283928157028406c8de0815302846e840a5814a09cc1388e60814b1b1c73a40a181da0284703832b058a0c9c3378669069602a40768e070286029422892a8815303b43a080a187ea1a5c05040a5a51616d409a81831c5502862ea85b5014a02ac07680a11c0e015c7188e37040202a403c929f045208ac193832b03664b12054c2010142390c2da80ed1c0e03bc71a832b056202a437585db0bae1e34222844f0ac21d24722813f1c8116d634b8e0701da1b8c34b867f0baa03b40508e311c6e09b42da92a88cff03b433f8745258603b4703832b058a38340768e0706560b14050934e8e8b03b433f87419c0e1b8e19582c5014238ea33fc0d101da381c33286150c1219fc193832b0dc601dc945815905c600bc19b82290e824c82371c0ed1c0e0c9c0508e3104da4d1471b467f8cfe1a5e7038e028cff17540768309014238dc718867f08624f3233fc2010142390c03980ed1c0e015c058931f0d8638d43e286e725fa0caa2eac0ed0142381c30a8609064e0cac19b934d05c50fd69d88665247e01ec70386090c2617541fa80ee8bab02849458e4887eb056401883f5089212fa2dac665247e0284703805708964e7c9e5803106ba49a471f8e371c8238c471a803d075e034c10080690d561f5437185d48acb2a8c550830d1565114e1aa92b4828719bc33686650ac903b607680ef25164a9a077c0a11c9103b607680a110ba38f433280771c0e056407981331c1d03b62ed8837014218243098451089e050c07680ef1c89050e050844f017a381c3328e412516056471280f302663842076c0a108a2113c22586090c2603b472180efa51612fa076c143268e0284228813b0862030405e80d11c0e1994077928b02b200bc07981f50ac203b413984531c3903be0a193470142114409d843101a238d413980ee82870284228813b089610c405e80d11c0e199433f8e650286390c13a80710b6919fe0508451027610c405e8e070cca19fc0ac802f04521a5c13986c784ea396a34bc35500e60ecc0688057256919fe0508451027610c40688e3104ea03ba2b2c077255e056401180f30aca03122dad28b02b2389c0728cd28acb03740bc4453826638221f0d2b90d55050e0508e070cca390c73c92e302b104ee0c5818f1c564a2c72340efa50a03b602b80730d3a04fa050c0d1014203b495440a1814204ec33786650cd203bc0768e9902860bdc1a3821d865e32420a1c0ed1d8103be050813b01da3a6433786650cd24c8c7418079259239b41a38201065e2be2076d32f02864aa40a180ed1c0e0cac229821d04d603bc41b82b100de399c16b8e2901d6061496a40ef88a608741358e0702860cac15880ed00de015c100928d0dd61e3436380b1031203bc2ed421d88a603b40a188371c0e0cac1588327065a015c73e807925924a7c1148e67045606cc100826d2581050e1f093230b6a0f84076817d00de015c22980a102864d1c9c580b10d821f5c37a86cf0276199417b89090296052400780e902b60874115822f045a3b7c70a8e011cb2013c2b245b582864d1c7398143268e39d40be845301424e2c09d866f0cd216d461f834726fd16d69a3806f05620b2c98c43e181da05f4037805708a602840a19347271602c436087d70dea1b3c1f085b51d7611142ef93710ac215d475986971d7d16d6076813b00de199417b89090296052400780e902b60874115822f045a20dc7098dfd1caa176c02780b901350f869a38e7d088a) (ReplayFast.packedGroup 6 0x9cc4744755803e1d526e5c06d25b9050e03681429b93016c94846858cba1a123f4c0cb25a115de03185768d27017434946c584e61b123f2c071267d1f8e13a8df08fc310ec97247938cba1e4a1bec06306f91f7613892f68fb7198c91e47d78cc64ce23eac0a1243d1f3602781de8f83197493a47b78cba4972034c05700d116fe32f85be8b77197c2dd45bd8cbe16f22dcc65f0b7116de32f85b689bf198426f44db8cc2136a0a2c06f0289079e02d81e6810f01b4043421f80e2087a0a3c06f028d052e037814a872f01741cb439580ba0e52041c06d01050e4e02e8392873701741cd439980ba0e620a4c06f029107ae02d81ea83df016c0f741e980b607a20f6c05b03d904a602c812887c701cc1f1408580da0212044c06d01111eb622f91f4855b188c15642ab8c460aaa157c623055d125e3108496892b188424a44938c42124a154c6230551088e03882228d03197434042fb8cc60bea270c66109c1137633084dc8603198c18042ff8cc60bfa17ec66305f9191e30f86468923188424846838cba1a0a343c65d0d0d088603882208f4f1f343e0479d8f9a1e7238cc7cd0e311e5e3ee87da8ebb1f743ae47538faa4e3a348c7d50d211ce63ea87528e6f1ce439b47278e721c9a389c7390e251c0e39c87028de31ce437846d98e721b623cac7970f291e063cb87808eeb1e5c3ba47638f2e1d8a3a8c7970ea11b5e3cb86d68f431edc3d3479f8f6e1e7a3b0c7b70ec11d3e3db874e8d371fa434d47998fd21e823b5c7e90f311cbe397876a8e7f1cbc39f478b8f5a1e2a36ec7ad0db91a563eb86948e7b1f5c39e46e18fae1b82333c7e50ccd1f7e3f186668fb71f6c33347c38fc2199a3dec7df0ccd181e3e186068d371ef430340158d36005234cc69900291a5634a80148d231a4400a4dc385ee061c13983188e97016c3a546bf82fa1afa6dec623267936ee027924087db01ec1f640a380ea028a04fc075013d07ce03081f287df01ec1f743f380f60fca0fbc06103ed07d603081f483f301840fc422780f2089a275c66509d513b633284ec89df199427744e98cca13a21d3c063074d04be02f812e813b01d404e409b80ea026a0a9c07702a5054603b815082af01dc0ab44f18cca13c26dbc3d902b108a603c82289b6b02849884aa38142378a550c0a11bc11f160508dda8f1b02846ec47878142373a396c0a11b991bee0508dc88deb02846e146f3814236f21a4c0a11bc90a2620f867c81630d24144914b230643ac0be916900de3e4409b80b120e11b06379821e816303c406b805f025e06648e480b1045a1f1489440b1837209b402d821f0dea1f5c36080b10dd710f425b91c285130d2414486eb21ca3dd4899915f200601bc0c3827505ee06e406482230df61e34369815f0d7e23a482d82330f8a4462375c26f0dd6437c79e8fe921c60804036822f0372087c3c3885c8dd709bc03786eb0e5a3db47fe80d3040200e4197815f026e4b7482b8239221a1f1602780f100be04bc05d84b7095a12e408f922d094a00d429e836a8e5b016c0c3806f04de017c17b81b91542088c09786f503321f5c36087c501a602c46da872d154536d60af8aa3a02e10f425b90148f8b09bc5518efa8e5b08bc47446eb80de09bc8978f5d0dd63fda383cf1102c23bea37fc05f25450a261a4828921ca3dd4899915f00de061c17b805704ea06e411186f50df61f5c3c686c10da6034405886bf20b603c402f812f0332462c21e84b723111afe03780e902ba0512144c3490512438c8978f6d00de061c02d8201026e415c0788049065e09bc02f812f016e1afc01e86e7a4f245b2367c41b08e11afe0698075096e12cc8b79173087a02c494486bf04561f5404f86ab00d20ecc1d79171083645b232dc70f06371edc37f42898692017c32d805b05123cf409b903f01e204bc0cc90f7018602dc0788049065e0604069807104de1cb40ad811f063602c435f87d50db606c4291852521ea130c23a431b887a12dc87942898372016c038826f00be061c17b82230dee1bd437d87c50fae1e3437386c10e0e1ca43698db50d9e03c409781991b6e034c10080b125d20cbc2b080c3030e09bc18d828904564a0c2ee815b23d2144c0a44db78332061c1378fad01ae02c421e84b71f4536d613781b901d2057436246cf84de01c40dc82f704461bd43eb86c10dee1f14373818700b63c44069820101624ba421885610bba421a32dc07104de017c7ae90df01a6061c17b8137209e03c409780b7033245546da87d70d9e1bd41118741001e196a6dac0570d8202c4669c43d096e454264ec4b321ed05c62e7867c82df05c433d816e987f174c1304aa3819a08bc0af88e89543039407886c5120b057c0ae8fd091d301c417b82230df61e3435d86c50006020a42ec26f01ae0cbc14446c580e2061c17b86c502891e1e96d86f486930d247c88759826a42da3aac031248e0482368c06f0da10d261a48f5d0e8b04d484e474180e201d41118221036e08ac97c91008693016c13a83490566424c8538f2d214601bc0c3820101a60bdc0dc82230dee1bd43e287d70dce1b040f480b10ac210c42ee90d08e5b012408c434986921cae79e86e3826a424a1a4c27500b601bc0c386e305ee06e411186f70dea1f143eb86e70e524a349bd8349065a0baa375c2f701a600e411782210df6)) (q (ReplayFast.packedGroup 6 0x430c034921d007a42f2360c0df00ea04dc09a902b00be065c99b90868a2315842d842378e8a03b40588729016e08dc0fd820104063d347d7804b0d823c44326816b02da195c28882f4993b0ce433e46c182624c347964237816208dc37142eda60a1f6211bc7290e8a03b405889d302fa031c0dc805b04d637740249365026a432c11b909905da08ac64e816b02da1b0485e803d0bca0ee403490cf0d56195c95f8dd705e11b06252811f01ee03d42a685550c3a19f416488e885db06e41358071043e1b0437b85e5065a4c6c86781e70cae0ac41764df186b60e326eec17d018e016c13580711bba04dc09a902b096e41ec21a83b3000f1d4c36486ab26be001a6eec13721011ca63a281b900b609ac038807501621ca41008f3d1f5605f406d8e011bf11ca605887290dc73cf409b903f26ca1b8a394c74501da02c44e9817d01ae06e402d826b1be237749b281352196195c11b90990e520bd40b5816d0a230ce4288423784d601c4116803b043e1bdc97a86af046e4d4a6eec17d01ae016c135807100ea04dc09a90812056017c6ee84b70ea61b2483d86ab26be0ecc003c069000e0e4a6f8cdf126ca37d409a90ce9beb4d9409a85e5219537c66f88137210937c60be80d7037209ac0388075026e04d4815805f1bba12dc6e4856320f537be295847493a71d1405889d3016e037c7d580d702fa06e402d826b00e237bc7119299275e079a6f7c437086a3eb42578fa293a702c43a289d301da012406b817d0372016c13580711bea3eac6f88e2325324aec0f3821f056208ac04d809f02d605b46f74df19bea3eac9b28f2d01d603b4024826b1c0e3d34394816b02da37c4115809f083e19f46fb88e89be310c47014729809206e404d8df104560ac4394821e9c0f10c41168e038fba15842ee8fb09beb03b402480750372016c13580711c02388c94c92bb03ce087c158822b0136027c0b5816d1be938062188437086a3eb47d1819b00c603126ffc4bd1e5937762189081086e4c9c84149d381ae05f402d826b00e2377405b80df1e223eac0ae81311e5a0b1c19184b709660cb47d18fad087a14944e94ddd837209ac6ee821f045608b47888f4d0262012c796809b013e0b1c2828173060a0c926eec07501ae016c135807125763c440988f2d00be065c6ee8fb09bf3388c95d8df89bfb00940ef4df984fe087a6ead2991ba937be20f8dee9bef0ac435f874a9beb23a40b84df18096327404e812304ba096c2808def91d219f26f3c2b100d23796950874a9bc7113c6f0c35b074d1ca639486f69bb7376c33e4ddd818a10c42288e2303123eb26edc25d083e027a6ecc1970dfd375e15881e684c7113c062425f84c619e412f4dd5887a388a144ce270512432a3a2c745016119366dd81190a9203dc30e82c90c9a0bc23a2cf5d228204dc82793650e89372e06f841b013d327602481230136028c06f924691d30ce419243618106239c10f431d858e0baa141c5c9241d08de22c806884430d841af861c8163029405882b10442016c18e8283230643948af8e891d16400c13982f7030e01bc0dc82230dee1be497a931b25964dac0f7831f0c5a057c065814911d24d4c2898237059f49ac3404283863a088405280b1050645a41679162926f1f7c365c7950a4d0b3e7fe832f21c6057c49b910d1eda04d409b90a320ae017c16782c301e2013c08c811f0a06126c0ba922d0c3a0c14365493784da07ec06680410472372a383c7630fbd1b2e29e893700691afe374923302510a0e110826d063a029405882b103721b2c64e81b904da1afc37b86f926364dac0f382011f2208040fd81b91b8609f41418efb1e9a23a40ad87071ba703c49be46cb844206e4136831d014a02c415886cb193b3fa4117821f1e7a1bdc1008729a6361d2a365c1b904da1afc37b86cb2636079c1008f910402061c3aa8f2c8d7f088c10f82f7045e404218ec221014a02c4158831d230643948af8f7504e60bdc0dc82230dee1be498d92cb26d6079c6e181fd040a45fc1969119231a012c35f905b026a429c078811f02320bd4281816b0ca614462a8867c863b088405280b10e52438c8b48f6d00de061c09b9057056204d4851804922d20cbc069820104da01d402d80a522c612cc8b9831d03ce06cc0da910d193a45bc21e928904561f3218ec32f0dd24a6495f86dd26d6388c382831d086e21742889171045606c406f815b0135374632b85b09b9f12dc8b74dcd8c7a0b9a394c22104da016c05280b1056201c40dc87291f2243ac10080d3026a05f409b874b216e41c4372929925ea388c10f822d2252012403a80a50966472421e91c3232e3276078805f059e0b0c08f849b0c3a48b41b380348e5306e413682b1193a080479e832f05ee370c11192f50e5132760dc807104da016c158874b0dca1ba494c92f50dba4dac111821f05ee08b479e90db01a604dc1978135030240fc18e90931c4637340ad81b10a2232726e6c0f1009604623a0c63d05bd0b9607486c485bb0b7430782e48443029405882b121be452c897913305ee09cc3a08ff7045e088437c936b065e370a3aac0eb02511d0686f914b030e44bc13982f72266029405882b100ea3d7409a909d00be0cbc18c81370e52413c97a804901e2088c11081b3001e08ac01a935502b61d0405180df0ea91b0613586c091d3) (q (ReplayFast.packedGroup 6 0x344871817d00de016c73c84b722de10f43a986ab033a01a401d82952219067602483af0dcd05261d98dce815702ac0688f3d01560d9c0588149033a3e0c13881b903560874796936501e23e4417b82230df24dac6e182b1025e030c3a2421d864638247c8419d83720b920a4c0ab01b23eaa055c36704e206e402d8071016202ac0a48137026a439c81f909326ca12cc87590f70302067487a84b721e610f41be419da1ce04dc81f813521264d948758181096643dc13881b900b601c421b8e2325324aec10f822b274a03c4050812f056218f4256874b03fa0c7c86d414981560d9c13881b900b601c4058831d050603840a4821d033a4d948d984b7030646a421e87a6843b12cc0cec1351c1242ba0a4c0b106ce02ac141831d04e206e402d807102fa0b640a4819d043a4724375837d9c464aec10f822b05f30384148421d85060c740a4819d02fa06e402d821d096e4cc48f4843d23bd05260be80a104e206e402d807105f203c409782b10c7a052410e8e2325324aec256874b043e07f41159129063f48b43e641498862052437591c8829309c40dc82f70292088a17cc17d01c209c40dc805b0eb20bdc10e822308624aec35d8135219a10f4861837d079201d42388fdd07ee00e40af808485b302c41b380ab0506110c16c8199026a176c86842d9814214ac22180e10a421b1c27b8472850709c40dc805b00e2135c14180b702f6065c0cd8135215e1b14711833713a50a0e26b831d014209c40dc805b00e20c7c37b80f126ca04bc8d991b11d463a8416982d9095a060c21b8525096e187471192f10ea646a429a92bb25da1d941d983990ace0e4c111846906ae0be414146f784e206e402d807102fa04d485786c51c460cdc6fa431f8966135c13881b900b601c40be831f1c464aec10f822b026a4aac85744d7863a09c40dc805b00e205f426b80b70dee06643c591c7239210dc3d3ce23257637523c5c1b900b6087425b878b086e10f48ed478ba3ca10d48ee46f7863a135c0be81b900b61d64669819c8b0315ec2c0861c89af05f405082710372016c03882771bf203c409782b10c7a12cc37b91c71d6a3adc8e484370a4a465c71187530cfe0b0c25684b725324aec3b2878b0c3a470c0f782230a2e14d41d985670ac60be426b87a708d21ecc2e485e88def09c40dc805b05ee0874111843102931bdc37c931b26d607bc6e18561034617740a44df982fa06e402d8759043a37e409a86c49bf306e43ac817d00b6334e10e831f826a432c21a84af21850c760dc805b1c1e37dc02d81b91c1e37fc18f831d02fa37e410e8137063e12cc6694e0f9bfe0cdc0be8df9043a04dc21885db210d37fe09b906699a7334c8404df9826e41c218fc135026e40aa0a4c2710372016c17b8187043a088c37c92cb26d6052418f851323d1274e95d89d299a710dc84146c5a19610dc86640ab86ce02c47c18f3d01560384362935b1f211b160be81b900b61b1410e47dd8a0619f2362c4310e8902ae7c18fab0d8a02ac7c846c582fa06e402d821d086e10d47d68fa31bfe0c8e0dc827105ee088c37c936b01d60acc36281a31b850b967888df902620c8c17243678162437c7ae805701a204dc09a9141209e42749b284b32296455466987dc86cb0d9c1b2861c8fbb05f410e800f036e3834880815b07b61f72706c07104e64aca10ec07104e60bdc10e4e09866e37da703c441074d380e08f8e018a0605d2172cf9105ca3c426fcc15d1e210a5606e82949bef038414943c7878e0e9a6fad2bb043e08ac1474de7886e1d4a6eec7cd1bb700bc08c4dd7867a19f23eec9050fba057c7ee47dd82b6374c0af8ff0852b0f6c129804b013e141414a87dd02e10a5619f829486473cb41918f8293a7274c1464323832e0cdc16383229bab4eac10f49d38456087a3eec33d05291d162ed8fb08e57096433e46c18a0219f21e7c6e103b10d860cd922682db0d3c1c940b182da02c48bf4339832e017c99b40b182da02c48b1423785b20b4c30e40b182da439c0be80d700e21d14136805b02da02c47c18201026e04d483390af032e03c409784b3056212dc8d9874b1baa46a20b6c0b1067205b4058874504da08dc8718fe903720d8481f93650e550d8606b8163007e0d8211bc3cf0d8208da394c29b05f51b0613681b90e5200e43604729826e3f449b281351fb90f3e1e78f6c8dc7100404243cf8e521b8c3948037037205f403780d704da016c0988efb1e2208bc0af8043043e3e6c97a92bb094a4d4c35d811f011200a401883f7071a0f3c0718e011f551ca60dc826d0d823bea371cefb1e5a00fc9b28f108d83035c0af8361845e0d820b6c0b102da0ce619c8f748c9b0aa4385873106610ce609b813520b64d948534289888211ba0b6c0b102da3db411bc13720ae4d9409a90a282db03b40588745046e037c14481fb0402080c7a68faf00961b040b6864d02d6195c17a83391bb5097612e825b0cf905b606f816d083a0272360cf4d01da3c440988f2d252a03f407d84b90a921872144c0b10dc608dc06f80d708aa1d1405889d30d8201249b281350e52433c1ea86570fba08ac04d809f02d605b414488e986720bd23eec5110fb91ca69b2804901be1154394822b0136027c0b5816d08360a2485e88e9007a0eec6f34729837209ac10f87dd0dee15842b185970d5e) (ReplayFast.packedGroup 6 0x1f2c815481b9036267c10b8ed19da2057c768807500f205747e25057817601ec19580a4a0774d44815c5a30c81408627f817492e7171c4b942bb8576406e1828e02a02f043c15590159fc23ff2808c10f1ff9400e1ee84da9fe301d403b8105021e05dc28188dc8577131415d4fb180f601dc27a8fb0857722bc15d88d1100e226446e829b05561c443ba849300f611ec46f81491fd706944714e898292237a457ce89021a042c4574e89900a043c40c42bb857620640d284c913050aee0148019023200ac0f98ea5017601e403b8e891016201415082ab0e121c4438a877505763c1477f82b306563c2a15dc2a1026a3fac15d85f909253a26744889f05320aac38887751fe201ec0a489091ffb11ec2494ff1834a242a744c02900320464752807500ee3a242648ff11fee04f409a8f009fef06944cc4ff1a036057c7de4feba0420bdc80d4e899d6a00a400c811909e6069405d832b13760c547444fe589263f8e1558fe18e261dda701c0750052006403b8e0302dd3ec623f84ee9f5b006401581de9eeb0a4c12f4f6d8ada18727aec62311953b563458ed49e9b1f0c76fc6a30bcd38ce331807900ee0c0471982ec9db31e843914ed78f6a1f0a76ac8f1062a276a768c07500f201dc7f08163206d3b3e1328ecd81660a4a1b3c43906cd3b2e29d861c9d93274c2dc4ec78b8617244b94e8b8cc61e5a446c5c30b962232741c6631d053a2603a80771d123a2a353c62b0d4d3b0692687ec9d1b1c4c7464ebf80ea01dc7f1816320711a9e15d92510d4e1f4a75ec5c711d93aee23a842a9d730a6c9174eb78a1a137275ac07b00ee3ace24284ee9d4b00a405d812e9d471a942494ea182c605747f54e9f81660a4274cc6a30f85383e70787bc9d2739542484e918cf60d2a746c7d30c813a2e81d81631fc93a260ae815f1f953a1e0e281f49d0b013404f4e838b8e085c3ec930505f53a060e581cd0c3939fe038826b1c4539f672c830701390f1e1ad83c69cf313dc6e74e7784ea063c9784e7583260542739c62d0d051f9e3f387c69cdf0fec1fc8fcc9cdb187c9a891fa9cd30a0490c4e658bd2394635187ce863f10d41d9831f073138f626c83e291cf08bc4734e3b809e047a473c08311ce4cea714c0ff2405389602980349b8706dc119933a939315742e785d1014527162238e6493531e043f8877f0f4216dc2fb868093371304263838c930f09644b6c0dd013d24c69258732921f085c8b548bd8a0a02640bc488983c644ea411c7710fd91bae345867c880b189c933412381e6054208ec1230036047217fce510f521b5c03682ff104601bc0b28405034a26a2202c2ff104638944e284cf0dd6261a17fc2ff133638944e284051c2a043c45e4405898a261a17fce25138a13e4444866512da19f4345893113921014082806f00e2243c18682ff1c521c824dfc7a10b7522260378071060e222445e890f05360c04391831b0b96370a202c4f90cca25b433e840502f125b64b68e3d135125b62e089c91c4a271432e807300e226fc2dd87a1099e261c380c6210f85101671289c500e601c434489a9080a222404c896d0b9238ea202ce25138a1a2c49886891352272432e806d00e2172c14082410dfa1c0438187790ec6199c3108405130d399e06f84729ccb0d8c1d34e638db20592730c5d10cf938a671488bc9cbb38842044e5b8f861a8c2f64e5981be027a72bc35d071939563ba87de9ca301cc03889bf0b77170c2dd4e4f88fe129a726c30d05fd385e2e487bc92a7172437b4405939201bc039806d1c2e386c4cd84f5094e0db41c0838512a625b422d84049c970e142534e478b8e39163ec87990b75390631e84be9c7f18f41704e3d80e601c42e085cf12da38ee4df86f71c4216ea71bc299061e0aea718c7c30f4216f21afc6170ab2155c029835f071938b61c2855c9c571c84714d24b2691389e28484ea9c4b38944e4861f0cba01cc03887d90f3216ec4df4e258b8626fa710c7990eb5387629f80349c37143426f4e1780de01cc23c847f09c2266a70ac06f00e61b9c708c47b0efa383e3b884929c13189c9284e018f9249426ffc4f702e137e622f85c9080d067629f819c9beb11542934dd588fe13a26e7c48509d5370e0368071060a0c1c498888905020902669c11302c9274e3d087c28fc3199c2fa92508f4f1f6414d930506011e2e14d83008eb306fc11346f780e601b437b47458f961e9237cd35124a11bde22f84068dd7044c45e46e788f61382362c05b0e924bb494c92f1001607a235dc01b03bd181e27b84ee8acf15ac3cf860689af013404e444387e24f241ae922487c3110c0c283e08887110c848818d21d9110e0c58187031e42521f0c189030e42e21bec6b50e850d9e1aa83b506470e5418fc3e100d10c7602c87e1246a04a2172c3fd0086050a16cc4ff02f10a5622285d88507147424284e88447064407c8150843f174c216421d8172176a0d5c191025d067629e803482931214279851909d102c606780430802021a055c0b1015644bc73c8f6d026e04d48b19057214603c40a481fd040a44348ba804f1ba6195c14a82f5023e0cf47004149896645cc9b2916904ea0344871817d00de016c0ce8ffd0072057c0a4917101c212dc8b7843d0ea61acc9d58082829312cc8b984370292394a0cec0f1096645cc9b2916904ea))))) (q (q (q (ReplayFast.packedGroup 6 0x237e31e861c91a31a3491c48bf8bf217ec7f2489f89fe14ca44cc48509d2271425f48818b86143444086010bf216dc94b8680910f175c95448818a1a170c4d484da905314ec414487f8ab2155c0298e568f5b1f0c3b0840a89b7143426d47078e0e1eb2436c5370b6d210e18385d301320992417c375070600d22b3c04d014507860f082bb017a02ec2b388430656177c43483152339159e417856701560784331830300ea01e42e888ed04ca22642e182770c463b5a2b3c0ab03c2198c181807500f2159c2e889c104ce22fc2e181d110bf188c843456783c20a8415d80ab105e217c01581f30cc60c0c82b80bd00ea00b401480790c62078c2e885d910da099c15383df0aa616bc2a483a70c3a11e443f85371cd6159a43fc95910fb3d5c89e83af227d21b631a885f905e07840558303057602f403a80790ba21764132826704ee074401581f310be271c478886503c6452242fd0910c821f243e7870b0dde36f444c88bf23e62102417c2bb0b2620bc42f83df10da21be4e3859910c9217e417885f10db168c2ca885a90bf20bc42f863510c9217e2d28599138e132c4aa482f83c20aec05e80bb105e18cc195886d11e2217c4ed486d817a168c421886910bf0c542ed919c906714ec1d0858c905f078433180ab060601d403c882f0c3e168c2e8885f04ce21042e181d1210d20be15d859307be078433180ab060601d403c88f1054217444e882671196170c40dc1d10da3188c36841e1857607842c988450b32168c488891f0feb18cc1efc68b0cb1078640d81d111a202ac181822b0576415c752807b00ea00a403c802b03e6211441782a7113e0a642e8891704ca09dc41981e103c6244429d83df1e4a42cc03385ab11f50f7e44f87f500ea00a400c81270c72187423e84851206047c484810f1f920f741ef8f09019200e40a14833a136083c7ab81330dda1c2c156482fa15e04d47c1481b81560c0c03a80790ba2099a368c7bd24960aa211ec7970bfa124a055c0ab047a247c15d88d10c563a9440d8309213a18ac30f8873211e01e403b87c90f8e1c543cb86610bfe197c7388e1f1c720ae413881b9030a03ac368481b81560aec46888731d4a02cc015884504fe07cc14890a522620acc8bc48078c3e1be211ec0ab11a20aec34588b90c6a19642d4891110e602f40598845052209fc0f185d9227102ae05584c9100e08f405e80bb00f2224c19589db0bb626ec4e840ab900e0a8411e82bb20ae01ec03c80ab1126206c7d889a5105e25e47fc89d0905f27444498f5d0b8e085c2808fb1134a3a0c7198ed5027a20bc1828170903708f40558893100e26444e8881b13b520a62d58556903718841508819862a3a0a055c2bb017a02cc03a802d00321a2c0558819098a18d443784cb0cb221b4237838d1036260c4a7899912d211ec1b78491200e1db43bc84db07f6468a40dc2bb0d16132c0558819098a00b400c86350cb221b41c680bd016611bc43783050cc6415c41988291d1221f44b9881b12c520a643d894b1052206e23d881a906721fc4a389611052116c29387911d4e1e5a414c5c12426433240dc62100ea01dc3ef877502de04142494819898a02ac331881b1042132c40c86210ffe20a449b84631025206e15d8029003221bc08d8ebf027a3fda055c86f05763a9446f881b133e22e403d807700f202ac014801909b2131408d8ebf206e1ffa40dc81b098a221c10b80290032046c76888210a1a20ca40dc02900322204262811b10353af60f1856691bf0c1446f48e388ba179a46fc68b057602ec059832b05220d0a46ec8dd1fbe0fe47ed48dd87f60ff485f486d8a0a21b246cc4631e9922e601581f290db01ec03a886d07aa0f4c213486d817a02cc03d80750b9e3aea403c23d057623c4436880711be21be34582bb01763ad433d832b0689201e2628feb100e21bc46e830511c602f4059802d0032132c46b88b90a0a2364237838d1d13116c1b791a29173188475e866300ea01dc0bb81051caa3ff2436c2bb10da4084403813d21a221ba436c07b1d1108f615d807b10da08f445c90cf100e238c7448ebd0c3e198c3ec8799027a3af447682171c66180c2dc50d180f201dc870821711d9433e331862b0c3e223437c501ba3fe1a0a4ddc315121d22e681088e31172408403d80791376141427c8969133226c47fcc21707ba458a4ddc30500ea00a400c8077023e05da45cc2a120420c1403a80770a0605dc08288b926921c2498289b1042e0bec18a89ba847b21b40d2823c9053171c414423da03608f27f8c505085508f615d8ff10c56187c331807500f2201492887c90e161e5c6de823d046a3fe2866c5cd12e53fc640383051fe142e62e5879690db21bc85c886f10da140c27d888690db21b426088878ffe0694443486d8c3e01d403b830502ee04148fc886d21871f243859348a17321b4150861f10fe043c15587130fa647e285bc2ab214f1c4c3e99250a14701d403c85d104c942768158844a1330a6408582aaa12b0a641555021860a01d403b9020a11f171c48b507b83aa0a6483d82a89fe3198c30f8ebd11323fc475c503780f201dc4148217211e04c481b509382be3f023c9c61f062a1e4a731ce630ccd4246315862911c9421e3868dbca1071f243858dbca0f71c4c3e9902a85770aec17850718c5640ee30f903aa0b7) (ReplayFast.packedGroup 6 0x30405a8fb6a2c7017c09a90baa2bf008c00b8118a1e71f9c99450e789fa0e32043c26d036a08e40434391816a005c87340878286021c1c886b7263607a2861c0410285429e1838118867b0cf46fb49a583f62692846cefd0d2d40be74690949f6f10642384f15a61202a277ec0c1004e4f2c0ac458f9f560ff477e42b7856e1fdc2c74dbfa14e4d224b2c4a5206d1fde26090368fc7173c238458f91c20adc1d493a90b1e0adc3fb8dbf0fc623841d484d309463c544dd89651f393c562c787f70fc60eac7db4dbf8fc623844d983a9018202d46df85a11f420eac23a8fb48fef1fdc47083a909a51fde3fb8f14a0530c1c4414f15856e3c542c788e100c626cc1d485a11f4e128c06080b508ea3e944b2c45d12ca173c0118017004a452c0ef90e102313c5687982b69bdf17ec1554dc18f921c2c84a4dbf87524ea23fbc58f0fc50ade15b852d80c63c3c02f8511826a40a215bc3a9018202d415b83b3076a14448448def2119144615b858f075214444dd83af076614b483c47e380ce2152296c52d0d37154c823452d80c241440fe88548a230adc1d9805f0a2214a609a902e8a23017c2959056856f0adc26488e0856f3c542c782b686b311d478942b780c23c1402f8eff1e121bd425484b1056e1464294852b0a5a3c4c0bf80d91fee435421a83570a9e437c33e8f0100de03ac3f192d51e160ac486142b7875226cc8758f1321aa10d41d8835901b214443fb82b7134d0d6602f817f1dfd0ade78483571b820184782805f1dfe36fc37a8055056e3c6414b8f6c86af018478280b504ea09b4785935b1e0d0ade97892ed073600441ac835725aa0adc320869b0f8d163e291858f08c63ede1d480c1016a11d42ed8fb6a2ab0eb47ce512fa25e19f28a8c53b0ab142468488f628fa31d443e8514b8b6214ec2ae5139816a1744148412584da01547119299024a079a886c4e50a41163e23183a911c2017c2c793a9221a0ebc899c9bb026a42fa897c11922530c1417a510d818202d4031805f08ea440609a90c4a1e70ea447093a88b1f118c1d480c1016a43cc2c783b521ef11d484450f58e160aba2c7c4630752030405a806321e9162e2c7860b0b1543ce23183a9018202d403190f321eb11d483e50f388c60ea41d789bb20f20184828859311c2154c82381fd10c211dc32350ed875e468a875c3a91375439e0b5809a9fcf058c0ae8fe6a1cb11f42808e4aa1c7189c34050e18ba6026421750df817e008c90150c3817e0ccc19450758f921c2c1544f61a186191a744c16302ba3ba2470cf6120ea238432b8023002e049c74483b3075649e47bf50dba1a23e02470c4cb11c2421a83ac8e11ec2132c2629074a1ab018c86a507580c6008c00b811f210e41d4864813121ab3c5c1d88f0e8647004c0028322a193018c02f8f3307623caa83ac06300be0ef41d990c891c3008c00b88e10cae131408f81269fef018c7fb83b3077241d27fbc0631e1e0eac786412780be3fda092c127024a4ac2868c3b30772467a7fcc6ab25720e4a1bec37d010923867f584cb11c13fae31b82e907bd23863458f610046005c7fc90cf21a20ecc1d888e1107a131408f8feb109d23863278e3321a20ec403083b311c23d8a868c06321a23e9c2d280630046005c41e84c5023e213c0878f0ea1a3018c02f83bd219304d486450cf8c6a19627fcc8d5219e018402f8023002e18d42628945114e047c0878ff9203d433e0308023002e18d42628945114e047c0878ff9026a3c127fcc84d03c63fe2866c10f092d193614c864c91c3118c47050c7818202d486348e191c2078c4d350c78b5e11d2857c83d021e213a7b0c05f098a3d84852d0371fef3f6c784805f1e4b04c47924fdb826a04dc8124f61899603047b084b1098a02d481b84751fb51afe35f81ee9fb7195c02f8fdb1fee428679781311e2540de0118017023d3fe671989509fef018c02f8135206e421a7edc65705d23f6c7fb8ff910993d8626284cb1ec226ec8db4f618996195c7b08023002e047c82981352141414e02f90531e614286031805f21aa431c1da82051099414e0988f149ec3018402f8023002e3d848508133023e414a3c7c62d0f1d1b2e36592568f1f149c3c791ff0d011b2e36587f0a13f0c3c3db909d86621cdc3f9509183f63de245ec3071179423e38582aaa10f25340d78924a0af04d409b902ca06f43141da90d29ff320f40318023002e213c08f810f20fa0ed48444ff780c601847d28fb51ebe158c71988589fd7043c78b4fdf8ac63c127edc06300c238cc7ed8fa51f6a3d7c2b185a512a13f6e030805f00ce23544a881e3026a427a7c1c0b505253d7647f810f11353b5627c867c9d7f3f849a44e8980c6017c85681351f0139c610081fd2225395e85881351f0938e62e8855e9c67018c0308e1f8a7616324ddc0c1016a11d24d2c26d1b911a4e34981e8932313e40bc4983a4620e9a4b9c44f074d239e05c85dc8da70d741f644e389c6480a35cc1c703e5051617b822f0d720514001800f11cd1ae636992cb25761ae43f28005010525a626c814a91cf09ac4734755830a1d524b1c059031a388a4b0c48706d218724acc27103dd253e0b38122929713dc1f38282928f0e2c027855c9223112c1b483ee92071e843bf48ab9156200408788169157043408588aa91f718a432048ed88fa)) (q (ReplayFast.packedGroup 6 0xebc23a89ba808b03a402f8f7308ce01941d480c1016a018402a802506b23c7c1278f29008a3cbc23786cf07ee10347738f2d007e10e41aa84230d661ce41f184d521be3c6c3f4827104523c82022cf7300be018478f8f3508ce019421a90c908c603642a98f1d008a06d42078f2304da12647738511203a3c6c183815d10391266231806502c608e4814852c881f19ec33c805f0df63c421acc05f020a0ecc875905681d3019409b840f0a56017c7b986fb08ce01941d48f3103060d6429780e91dd2126477340e9887a017c05a80170d9e39f42888f2907ee104478d834f1e5a03a40ae84d907c61d5c0a3449980be3dcc20784670a563cc40c1843d00ca0ea401f80cb02c6017c0308f1f00aa3bf4791826d26a61ad477f80831e3a08ac24c4359875219e47db8358a03b093c05a805f00aa005c288809f1e3610540748f2d06aa05f4958424f80be0094038806d1e423b9c1278226881f3dcc80e805f1e5e43242338ff7081e154c78e440f80be3dcc80e83a91e6a1bec2338ff7081e01940928f2300c23c7c0fd84c1215d4076233805f00ca04141d990569fef017c4dd83af076642fa7d1c501094d3e0e06085da9ee704c40324f3d88f612424d2c1b5134905c628281709e331b940f345319bae0bd2297c52f0a6219f2774c06f00da01c405f8023004a3c647748eef044e0c1c0a84f1980de01cc05a80170a2239f42088f3c9cff4cec95d8e7e9dfb3bf406080b51bee44e423a8f1905213cd60328105024d1b3e06080b50d9d37f60138017084237f278cc52f11a13bfe11c8082810f140c0434ef38b9a1e5a73ace7507720eec8f04e75a3960ef48e6446780ca04dc2334dfd89420e324b2c4f7085514b6231881c8a2302fc011816902a1126600b8dfc88cf018c032805f02623caa211c16301960212207c027002e13ec87343918aae0ade30b84a680cb0ea406080b5072211d403241e58a02021e23e84a680cb07940328063010e3e047bf83ab1f09021e03281e5010e018c15b8f991f4a0edc7d342b78fc63e841d58fb4810f0adc284805f03ca01944b283910752018c32b92290936021a1c8c42303ca019415b83a900c6060c20786c31e123e047bf843d07560d3c7c2852f08ce126477983910a21126635e80c1016a0154011806d0196010c364827508e23df41fb808502b6057c73a8f3488cf018c7c0843d01824d7c1cd85610bba3e2a207c42303ca019415b83a900c63bfc2338f991e1e103c7d385090931144629885110cf9103e03187c507520edc7d28531081e3be4288867d0723429c1c8440f80c60edc7d285310f8a060c1d480cb0086103c296867c881f030405a806300aa009423883f70ba6103c1138fa31ed610ec1388143045e0a447b94511818202d420f847088cf0adc284806503ca3bfc28883a908cd3c3603180610c72163277fc023002e14bc27d84ff023625924ddc05f1e521fde1d58f2e8fc70ec48aa4511856e01940f287e30a2219f429887f712cb3fdc78947e38a12018c02f939a88cf19c433b84670a651a6e72885e686b30ea402f86fb1e520eac797852f0a620d62288c511075a3c34296d15f0fc640da288c52d0a2219ec3378679002e009432b81df11a20bd2296c6790752144432b914a8a231fdc78b442383ca01843fb8f0486b3119c33e41e586b20eec0f284230a5a1a6c288805f00c604d485645118a6214bc05080630046005c288907f0cfa40dc08c87e3899e44a2288c5310a5e018c02f85110cae02840118017225d1a6e875852d86b20eec1dc81e5056e14241d48063235641f48f084998cae018c02f8023002e047c24d85b10c7212fa211c359077207941d4842308cf030405a87e28847018c02f910086b3018c03281e522c50d5e29d855683cb0ebc032805f03ca04d481341e58fee0ecc1d780650752017c89940658752030405a8027002e14b4032838d094a07941ac83b3076a0d5c84443598752009c00b838d094a030405a90d51e260d5e4cd846e83cb005c1d4802700ca45c432b838d09320adc284806300be021e25f863d05e10196011801724f20adc296917106ae019404381350182176c78c4125a2723c42043c4fd0dea0fdc1d4805f205a3edc20d85311f7a19f40c18087067a408a043c05f1dfe032401c83b52062018480f80550402021c2a9901c80cb0d5c37a82b70a5a10f48b883a900c2017c1ac83b508ce26ec8169051031a1a6c7e98421082a108c84083551e224174039826d0402034c02a92f100ca4bb4092839b001e079496a469b8dea0ea44dd83f70d36417489c89651e233e0c6ebc33f1bad259625092288d37032401c806120a2015410080870d35119e06080b521ed0d6606080b506b10d5e15b852d087a45c41d983b11e2e25942a98f0308ce0d5a4b2c06d00e63b9420a8f1086af018478281b506ae017c77f818d00aa4bc498d91751b9207bc0fd82b31e0e25947855175818215842ee8f1892cb0cdc7c146a58d4a191a3e8c06300be185c30584be8a5b259429643bf8fa20efa8b9c713055d45c60939171206d40e626c9038a2e345c41d480c1016a130423a517180c645c42528f0920ca0ecc8345171a2e225948345171a2e60ecc8b8517380c625948325171a06e3c228b7c61b0c1e12fa8b6c64124c20aaa8b5c1b91b91429e0118017214d45a613892f29f6f) (q (ReplayFast.packedGroup 6 0x367a3f0c7d30fc148a6914842ca6330dac01a5311870a0d741f7530b8c4e42da984c45f126d4c061ee8880973b4c042e285c717394c065db85cd1ae54b3e2e192cea5fb168432352fb8bf2138297cc5c30b962ea2968c5c325a14bde97b85c50b8e2e6a97bcbb50b9a35c25ccc5c317314bce2e58b64a5df175c8dd52eba13a1a0a974c1d505514b9629f853b13054b8e7329328a5c316542f351b78b9e46da34dc69b26514b7e91681dea5bb04e427045f78b6e17dc34152db8cba19846d052d78b4240b2969c1d524e9493e315924ea547198495152d18b962ed2967c5cb176d4b261ae83f2973317242e58b98a58f189c3158c86a15b42b42fa85ff216d4b1631d85430c394b0632f87bca15b187c85646438c3e190a790c61f1e4142b692787bd0bf642b295bc6270c5235ba4d2c0d713494ace27a847f00a6013c25352978b8e1e5a350c6a10c8121b6436929722e14abe08790f4a5371c4c94d52ab83e61632953c629249d4a8e23d8e92a543492c94dc5fb05514a5608791a89fc73f8c24b52918ed61f1a70ec55f0ab20e2470e528da13a4792942c63b05c53b2e31e8eca9d2718847495075a0ea47ea941c4cb17f949fe313865d249d49e602580a2a4eb0a641545173a2e6199a939c7c30f4221b2933c5c70b8a2d32930c1132351497613b8260a35322fc8d452578e221c4c3ba86670bfa1252929c1131e5f3cbc24a524f8c461be272ace55092d49361b1844707dd41d614c9074a48314ec91ec6390c3948e621f8474a1eb43d49285229a79210fc217483f80f600d408c883ea44f0c0c375495b808a256a492c0451249487e8a5855ea43b030c097521b805e08a28e6c0c323991e2e09c878aa0b700c400f811e91f723ec61847a5a0b61e92909c4630b4a179a907c2990559482608782aaa3f3189c8f951f58d1219f28f9c10f24cd47a63cc87aea3cb18bc187868286d30da49e451df8c72164275cd2530e5138c633189038c463ae23afd34924c24ca22f9c44b239916f63af85f10be616f448184e08ebf1f6471887790ebd47761b4835d0aad476e0e681bf0ab1473611480332791458e607916318290c8e31483231c9147262ca90c9a2e243243f651c78b2a23ea8e1c5a10c8146de1bf8828a367064407c8152a35349448cbc7c91e631c2c3b78f30a31b1814249518b821e124a8b1d163183146263cb87bd0f92492c6f78640a30716a429d915e86af16a41ab517f9caa12528bac7a30f62179a8b8c62d0d01458e4408c10a2bf18cc2c35155a4960aba87ad0f50f91136e23d84daa273122430e513388f61b9c9278490a25f03e425f5129891204ac720510d8c2e04ac08151018256122408150f79b5214346cf50eb804a08a2873c78b24a636f23f3c7e724a116fe29b85bea1c31dd42e187de9b8337048fd50df871243560ee855ca1931f2c99450af8e4242b692582aaa14f187c3108c16a11b0e242174e318cbe38c283fc30d0fb540b632e90298f2e1f249945027808a229a80fc65d0c4e40ea4e9c5bb0b86274a80ec2851cb5204602288109fef125c7f082ae9f6f01144a24f7388c617b279ac0b7045200bc0a84e2f9c5e1a0a798c4931e5f181415547a78cc61e9a731c6210226398a796c65d1e43189c37c4f1ba6a2191a788c223097d39de32e865f1869051613781449c1b061c70649a980b639da18fc0d5063d0c760c6831c8bc711542f147e3876a1f8a4b4c18912d11b8e2e189a8819f033c37147e584e61f92207c433081d093e0ca824e9dff1414870469f832e1a7a724c5c310d9390e18787b6835703e40d54e3580de01cc72180711c6a4e7c7244efd8cca055c01892ad01864f240c980a49c8f00941148023017e49a4967805f0df6119407580630f8a009c33280c1279203b421c908d00c21e1c1368185014a035c985832a89c706542714e4587e20fbc23f883f86ba129a3afc60109c11bde03780710f15101e41f875f1c8e39142e086f7080e26ba774c65d0f851d7e3b0875e92af188c33187c28ebf391c31185c10f8619744ea44079c8e39142e084c11312101c2638956880f01cc036845d06de101c3af87712199391e03980710b76170432f862313a5391631185c100e601c42e789710cbe3912120d2090481230e13b834a90d7197c723483f91861744435827f107d230e46185d110d61704039806d00e2090437e8ee78f3216ea73ec7b10bd137f60de81f69b8f1d4c3a2c00d07250c8e3a2925083d70c8c0f54dc58c321632585c5ed1ca2191a4ddc61b05c5256622585de8d270c8c34947e988a2066e0cd85208eaf06e44ac46cf809e048235bc5cb1745178e1d98e748a5b18ec29d85868a5716542d18b0a89c70404271451188fe13aa24cc1950245119e2a180348847189c9398680881f0d441fc83e286b315cc4b9424f88924432092c6390b0d03a634187ed0e321e7415c86030ad502c61a7843501621adc032d2ed072501160328137008a03a47b9846700ca04141d480c1016a017c0138017024a3b9c0b1824f08de3fdc797838d0a5a12840bc424f80ca3dcc02f81251dce058c02280e9020a0ea406080b5049e14b423a8f2e849f14140bc41259ee6017c6e28dc701d21bec79a8467075243ac7fb8f2f1bfa0ec486484630cae04944d98f230c8e1f242f18796808b03a47b984670752030405a804506da) (ReplayFast.packedGroup 6 0x4b84971843b0ad606e473f548d8b4609fc2e592e29cff036c73f548b80c2018c2c580450b562532a44c3811051521e7408228a7df02649f7545b8d1a227a86fc5d321bd38b62e78e2c9fb713cc7ed53e589f24f9266bc5d128b510a632e8cd6884f10a433b84269cab188472a548585160312a41c0512486046aa40c10b269151fe0899348a8fb01441c6547b853651e608590b6a8ef170c2e48d70a8eb08a413354738a1a1edaa38c07700ea05d2a37c30d25d551b603a807b085951ae03b807b09dd51a64e28e070849519e09582e2a84b5074a1254658a7a0dec2ab428389f20a0aa31c55f0ab214f41c65461861a2f4a791c13702623c8aa2fc6190c160b82a0dc4f928354fb62c1861c85b30c1416c4283a7da13bc14181950189517631d858ca8b714fc0ed8558a3b7476c114545982f205d40798e3aa8373ad4a088034a757506c68c477d8c7a4eaa26dc77d09b508fe10b823e9fb714646e74f259fb63c947844f1b8b4e3c6a41ac697106a1bcaa2bc29b28955156116833099af198c32f8cd6a8a719843318cc6a8a30dec24084a6a89f084c39451398c7244e2a26c30d04f921ee41c806710f550ee03d943aa8931994a244b59861e0c345ac544b861a0bf278ac697014a3c543965449a83a237a9f2c14f27c9237e24288dea62b19f498a8174a88f1b1c2765445842e0bea9ddc0b72775510e18487c0a883014c2ab4835a53e20d411780a8819f010c06753bd8c3207049de543f8326480a35dc02f0d7550f6723817502f201dca1980f325860144052943b86ba00d2a1cc61f205950de1f9853d06ba1572a1acb2103c635faa14d42916ad3c5694f8f14a86700cc017866524064a940619431a7960292853c623214d50be3178e36a83733641858c88a82313e4246814f28224dc4277541189f24fb427583ef029e48c29fec14d09d54fde31d941d0c392c069fb94108b9b17341224af395c22bcc1858b00a70707548734acfa8364e0c5674e71a7fa3d2473890fe841f0754107542d83aa36f2a15ccfd061a32eaa14cbdd042e30caa13c3b1077a3e02a12c63d22715076151941c9b9701346e5542385861872a10c4b9283f12b430e540d890a4fb29fed40d27f950761528034a8370c3c18a8ae2a833011442652018c4e4802a0bc6810d0e18b4668830d1a2150563108dbd0b8a1c32a09c2f50d85504664b831518a1503e6b483dd1b314d762e2935ca81b081c0fd8f56a817116c1e054099f12501e8c08201228d501641794038c7a1224152861c9b9b3e2409a90b28fd31fa429081991b993fc604c8ff08f4f188c3d35401861a0bea9ffc28515854ff68988e711edd4fee028811ea7f3323c18a8c48a7ef0c3c1868c44a7eb04b472047ed8e321fb28fac4ff23e94fce07a80f70c394fc62d486330b1942fe85f9131040a3dba11ec62104794fbe282821ea7db13e4274436b890e0daa75ccdbd061a3ae292ad0832651479692a91e4a7d70c34739522b88ba48aa9f4c5c90ccd4f9e0468174a7cb1234275522b8b92396a85fc203041a3d5a85dc5c920753476231845f1a39110e1428ed687cb10ac22183e524553ca685f8f29076642ea9f1c04510f14c76225931ca7c318ec2c453df8cba197c6c753dd861e0cc29edc2eb0cb14e7e9cf87d8a43b4ecc90e53d98c721874233c54108cd0dde1bb84a6a7af181426e47e78c4e1f9a80dc26f01b64a22475c4870a8248f239cc8eb08d1049630c81248d671ce43594e7f84d639fa3d7d01b0f5d4a36187928ca63b01ec98e5209853248229eac13902e54f4e087918d8f7a48bc3b8918ca7a3390c92ad25524e91cd639a8330a79f14dc9e6c63103c615aa131c06304c54f1e22f8e5a8807117420153c582e605d4024811ea7870a6480b53c1821e3f8a9dec55700a6077a900d25124021a0a39ac6a30e694eee061846e8f4b18a43d28e48a773168c56853b7850a2dda796c61f1e594ed6140827f15f14ece22483f0a75f09fc2f453ad86da452a9d5c4870c394e9e21f83f0a747168c13f8b0aa7430a0476b539f8ef213729cec01d005e047a9cdc36f08b6496c79e477d8efa1dc479e5399850a2aa29cbc04d02ed4e464178556a4df49bc1c6538f850217a29c5c3830ab54e263b89010a70f0a649bfc10f245d4df608782aea6f709fc5645379821e42da9bbc7cb23f54dd632e865f1b6508f629387910ede08f29b9c4850c394dc622483eea6df197c3cb51c7a5c239448e353678a764d9a9b6cf2d18694dae14c922e8e77075459746918d221cea9b4c53b0ab54d9e1d08124a6cb0fec2f55321a64212429aec47b07ba0dbc22d849108064c863b08772a4cf197c927447788ee49428b1d26726422d52601cc03181e30541ee9162a6af11ec9025355803a00cc1c64ced99be0dbc67652db8cbe4b6a37cc7e10e260aa42ff85fb0df13ade23d8eb6a11b172c32140958a0a173c04a908ca69f18bc341534d8b46165459a53458a0a173c00f8095071248a235bc5c30d6d03a631780e88d4b1a9424a533f853218ac15c427d84fa0cc275dc07500f602cc05e8ebaa67b181485b4c838c4e18ac3148c82a673117c2318bf2a66b14dc2dc532d8b42165c617532b88be179a993c5a10b462aea992c5a117f94c8e30f8f1aa643173460448fba65223ea917c623245d487691f83f1243a12fa98fc6610cbe)))) (q (q (ReplayFast.packedGroup 6 0x8405d80bd016622e43e685930652433c2c980a1017a02ec059807b00ea01e403b86710ce619d434485db0d8e0a4c27682651ca602cc149884b10d2211448788388f9b164c7f582bb0fea07822ecc205041a082c87e421b923e21944e8865f00fe082c2e1885f1195086603a8029003200ac03b816f127a1f3408f84a50abd01fe3ff802b03ea23c403f80750052006403b886f04321344267811f0bb205bc10d88248bb3216c2d289548433164c7f580bd0bb200ac0fa80750052006403c893312de528c282850103be04840a38219111525be2e789b0926700ac0fa80bd016611cc4cf885b126626ac4b7828508be3dda4cfc99f1ec926c675d837f28d9267e2b18fa891e31ffc478807e927b0c1c701421b80ea01dc7448fdf043523c6059859305263fac43747ff80fe164c3ff852c91cb09940ef47ff817a176a03fc593299e01fa10cc07500f201dc10c88e50ac63dac7a587ff1e1d239603a807900ee3d4c7a18f050fff08cc74487fe80ff0784766807e84373f9c81e42199df2158c776407f80fe02ec195414780ea01e4044ceef01123bac1168ef0811308bc1198f4680ff01ec03a806b00f201dca6888e50ff223c44e8893d1d4a247c4d8830b1e6e3da477a8f911ee23c9c10c82170436033421c8355030a03ac044867f25620f74965807f028d2396a68859311ca272c4cf8932939700ac29d86332555239679d88e5133f02f42ef899f1f51239605e85df139623941878f969e7702f42ed9182936301e403b8f6b299a3cea4cfc5631ecd20963fd88250b3e204a487c30d00f20a044879185136214344cf54d180ea01e405585d106060992a67c0b3004202ec05e88b90bb6162a6e2c60f1b89270603a80791f8a3f041168fc6933b26ac4e089cb133a4c044b74f67817a177401581f71ec905160af81449e8b01d406580d71de13bbe7778f4504723d9aa66c2f71f1d532e24284f09c3b173c70e54c9806600c415353858b9e155a15bc501070a0adc71652e78cbe17143cb46078062122c30392e709d10f9e18380990ba6053c0a6803507ce4e1442143e78ba652141f384e9027610aaa63c665198543562e8838b21a9531613394c381ba0272a60c53f03b638b214fc65f0b86201a083c29f020e0aaaa5fc62b1d1a49d2208c41101be10fc23854bd836a09b40f454bb94fa043c50e54b9821e30baa5bc62f0cba52d618a926c841f4d0c10754b38ed61c22a58c21324b952be33192188fbb0c1c3ee4f61820a3d8224cc49909d1028e02480a2a84b19843de51378ba21562882c45d0bd94246a1280349e9f44148488f4ea20b441410081fd223544168828207226d52b602b94ac853b0a7415548e98caa23a2a56c05900ba3caa0d8c525036152ae02b80d304d619faa54c4ad0d71529e33284f50cf9529628690e2a94719dc33d82649cb3012c72c54a1a8620d74052549f862a0a8417d46e58c5640aa1e7c3cf0dc952762e7855ea93703cc07b84eaa933140c2534ec5807a0d441fe8ec524d7032403447ef8cbe170c3f787a10b6e17dc2f8926a8fdf1fbc3e185ef0d0516f632f85bca92f18843cb503da07a3f3a81ad0351f8540f60af903ca06b057c81a4981930217b272dc5cb1cb522e645c80c4a92b174446842cd83f207d416681c6a92703ac0a35491860a05d2a47ce81044d522e26a8152a8874fcc08c54079dfa11929f8c35508720e529bcc0b7018611c299dc2a105f94b9e0ca81509e4726cc7918f068e7f014c1bd80348d7b1cfc35e4a51951606bc5284a5d94ce297c2868a5ca5c314ec97341c5838a07ca92cc6c5072a372600680131b91427673982852139343e92c8d0f034a295a92cc1af03462a428bac3d31ba10af602c805b0579414e332867ca04715041d1858c903b1a0c184881ca03710dc0c7901a9f071e7c3f743bf877e1902760d443068e09dc9714ea3a2ea16da73fc0532875399e2088e669ca742fca034b198b86172458c46c98c5e3b043db43e3a4b21242044c3550872017403981850d924d4c1fa92f50d6a0f8c99d813d01111a661a880470d31275e02b8e529387071c0fb49b788720d541c94129831a04a24d9c137026a408a288c4f50a2114a602f9053026e14a24d3c5c90e0d244e18588da91ff198c32f891291df044c84a48db85360bf244dc1390fad225e1d791d49113140c92446259112189431a84c312b5189631e8889112e011431284c311aa0a6444d88db03ca041485b48db9112011426189410b92222431e8897098601144af88d50cba493a44dc0450986257c32e863d11aa0e1492785c91281225e2619026911318e431e86351112270c463898d021e23bc4eb891b26920c5438491ff1ce5222631c863d0c6a02fc03088db112e233445d832b11360c5441e82f11111236e31e88ff252a236a47fc6250c7223fc92887c90e1648244c248ff853216544d389930f2623fa4d3c62526f12606728864090ab186430582e280ab015442a494d9d46190245bc06300c2017c31d945d0c320b9a02acf8300a9220e29d806300c24fc240ec2770685015602a89b3008a132c4a64055a916269c4db862920561f1c8ff87cf0d461e7c3e487a30e16168c022894d22e239cc0c7948d1106015445b93491b7a043c082810b03a2260440e83810a0626b62e882b70ab9015602a89ad0c52170c72485370b72) (q (ReplayFast.packedGroup 6 0x1b847e1817b07323f5c10282b327010e660cc8fcf1fb215cc7e483cd1ba1035606a8ee4867b3b942b081991f9e00dc7e986e11f86016c0bd80c307320cf41d389c5069a0d6c7e88fcd00e639bc01e930e87331b841598fc2867b15840cc8fcf0dc23f0c0bd83cd078a3f5c7e68205007a3f644eb807312b23f420ccc6e11f8626c47de81971f9609d40bd81911f7e01bc01b8fd301b2016c77283b3086a4bc497680c3033106ce1d5816c83330e642b080af8bba3f6201bcee5036604d47de80d103223efc03781991faa1b847e18275006e3f5c22a805b02f637b46f48deb1f9212dc7e7843d0ea61c140578fc7040221742e58f4c815f0f549bc80c3016e11d419e82910ba614ba01bc0d1006e1b847e1820502f602bc7e78563076a4964159c275036727047e540af8dc23f0c10289cb1faa00dc0bd80af1fa201cc4e08fcb13524c6c0d984b71f7906ce13a82b303ce003c96a40af87920d8c3708fc3040a030c6f689c5246e15840578fcd007a0eec03486ab257e45a47e2923f090a521a057c0c3016e029a01bc6e11f86081406180b713963f5421d8fd1006e0ea41dd8fcd014f10342384037814e272c7ea843d1f9e02bc355843b1fa20d8c0348037007a0f247e6840d13364eea057d2bf015e1b847e189b30ac245a40f48fc5036608a24d9c9b31faa272e0cc81ee9383065c0f749b388763f441e489c481a7034c77246e1848e1afe6f68fd91f920b2c0fc85832951091e77281ef826a3ef20f5c4b71f9d062e123829080b30ed4102856303d5002e487820b1f823f24165927a8013062c02c82b300124bc496a931b001e07ba004c00900161afa366c1ef0d9a1d5218fcee5036e16147e785751fae031c01d83b5041601a4356831f0dc23f1c11681d8863f03847e9803b0ac226cc18f8fce936716147ec48f181c23f4c21a843711e23f3a4d8c1351dc926ae09a812f1f7915fe1e48fd285a318ec168857f0c39267e7e492cd1f81260e0c0826f0ea52576038827325e125567e482cb1f8524f61108e2492670cdc7e4485184e605449a988511f7d243e06a806892130ecc772490585963f2247bc07122d523c625e8fd491cb05f40d58fbe917338ac46d48b58ae23db213ec27d12624ba2454c4b509561872452c8a516b62dac18a8b80914b2d645b4830b16e9223658093aa911733f452a811317dd21eea0e8e3e90e721cc500810f13ed21ce085810d169d21be27c93fc90d339bc83c485390a642041fe8fd290a710041fc8fd090a34bd43f2412180920482425c051024107fe0ff9125228e07f47c441ff909608140ff8f48909743fc1058f56908b426c09a8f56908329e40878a18907342fca044825821e043450f480b83fe08147a845d98bb206bc0d289e28bb32bec0d189ec81ff03fc0a842039e9e202c2ec82031e9e202c2ec8f46902731d465e830b19fd202e7a78209041607fc7aa420384063d0a402c8231e791ffe1d983ab1f411fee18694ae8f9b11f491e43c38786155a194c2a106163a0a10cc113245d0086010832904310e562e783948d8f11ec086849287c322d440288a9118a0f7403d807500ee24141f081631fd10f8603d807500ee241481f432980420ca400c8029023e01d403b816f115e42b48d485c313150ca601085a11f620ca41f0810b0986204a1f0c3e121591a7608590ac87c3170476383958a020e14a3643298042168c03a807702de24f40828145111a48bc14d88448433168c42041458cc2198c48440bb8536405a010c021043100ae33280bd017601ec03b9446804300840168029003200ac0a284cb130505160a2801900ea01dc0b78029098a047a146c6730cea51c20a2c4c50289051e03a80790ce219d41334145803200a408d86c701660a341ca863300ea01e40158593115e1f340a286590ce219d414988e5028d051636380b305261b1c175828d003200a408d88af0f9a0e5437a802100f601d403c802b00ee051c0ef94a31d6612dc25584af1d960a5c15f82c10d3a0f841948f011e0e3d1478581451dc90ca6102820d2095051e03a807904be051c43d832913811f36768880f035e20820a3c07900ea097c03b8f01028e4a7477246c78b263fac15d87f48d3b2104428901710a50e561d08020865308cc1179044851b132410c421b8ba6485a10cc86f00420e844ae85a510c908562e58e6880ff04d4854406b8b260ed473a402180fe02cc10d87cd042a008414990a28043086401087cd01660a34105820d00ae01ec03a806b003201e4015807703be0ca4889911921b2445c7f6910903ea0b2c162843906aa0ed40648561212e44541ca818504e61a7210ac2190416083401086370f9a02cc00c8079005601dc2c986750cb20854363828d03be0ca486c9109058a0bdc88a46c78c6e164c33a8659041a081418387fb04a21b1c00c8029023201d403b88a5101e042c81a82cb13651fee00c80290232082c03a80770d8e2294407810b212640ca363c1a300ce132c4094215842a0c1c47b81a310150856105820d00ae02cc03d807500d6006403c802b00ee0a340ef832921b2445c7f6910922320b2c162843906aa032401c9097222a245c0c280eb10e609cc10a92b084331f342c9802900321b1c08c8e030cf20862363c84b00ea01dc0d1816f0ff500863e682eb00410ca6059801900560a340ef85d88043) (ReplayFast.packedGroup 6 0x8b47ff42718ce219e41a14263a16241a40998f8484ab0654901424b8d1a0c141a24247a60e4aa20f5c5951859001e030800683d3038491141c7853251e20ccc11303173afc24b41818b864cd20a5c5970bcd04fe2e8855c82771c3496941298e26172c33340fd842e527a072c2070781038e06f809a81ab174c7f840d38c32182c16f40af823a3c92056c415259100de1828346801b00348b082332235003611c822f2221002e06c8de6800300041234007837a24f2001c4cb05e9000600180c71dca015c0578037000e03847e980012572002c4d584bd1f923f0c16384b71f963f3c0c082750766371a005c00311e2001a000cee51bda00047e1856d0c7212b40e381f312aa00063558ee5000208140fe8fd71f823f2405780371bda152419e40018006001c0708fd3096e12cc7e78fd5086a060c00082751f920f1c7e5400783d63f1c35f8fc304da3b9410080070d564ae495f800b001a03940f48013072d003607180028017001c3558fc70d7e3f0c1368ee507663f4c07284b300163f52003cfc70d7e3f0c07e826d1dca080421e81830003000c0638ee500ae04ec0728fd30766001c000818c801710f495c8003018e3b9402b839b001a060c3a94005807a0ee44874003848e07ac00180ad01a9000e0028fd31dca000c06986e11f8609b410080e5001604fa053c43f014d0356123805f025210e406a8fd0825300147e980030dc23f0c1368ee50402034c09d80e58ac604fa06ac0051fa600dc96c40058dc23f0c7728003040209b421a80d307661a4c2b08fd9071e00142ee40039dca3f1c0018fd7025203547e185790ad903561258fd31f8e04a4031803701ca0354219825481ab0664072818b1f8a09c40388ee51f92092c7e980d51f8e04a4031814b00ae00dc978931b0eae0ac414982bb018909569c68fd083333f247e3935b033103967e380e50251062e772825503fa062a12acfc70252018c01b825501ca3b0a12acfc904963f4c06a8fc70252018c0a580031fae3b9402b80371f8a01c41389169253209540628431089a388c7ea839912c63ef212ac2b310b5092e7e3829300063f5c0948441079637b414881ef88e20b6c23a81b78ba62342053c3d1014d04a609485db1fb104a67e781b7052610c40a580031dca07bc7e180d11fb2114422581291faa3f449768073135224cc7e541299dca0c7c22581291fa507be148867b0cee07bc0e2927b04cd07be25e8ee4836f0a442188ee500ae02bc01b822b03de19e4149824b04aa3f147e08071036e3f2419b81791f9603440c0885083df0a4c6f68dd71f9106361d9890e829715842eb8fd8827f0c7c7ec40039dca000c2b0813f0006008401b85631fb2098c7e740039dca000c0308fc3040a21647e4800326b63b942c980af006e22dc4d5400380063f6209fc56d1f8501660e381f480170ed4349400380423b9401b814b1fa6031406a8431089e112c7e78fd1027e1d2494c800300160d9c01d8fc124ee01647e1400b9dca08141058fc324ee3f02001c0370042052c7e98ee508963f442278fcf027e4d7c3588749253211447ea8431077a035402c8fc30b06000c00581ee80073b940578ded000600f401d8fcd1f8249ec0de893d05620b5418e40599dca02bc01b8059056226aa0c5cfc703163f02002cfcf1f8609b402e80d508623f6422584511fa23f54039835512124ad40578037031a3ef477289b70e924d7c94c86b108a600122b6c1f9097b3f2416581ee88a70ac4097433d825e12b425c9422863f3b947eb8fc9015e00dc6f682950ada15c409a89ab1f7a0b0ca0f42db88e213f423a414b81c24cda09dc6c51b920e6a094c13f1fa10016034800503cd02be1238fd9015e176a07ec4b31fa902be0578fcf01cb113c7ec40af815e3f4c16d8fc301ca10c402d80f91f7e01bc0948fd908a2112c7ea8fd10312242422940af817202bc7e5802906723f62072c0d11dc902be07c8fbf01ca00bc7ec813b259602bc228844b1faa3f444b482f7063d02be09d92cb1fb20cf407c8fbf05b63f0c07e80fb005e37b405785610b0222d47e78fd7097a0c7c0c3812901ca00c417b88f7029610e426a93c91fa112f61028ee487934f241f784f709d504ee7ec833d01f23efc0c382db1f86016c03780fd01f604a4018867f07923f5409d8435097a3f3a09dc03101f603f47ec80f91f7e061c037812905b63f0c02d833d0cfe00a4011803708620f247ea86e9005e3f4c09d8fc71dca08042ee856122d20c7a1e4cded086e10f47e785810afe25ca19ec023005200dc06380d5018a11147e9431f84523f1216dc905005e07ca094cfd907920394017831f088a113c228844b1fa63f3c7ea8fd10d3e07dc158890905b63ef40949235136d0b6e01783c90d3e07dc6f680fd05b60b5c7e5948706791a7e18f856108963f442288fd5089e3f3c1e480e5005e00dc1148fc504e63f2c195869f05620c7618e8fbc863f0f240118029005e00dc06282291f8a09cc7e581f5063e267a2bec57d27d90f267e1827124363f121e3c03726190e660c788e5058e3f2a19ec2731f8906660c08fca82f7135428b40379dca05ec01b8fd303323f3c06183b9077a3f347eb83c7056715cc7ec417b806e3f4c0bd84371faa06642578fce82f705ec772400984ea00220bdc17b00de3efc0c881ee82f700dc7e980d5067a))) (q (ReplayFast.packedGroup 6 0xc1c33790d5288535be29d85b084a30c1c18184850cde19e42af855704a236ec305853b05ea23dc6fe88390bb132f686a949b023132ce52381af14bd32260e8907e986b3f841564c33861a1f9a616c4bf079a0f142ab4c278966088c6e74c1f8272389a5efd0b717bd1b8637084ee877f16841df4c1588c611746ac4c138b964e3a2b5c62d0ad515fe281857e8fff0ec43ff460787d2181a604c5c30b7108fe2e3823e97fb01c4a5548df805e237a21ac0e1136106de27e81b6836710d40d9444d8c7211321bbc50106ed20d695e883497db00e49354bcb8c72408a5bac43f1ccd2d6627a8dd496ab06449474a1b8c1218442eb81410b1926ee871941681630eac0584283890a0a0a3f4c30328e9114622887e88df3188c37c47e18c3e1f822fbc5c30bed252e310925691bf006ca0848c58cde50f2460c5cb274521be33288de8f2b14f4972474d85464b12383c61f0c463082375c04f24bd0cd619a833b0cf91a4630689ba8a73436c8d5446b89fa173c23581eb86fe10920aac155184e07ac0d78bec87cf14e434841eb8e0e07ac6198b7503d630cc30f8e77186a4ca43e483e721722d521f3c1eb18661e546448a1b060a1c1c61a93290f921dbc3bd86eb183e1214437940d07d21414275894b118223142e98099290a0f9c0ee82688dd7189c2828155184e143438d8bfd182638120f5c4cb16b21a2c6448a1b0e0e14141828155184e2ff42628c150dd60db42e7867d06ae199461685d7186a307c316850d03d63b82375c155184e118c3458505060a2f2c3a683c1014204dc37585c11cee39525e5c76f1e7a307c2e790528e0f30246598c33186a1c1c2848bcb03d51c1e61a8e77181232cc6198155184e1c1c60f850d09962ff49cd84c518291c1e6048cb31866055461385c91912286ca0683d9099613145fe8c150c420dbc3834cb38b92187c9b64bcb8c5a18bc6168a0117952d665ac9282991305540d28c2697b707d493b853f0ab12d3e1e6835895c7143436547f18c66387c93d91508f2b142461a862703d730d40aa8c270f2a30cc0f58593219230b42d587f0958f172499541eb8f2a30cc61a8ac7185a07ac8644ac78f2a30cc31c8ac70b0f14ec9838586958f055461383a10fe31c6c5fe4795986a2b1c61691710fe21e540aa8c270996498c5fe4ac7895e14ec2d4930722bd073e0f881ce82ab05542648c3287cb04f49cf415582aa30d2112ce650c8105565a7861f158e142499490f30f920c245ed830d17da1a340aa8037205a0c1427f8ac7118217042e585c915c62d54604866501320f94112817482ab187c0aa8ae31d15304e23d8ffd09ba2dae08293d496b714ec7164ac796b61a246198c350c4e1a345f68ac7050a40ac3e9873726262f6a5adcc35099230cc3138b5b0b82172c2e48b55181213f426384c117fa30548e187c90ede304c50d8b6b03462fb2609d2170cca307c7fe810511792e0603383c096b730d42648c3316b61a6c2648b8097130c1c04c945904d12b8e2e48ae309fa30224a6c10d12992e065a78c3296eb4c948db81ea96d739dc0aa8ae3292d2d6e22a8b5b181213f42994b698b961ef25adcc351cee172422e8bfd09a23c846194b598b4a2b1a5a7c5a3158d2b8e2e085cb11a22d520aaca1b0cca3bf40aa8bdb027a307a500c5a91fd5278e2e192e293af044c24b49cb93ca166453048b797f62f845df88b7157501fe03f8f7c938342d409a8f8a936713dc2e783e906f210b24d8c44508e915ae29b856a935733fc0898a569353147c437499f95ee2ae4571819913c5258e3d785e692ab49042d8493da9920d92499ce731f0615aa487c599279d242602884a52486047a482c29b055923de02c82e291e313245c448e58c42383a45bc30f213922d6315864290bb18c415c485b8cc60a843df47b38f661e749e646bd96e6132c5b6437180860dc435e80848d931b243f5870b26951c5e31782990c4619743cb922f0e2e04c471b4859a1063822428c62327a521061ea846c9017045c25293188eaf042c0878a4a8ea7042c0878a388e9315d40fc473586fe5272382d2650dd31fac38f877b27ae0bf21aec44906b91b860a88157032a13a2362cf9d07f63e6a35fc8dd21791a7e420810d0216304a213c42f09ee4f242134693887e0fb233fc43b1c79166e0ba804902e5160e10b818085f716e476c82fa8b03155c29e922889331264759415381e6054a2bfc5810afe13ec26281a51b5916062bf84fb0b0206946d545818afe13d428084fb0b020694a0745818afe160428085830986171434e8c008b07130c692458189ea4b6c2c085c30942140427a8d610c3e19dc2c187df0c861e042fc84e1027a32ca2c1c5930b36155c29d8d6e8b0313d496d81a50b8a13ec30f8f1b167515fe27a92db153215fc2618a668aff131454d861f0a0229cc2e28f1b13e915b65808c88836f18240db4541833a156a25ec623243111c6238915b225607f47dd447190163d941059106870f0e1c7d144538a7616ac9c5444f860e05ca226c5410746161a1e8c6271b32189c61186271666168c32387c90e1613046be810f1bdd0f1e0338f8887371cd42f44399821648ba1aec35d27910e5e2fa932286cf00c400f8118863f04340878a16863b0b6c53a810b181d0b6e086810f14290aee5d8845f17350ace1e685791389003600690051fe6) (q (ReplayFast.packedGroup 6 0x2a6c6d681a91a31096e183813903d20c0c128868104b62fbc14d856c84b7096c3a9cc290352287212dc30d0cba188c12d4681999a325c0d48a428adb197431187d9260a15b452a9457148515b632e839889632d141428d18888f0bb43eb442786164cea12fc2231e49096e17688da83d3132418381e904a20c0c12f825b06060c1c12881e904be13142138447098a0c0c64781a9196d111e262825f084e111c6468c991926197413a84cb1915111e262825f084e214432e81a9199d109e5228a390cba2142159ccef06de338212fc4c504be0acc33181a317c62fa45f2827509962f8213ac62106de116c72a81630f59097e262829b0cc6097c10c827484bf097c12bc29b0cc64dfa0f4c251060e0c0c33c84c5099210a40f4825705de217c0e892e085df0acc0d282b583462fa2159ca17035e283213ac9030216097e52581af14ed095e12b8dc9191d095e12b825b9b922f4212bc6210ea646320f4c307098a0c0c12884cb0c6a19ec61384c9113214240f48eb307b2343c12d82570216188c21487d9245e47fc2fd868084af10a413a82570565096e0aa82ef10da0ad212bc29b26fd07a621384c90c6a19ec1838c2704a2132c44c851f08521314242866f0272139407f861d03d2095c1818307023a096c2ec82851e4507a627283070cf619e410f89650a9a07a4258922284b70c1c181867b0cf2096c10f896506da15344cf81e904bd096e181830700fa096c223949d141a292c1b687571ca9111e223851d8c42188c5f244478cce1b640b281a502162fa2213c3070cf613146138657015d0bbe5f88beb10da055215acc2503522862159ca7b10da29e213aca4110da28fa12ec6210c462afa128c2ef09960acc28c8509060e09442e4830304ba0ad413a8427088e33ac0d48a68884f33bc2138cac888f164c2b6926111150ad612e82ef056614642848307056a18f412885c9090a19eca35830319ae1474223487f8b86354a303c619054a4e42223c88b04ea4adc92887c90e16111c646948117c51476337867910523b2c71982a5105d111e21381a91959109e43f8c330d91097e12f8e8704050976183867b05de0ad431e8485060619bc33c889b06fe09742ae8619184e111a12ec2ef06fe19bc33d83070c0e0acc28e86750cf209741ea842691370c0c18382b50566147c17791b70cf6121433786791226226c759840d0aae309c30c863d088f0bd4223489b8c7a226a489c2ef0cf619bc33a867906fe1cd412e842e9137088c07f82f511ed222e51b8a49142229cc538829b0c4e30cc85b8ca9022628da43fcbd518663032177c2b30a32094417784d28d9329cc9308d568adb2f8c5ea8c0d18160c3487944479d9623da177c67b060e309c12884850cf2047422380310a7a181c37082ef10fd111e1838251023a0acc28c850911c219ec61382b50c7a1724242946b060619bc33a8679088e5074a24819d1d9623dc0818657027213942b681d104ba153421685c302aa33c4657907f1ae515b633c855f06da0c1c18185c302aa15b45298c95033233ea2b6c1a3035e2a32223c67b060e309c15982b50c7a121433786790036077437092e1088e186447b93710cae0e24a4e4447860e094408e867b184e19e42ac82ef8cae3c92159c2b50c7a121433d946b060e19bc33c8dcf09d2088c720806306c60acc26588991d9615b497042b385de121433d84e9056a0c1c6e782231c820c0c22382b305ea0b72223c4850cf613a41838dcf044639041b1806328d619bc33c84471d9645442b6c1dd2839111e242867b09d20c1c6e782231c82111c1b1863d060619e41d38c2d05ea517a177c67b1b9e0c0c68b42b584a20c1c18182b51116226c177830b061a28c44098113235215b42648d0e85df0c0c1838251064a19ec61386c909920bbc08e8cbc8d930c0c1838d0f1136222c181830704a20ad433d81af05362c0436485091b9e04e4489872124961c641558131285d2c060d18a2a9137222c181830704a20ad4192889b179e28241868b0103522f1a580ca091786132408e8b0091370c1c128811d11160c0c15a83250cf6309c1858de691170c0c183888b141a226c5f784c9183f06945f4489b8606222c5de8bf1060e094415a862f062a19ec3f392510a121f246e7871f11352c06177810d20c1222e181830704a20ad4242867b183e0c0c183888b18a2288426481a51899222e181830704a20ad461c8de909923464580888a9bd319ec183825106060ad41928c271a1e0c1c1818315023a379e1758cbc98730c1c128811d06060ad4192867b184e14641758d0f062a32f2445c30304a20c1c4458c51053619ec6e78139215e4cea60fcc1f144249846244c1f8c5649446df87c90f8e26ac38f91ff062a1f5c60f87b6856b19ec61382b5193230e43178bd114660a64a3c8c970992069464942b5856a37226eaca0b1ba306a45ec4dc9835e2eee0d18a3c856b0c9426482ef056a2eec61e8c4517bf1d4c8d442b5856a068c50542b5823a0a643a9902520c20ad41878bdf19b1371e2e18cca8d930c2c15086c91c8536ae2e18a989adf170c0aa4cbda0c204c4854427594e233cc0d48d6684e709d4139912c84a3094433d8307098a309c252830305ea3c92258cf3504bd094624283070cf6129c128860b096232f2128c67b09860c1c2628485094e130461382511ade) (ReplayFast.packedGroup 6 0x5bc0bc84f9287d0c5e4c88b54862701c413592f08603038423a42b3a68608420f4c195089249a401893ca833f0d9c722416583a236f2088c5c90fb1032e183819f019604440b281e9035e2a3a0f4c1a30221059608881af03d2067c183811102ca0acc15ac1a315010ace2628bbb03460ad2088c1650196067c0f48307060619ec33c8111192634045278d0d027a131467b84cb28fe044c23d87090e221de436b87750dce334c24a83d900fa0db421682b2822304440f48303060e0af60d28a4c82230c0c18380cb057a06940888a54857b0c0c183816520221ddc389810f26920af2080c157255a46cc080803101860e9c25f42fd832a4ab20b2c165033e0c0c60f81a302cb07a41838165060629340cf81af150105961818307033e032c17e81af02c90bf651e8a17151e131415ac0bb14ed05965198a0d14aa0a6c50690170223131452541098c5645b2065c11102120ad49a487130fa64bf406581af02c90b962618d38843f117c2f6416583d20c0c18380cb02220ad40848165098606945234165a3524d2438493050ef20a6c331922f19ea292c09e83008197044415a829b0212067c0f48307060608ac10f8ce11a02293c49584c3027a33dc23d8317189a4d2438487110ef24c1436b87750dce137417e8165092a10ec0c7831301960b9218bc303033e0ad449680550222042418b8d0b0c520a6c181916d0b3a2bea10fc111056a0a6c08481e9043e0c7c09e83d1216d0c7e0888109033e0c1c52f84c3235229da10fc11102120ad49a48709260a067c1839457063e087c548431f8222042415a93490e124c1414d8427033e01540f48d3113320f4463b916d062e4d3210fc11102120ad49a48709260a0a6ca2b87110dae1de4331819f245e059403e8d410986087c1ff86e71b09087e0888109056a4d2438493050536515c3bc81e9060e130c364867b0cf20dfc2c0821f0b260f6497d916c856b0c7c088819f056a07a465f86610212130c64f85a11b8e137e30f9188863f04440cf82b5021246a465b42b586060c1c15a82bd834a28ca15ac307033e37220ddc5fb211d0446088819f06060ad40d28111860e07a450a819f142e282c18182bc821304240f483070376044418e41bb860e067c0dd8109063e0c0c0d78be4822306ec183819f02120c7c0888303021a0af650682bd143d0c7e18f8c10821319bc33d8303060e07a40cf8105021206ec261902708fa129ca2890e5071613841f084de89c32f1c50481a9177906ee084810503d20c1c181867b0cde06ec2d9847d094e130ca28838b09c2249426f810b14411386085880e89bf11f4a0e88ed1d96067427092ad018606541d393f486030c04287850b09bd16ce18181bb060e1d5a287c5b319f5142e2868cfe87cf18a42ce864086a716ac8a843178b5619bc33c8cd7105214eca0242db8a7604fa15ec50d186506ee0d7819f060e043c02a81110cc6042408283030cf619bc0858a2b14ee208423e84a7071651441c2941d14d63b2c52892a70b8a2a320d3c5c3264504460cf8307060604440d381bb021628f20ddc307060606bc08841a7860e067c6ea410986060c1c0848111033e069c0d78a3c834f0c0c18381090222067c0858dd0822328cc0858bd0821318ac30f81e90606198c15086a705b6069c1d4880724a20a7c2e487c90f8e1dbc38a8317057a0424089811117ce228c5f1847b1e7a46dc42d835307ce2faa0d3c303033e1a9c16d81e9054218ac30f9251053e1f243e3871f0ede1c5415e83170212044c0888be917ce228c5f0813d08f63cf438d933b0602216c1a9850b0a1e0c4c0dd81a725610c5e183830314a50b6e0cf81e906060c1c35386630c56041433d88070b920b6c23e876d0ea50b6e1588cf719ea292c18b82da904b170c67d4317a7f2143418b476d8c5649443e4871f05421db43eb947917e11db609e947917cd1d4e5258e4b14911a9e150830b02621a9a386c5c3292d1c1614293128d8f209453f810b18311a062e4870c805300a408c456d923e15b42e189168adb0084a1c892289c3186488644058b8648ba1e5ccd727210f0e1e583c2862f04f438242db9a122fc467f89ab03410946085810d17ad067e0f48307099213040cf825105b6101418b8a8704be29f40d08a42862f0c5c5ef8a38880b28745058317861a480216dc1a3033d09460cf81a3060e287c2648307098207a41288a7e84b7168499142518a4609445438a3b07a20b6c6df425184a22f7c521425183424a5412f41a19d7e3ff20cfc4c1099207a41838303033e09442608bf10342498467f41a1899234620cfc303060e096c115819f17ce2f945f7810d0809067e12d865d214e15b46838cfd04be325c49c813d08f61b1c707876d0eee067c0d08779260a1b6438984e109ba236c669890508760c5c1ff90c28adb096c313856c8287032c0a1456d821636fc8d48c8e84b729345258a5523f22832128ca5714aa28cc506829b0eae4c2a0f4c30703d209442608fdb06060bd412d425fa97604340858c1684b7047412f42518ada096c0f48303060e21b4445867b090a13ac28481e906060c1c1288681061a226c31187529137197434285fb035e30a41cc8a8e911734340d28a5490db189c30f865d0cf6121412d84eb0a120944167425b8ada096c1288f2c8adb0c1c1818d0e84b70c1c0f4830304b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c4a2e489f8cba49b2441c0f105c50e7e31d858928ba0e7c2ed487b86420312243c4871055018e0318d1a90f309dc4c0486184ee216618485768dd30c54a39850d027a1ba2354c6a90e11213e183884d813214140ba4447827a111a2bbc68d006d07ae28281ea833f067c9b8436586ca15da2c7ccdb08be33821fcc84d0b1e0fec1fc90068b1f4684200900a802f005c2c783f908023bea426d00d23620ff48d1483fa406524241ec217030247a4609482f84ee238a05ac30701691afe0d58172880b0a64202400380061afa2d9c0030b65122e001848a8d4f000c35346eb80061baa1e5c0030795181e00186069017000c405454180061502233c00308cd20ae00193d8902f000c96c4811800639fa400c00310f51f9e00193f6833b000c0ce473f80061cfa3e8c00328350a0e00182828e57000ca1d46cf80065122362c003283918960018e1c8a53000c41f4521800620ba1b0c00306c1031600180c4806b000c01a44838006120a26ec7a30f3511e69bc889e87ff0cc4109827710850fb602f932286773a4c2fc8806847b174c91341eb860e02649f7817707b24b72060c309042902d62e9809904cd018e22f8d2880c3475c8e884d921e1017e32f865d1a9101561c58947094d01160f893e0804f470c2d080259ca22082011c0e12729005e3628ef68007008c26480230996008c470850900aa000c00b90c7004a0ceca0c40258cae008a00bc02311c2142400180b500c250643e88203226e0a42001c02300be000c26289048007008c44180450006132c4a840038046132c00b8e47004a000c011805f03be237405a868b047a13f404e84fb206e22ac00080c1004e13cc1f6804505d207440309027109a2354408894512820a640f186cf07fa413a02fc1eb07fe0744011806300be1324262863511c2142425f8479008a251446a88a7021e462c211cfe1241d07ae01184c9004607ac47043ff8996008a093c3af229d008e093802310c220f42619295109d093e1b690cc83d7142446941278046506205fc68d060a0d2a011c1eb12b6093c05f8023002e049a127c04503d602fc46a91fb0f921c2c12793e325a6409a127c04503d602fc46a84c100aa18ac06080b508ea0ffc4a083851dfe093a1ffc5a323f60f9e3e7833f8d462b1a127c811038e409a05fc1eb049e0114031805f08fa390428480bf06121f9c4af40bf808a07ac31e88f900be093c03184c108fa390403082dd05ce0a5c30c90270a1211f402281eb018202fc4af85210846216498584f503a2075408284a710f245d489b424f808a3edc47c895f204e189c0878dbe83d7131c01180170986047c0f5824f1162015406080bf067e2332127c4c703d6005c01184c3023e015406080bf049e25f44c9833f8a421434294424f821e46a448d81a1134107ae26181eb098e13e4127433b867e0cea0f5c4c303d50cfe030805f067e07f4422433fa2461494890433b9f0e14947c241eb83d6131c127c055049e0694415424f9156093c0d28816849f06948d4880081d3078c2cc80e883d7008c00b81eb024f047c1788126847b005c012892503bd07ae2638023002e047c0f583d5018202d40308017004a11cc45e829107cd07ae0018305002e008c08f84c7278a189402a80c1017e018c030805f03d622f412781d1124a480c2428e410a12176c26e833b05ce0a5c19f88ff047a16741ff423d931a25d4a3b810f08be08f21ffc6470c521f241ff870b1eba0ab219fc8c7119a472445d433b91d2049a127c003060a05e4030805f049e0cec4898f23026204dc450433b9c8e1caa127c00300c2017c127833f06760b72127c67121d609820f5c003060a005c011811f02f24f1405a809f017e018c02f802324061214720824f0b9e07aa489c061122624ac78281fb1e0d24ae0fe82072095249600183031c8e3982489c06120863c0c1009044920b000c174804500c6017c47086250a12132c25f8fb711aa409c24293c31291240e27a8e4e91433c7c0fd8f1c87cf077c1014003920a02d414988a10006017c14282f507ce3c8a44cc59512051f762e887dc8a33146444c4905808a213448284cb10c12436185945523ed2416450863f05e9240e314890291ff23fc4c2896b121a50544de49038b860892084c2990211238e18380990ba609a246ec3070ba247d2450c8a10986017c85248d380c6018402f86911c8122860938023002e047c02284c1210d211e25293fa87cf131481b4003924a000c265893a800723744978003016a018402f884705260f9c73887c90f8e074438591ff1142234c16e83091ce624fa450d275114123762d58003016a018442382931071226e2e185e68007000c49244239e1a164c211489780a24e5a2f1c5e31f6a225c8f047ff8c32183c30a861b0d7216322f1c5e30ffe3e9a445c46308be326a436c2a105362f1a1c8c5cf070a14041c8485b92960aac2ff860522fd116622c85e69097182c2ad48218b92238a407c1f70efb14fc0de85588edb057c0ae80008ea71f4c994438d871a173c8a846cf93ae044c61a46c98cc6172442f46bf8906129a353c77d212116ce332861d0917123424580348b03237435f8fdd0802432a123c2470149143e367884b0ab9142e252811c89c3188c089917289bb16ac296449588960fba213c0b7018611d21ffd0830c810c5e18b816e863f) (ReplayFast.packedGroup 6 0xc3c51f46bf8b360cec31586410f921c2c52b8a1914a5166e35f8a73067618ac32087d30e6e1f1c38a87c90e3e1c2c52b815524ea0cec48686a125a6166a486caaf121a2bba35fca570d7e0552580c3251d351afe539833b0c5619043e987370f921c2c52b92090d7e2c9414293dd1b1d1afe31f833b0c5619043e4870b05e61afa539c33b0c5619043e4870b14ae2bf45398b7d25a60552539ca5715fa0cec31586410f9e1d3c3e4870b02aa482484a927519f604140e88503135a0adc1b6838119e229cc6724adb8c3e2a462e1936e94ff197c30f87bc94fb14ec3e646a18c5649d435081fb267d1afe84a81050a060c1c35f8f2494e7019c22e83c094bf525c55f4a578676069e32f81a694a3197c45a4a4f822e04540ce4a4b856e38b408b8115072a0672524c20122f1291e033940a948b170c4f187c121c6406c2f34a3fa1322a62519c5c30f7928c6231889a928325046154a21875e3e2250fc10d021e283a50cd09902a9237e31192e691ab183c46a41b186064f9a06cc0d9036116762e1859c8c4b120431248338b564d9a24fc5ab106503de24f80f6918b00c446f47e18cda2312240c53d0fc10dde2408376942f188c745480b8936202a1f2c66307c926f632f8ec893571a249ed49a98b863a8a4d0c61f25ad267e2d487f08297170c0a541c78c56071a4c1c0d71305002e0c1800a8363060c0d8469980e61a622cec59d2871217e331885e8b370c2c5b844998b9e1562091c49907de030c091859a929b17f432f93df129a2a621aec0a5247e0d7425f499188524c8a4b6c281262520763d887eb103a17a22cac68f294d11ce27f82d901e652420f5c36d03d50cee2ca85a312da011456d804512da24fc23985a30b2616544c884c315aa0cec55a4999a52a05524c9c3150d0525b623985950b4626444b6414d816e05324c8c5c3167a46dc58c496d8b4625d4736425384a625b24c6c1131c1608624c2c83726cd25f60f9883292eb198c32f8aee9293185c4a4819c92d711ec8014965862a27e249fc65d0cbe321a419c639106511ce49f84728a5b0e14296494b82263f8a49fc94b0b42164c29d913703a224fc993495f85e21b0a4a5c5a1128a017c73685a112951f8e29d869080d701ac3f18f99076e3e924add4271f0a0ed48d5451f88fa13d427484ef11f2147c07f433b8df2074419d836d26d1252e02293b8928b170c2e58b8c927f011483a93b8918f00842c984a5022a150245dc215153922c6331865f16e121fe1838e608fc30de49c2411ba7e6046a3e8c5c910fd1cfe025804f02f11a461c293848a5b140c2c985cf0722527408a894a8a5721bc29f87d0891713fc34692488787122c274439f8b8617246b54045878613042d18044844338ec9fd855a808b011423984c7078501161e184c7073e14ec1e1863f00424c9c11082f50d1a01142e0866b0cee19e42e785d10a5a49c435d9459278a3964025853309c61f9a022c3c30c7e088417a868d073e14ec2c9855700a601149aa81df0e7e0c0c33284f31cc101161cf85930a76155c029863b00420de4362873f008a16ca110d3270a76164c110852b0aad08861cf86c30a7618ec2c9869106b6416c1108e1f05aa3c9239fd3270b422c1458380bb81762b92022c53b0c761df40228e1f143622a2348c02100a61b142c986c30fce1a440f886a68d23231c34840f781ee4fea1cfc59326d24544335853b00421cfc22983750d8a0e7c353473fa64e14ae2e0852a8a5b168434e89e4873f07c41cf452b8b4249fc58843c3878611cc26185a30e7e168c295836d07861f8432f85c30a5914ae2d185930abe17041e187e10cbe14aa2aac0330aa90f2e2e883ca900f1534353473f87861f8432f81d10b861cfa3f0c59516791cfe4038f2d0fc11556018801f24e2174449f452d9e5a2512295cf2d100e18a459f44738b4214aa1e1c3c308e618ec01085930742387c0f883d70a42161c894447388e614b42c9853b226e077401085d128ca11f43f386cf0aae0e141f980a519ae00d4095863b0aaa39041d28df28aab12bc2c344738a7618ec010859308e61aec938852d08fa22ec2aa80530e7e1f9c3be88b0917700842c985570cd619dc45d433386663272239c53b0042164c2ac93690cd614b41bd87cd054611ca296c63f09a511ce29d838b11c10f0e29d863f0b26257c4ad85d112ca46dc1e18473043a14b24b2c5930a7617442ab846d070a134a4adc59312be256c8db8473043a0e84296495f88821114296495b8b2611b42e791510a764e1402981df008a254610e89b0926324c44a5c59328ca00842ab86170c22182c45d4835906a02924a4c1152931251e43985c703ad251640385f90c523a4c6c5494197b20c345f4493f8042164c290819d0aad1f863f085fb0c521c4c1548c3092771b1447649398a1a34ca495c619125524c601085930abe1564497c38b033924b630c892c9257182c495492da77a1562495cbdb05c524962e283dd24e5246e279867c8b3714442248498829b0c1427c814d0b36027ca484913890a26a2482d24d0149126623f84f5093123fe7be820b223d23e6332847f0c3920d60ac883491c3120c3f348d58c360b5425f48d38196099a466c2dd05be12dc6e244778c4e143423b48c78c2e12eca2e48bb8dd6129a458ca1b008922ae6de89312625229e2e494249143)) (q (ReplayFast.packedGroup 6 0xda6260833b0c8e1f243e783690d4626045078ad311be2b72507c33b0982191c3e483690f9e1a8c4c0870b1c3a499c0e389f093032b1c55e469d867613040138381141e18ac32087c90d3a29cc31f898103f221e2539c5ab26d1283e5cc861f0c8e1f245078a731c8a2d9446f8b5e94e72d1c5398154941f2a7c5398adc930309dc31586410f9e1a8c3e48b990e9e38f472285ed08be071c4ff487985e239c23a7c61f0e9e39145d788df172d1d3e60392e702a91a76385862b1732187c71990950c860414330865f1c6d0da65618e27162d071646f8c7e81cb18fc43c40278d3a17442cd83030c7e487c1c58c99038a0db4260846d004e0cec32387cf0e9e03941b48c6718a62c2c2e18c6886d3039419d86470f9e1d3c34e85d10b360c0c31f921f071632640e2836d098211b41b48027141e2c0c4c08b0b88c60f0458582070402440a581cb030b863482581c33b0c8e1f2438592750f9e1d3c31f85d1243e0db423684630782028410381fd2286391c89a4a0f8c560394260829f1ac9039619d86470f921d7434e85d10b360c0c01384c101ca283c2e483ed0c8e1f3c35187c90eba18fc22d8e4304ee17b2507c63f18b211745074a478c8e1f3c3a78a4681cb17241b480e51303017c92740e58c7e1a741b485d1243e0cec32387c90b921f3c3a7870b06da009c315927508ba03944c04369804e166c34e830309820da45e08bc7177e47f422d87c90eba174419d863f141f172458582771c850da619d862b0c821f3c3a784c1004e1a742e8863f243e0db45818a0f06d22e02581c1a5160521e643c8e4384d2098403e81c508164eb41014b03867618ac32084c1180e1f3c351833b140a0cfe44d8154804f009c721833b0c8e2c0c3e7833f15a52c0e19d862b0c821f3c35180271c86393c13b8b191ca23dcc5814e51867618ac32087cf0d46087a727c62b004e0a64260869d0ba2166c181826900fa2c64727947913cd393e19d862b0c821f243ae870b0f96187c84a88df07da50940828cef1c6e0db42054e4389820cec56c8b170c5619043e48e2791be2cda013cabb156a2af431580268d3b0cec2608b991c4e390c236869c9c4f390c71385cb1c89392e3158e8d25a5391e2508dd6940b117499c8bf88d3b1a741f684630c7e4c8c1788ea88d3b130434e8a049c8b075437c4e43867638f68b18e249c6f240c5974e27867613047134e339cee38ca713c63f05e22a947134e33953a3bcc55e4e2788da4c8c1f68cef1d513036600845d1819389673b932282470d9c0914e1d8b861724707c15514de42646344e058c3e1e5ca1c865f1ae537f63318a3a8b731f442dc8def98e6361c9e68b248ab716c42ad4ded8d1a0faa6f5c5c325e5139e6fb84e701a937a60e481f49bcf01e403a80b31ee937561bc8a3e9ba333246e4c6e51995094e02582529b8f0a8475e4da78c3e3b5a69bc1050005137672484dd121d1b963729291121d000e5778002954b172c2e48aa49a27172c9d0436988c6117453540e3a0ae428204dd2290092038c04d842501720da20c6c03b031921a6a1c86430c52344c0d78da68ed71dac3ec44779a9e11dc6a648539a8e348c1ee8d369047208c7fe45818102090200bc853002e04cc2c0413190d204c478b4dc59f2a04dc839442da47210b26dfc6651da916ce00f803300f616cc1f842cf8cba0b3a64cd4c504c1204e40993f9061a0c3c61e491b9126085c48f4913a3e232621f5c6651235066e6ec9303033612fa141c91307d60a0a6c5cc830c8112ee25d82e2928701ec03a83f9128510be33686650cd60294a50842e86034efc180417f8c72119c2c8417d82fa05fc232928b0df52d66257924d16b134c690e803107e5342e2eb84708b9b02042e64cf589b23eba434c137026a40c21d5c86907560ebc1dc91c490d347047c683b3237d121e89c84870069214e429886920ed03161d280c499df118c22e8b1699d73e8409a90c0997b110423a4c999a46117c69f413182623cca1d5cf8f07563e4a1f5c3eb018930d664c8f568fef3ca461a87f6993b14ec765866b0aad1fde3fb8f2a8b1713ec4684445888a162a64cd13f0766450a2f1d0ff1fea08cc8964127824e178a643c45d06de0204809442f885e0fc2626c4270655178e7af8f5907563d6a093c12707720ecc8a64127824e454a035c06b0bc530d61dc83af218930c66188c35077a0edc7bf4c359f120ee48d3495b92b6313229cc539186a43b47c24c4f870a11b2360c5cf0d8131367c491b9076646b2621cb1b07ba2cc261cc21713791fd62d487f4986b43441d58f7e986746bc8a48563237930c68dc8f850776468a616c34b068a4e9419547b38f662b1a60fc66509f2398260cc19d12752fae1c58117120525261ca83851291000e15b8395070a14042e794512452012c00194c1013602e406f93c9248d2f7e2e48c6897af515c0ae934895af075456b4bd5940e044c5d14bd180f201d47674bbda7be190a5ddc2b7070a53040ee800283d73ff479e810503d52cfe03c807504cd25f62d5897c967b18fc2d84aef870a240a539c65f252d295e32f85c30c8528fe2e7914b293928662e19438921b50e463a46bf8cbe170c45a459b94ae166c6278c4306762b7432387d30e6e1c1464346a191de05522cdc59b14ae1afc19d862b0c821f1c38a87c90e16055484c89f10d42) (q (ReplayFast.packedGroup 6 0x113c6b98d6914623492227c5c31aca348438e8d5c872f0cf4043833b0b92343c32e8868867b13040a642df8c2215720a6c33b05be05320a3c63d09e6309c0a342df8fa235bc1cf821f0c52172414f8a6e810f021c26182248517185c5279498844b0cec24e414d872e4c8ca1c894c81cb0e2c1bd8c18810f0a2c18282df004e0cec31f844f0a06021c2e8921f07160dec0a6943701ca01d412486c5067a04ac11284d714f908962d883491bae089219ec7d7006a44dc0e785b081cb174413380e50b62476a0a6c5d1243e0dec1c58665118a3ec423f87d70fce1462043c63f0516113c16f8027029a0cf406e8e85013e045c043433da74a140c182949102f20454901414d9d3e2fac295837b243e261c74f814d0a5611fc1bd88c517d606742818b5906d6156c31d921f0ce2199494f8305067a52442728345046e12fa295cbeb0d8a14aa19ec8c517d6067423f86650a06375ca48854b0ab618ec0e787e7067a2d642dc84e506d5135e05283370d85127621486e4889f18fc14584df0ba2487c92184d30ba20c1427f848b1bda1f8405680a5254a4f12145c2df004e113c29d84df051604fc26b871501cb1744181826700f214ec09f863b21aa0dec36287e9268e23e4a1b81591d021274072471589be1744181844f0a7604fc16f828b09ae1a7413346e5a6461f4494a8d6e889f0b7c31f84df0ba20c0c145921f0b62135c8ed826685bf009c16f853b0c761b9418284df0ba20984134813f2146024c34e837b268e1b1447c92c9089e11b42b088ed0d2e1cb40768787154201cc0be84331349113e281858b04522424a19844e8dcb009c16f853b09be1744181826104d204fc85184d7009a02e434e837b26221b1410e87cd2552029234ed3550451048e0918902895312a429941cf8546073a2dcc487006a186c1d184be8a9719ac1bd838b0a9624ea16fc63f09be174418182df04c114662d8913689bf0cec23bcb99132111ce2ac86110cf90da6a1b80a4866b16c490f804d28c50b7e2d88cd7045108964958558838f13fc239883e834f04ac0a3c4f30a31039619a8dd705bd009e01383eb127e0712031c5c30d39009e21480270c560cec58c8642804f1e94013859b060a018c0e3862b067619043e487c70eba47fc38a84770ba250dc44c92db0fba051c2488381034e039481d92db0c56170c3a78d7306d235720d3c027038e069c19d84770c5608942e8859b060a18fc130934710f11246281813f149e26b2072c5c908be0392112c277044a35a43c98cac844b172411244779732392c4589070834f1304031c4df00c604fc29d8535067618ac32087cf0f3e1f243d187a50ba2009c18392db034e1f442dc821324ba08920d3c33b0c5619043e4861f038e0a6426f8063027e14d43df853b0f4a11ec0d38d5d0dca356a031c36d0f4a009c2cd84df0ba2071ca1b833b0c5619043e387151132122c96d806322a2335c2eb81f708ee1f44112912b03f6456a23bc62b0c821f3c3cf87c90ede3cf40d38d5b121e35720d3c62b2175018e19d86410f921d742e88027060e12443e888ef06a6018c68d8d571a9e118c23b406381ca069c03148ef8c7e0f4c2d8449186da0cec32087c90f461dbc2e88027060e124479e860111de35746b089e329623022477d2db217522660528309267e1b0c98b93590d2d1f5e2e8853f033a024c3f447a5838e0cec01384df09f210a431586410f921c7c8178105089e04e43d287d720760a7c2e48d728f4b10a43a7d03b053e1a762e48cae89bf071c315907b038e2e64458924e88071a34182863f05e230b21f6c5c30cbe40ea1b4c31528e5087e08988bf232e19020e2c33b2645009e013833b043e0da40e2893f07d6166c19d840309be2ad45e081550676137c1f68b47291a2f3a1f6c3030ba237b45e2847b07ba0fb43d28bc887db174429d8353027e0fb45df44df8226137a201c93f07d60cec30f8a2f141228944ef840313f21ef432181d52541100e2cd83030ba237b4514847b07ba100c3d28a2c8807174429d8353027e288c1f6c36d2642100a1b4c21f07d6009c19d836912190fae2e18bde86d30da419d92611c490da610f833b145e2894515845f0c8e1f3c351889a843f009c19d861f0c5619043e5821f0fa24f7c3de421f867618ac32087c90e16071c477824f038e0cec31586410f921c2c47787cb0c3e087c96089f0843f071c19d862b0c821f2438588ef0b36087c34687cb0532187c9748369140e0c0c2e883eb284a2a121b4c33b14a1087e19d862b004e087c3e88bbc843f0cec31586410f921c2c0e388ef043e093e2e185c914dd087e0e3833b0c5619043e4870b11de1f3c351879f0532087c4f38a6b14de4ba448789ff14da17441a9921314b1087e0e3833b0c5619043e4870b11de087c14f89f0843f071c19d862b0c821f243b7824f067618ac32087c90e1623bc3e5821f0a7629cc09f83ed0e9e0dbc523421f94fe2a34549845f238d071e0aa85c3067618ac73b8642838b318c2e4890c834f11740724027804e0e0453984c1067618fc34e813f0c2e184430589c306d221e413b86470f921f3c38586a3038e22640e281a718d2387410f41c5838a319a44ccbc9113205520e3c6470f9e1a8c3e4870b1302283c54f85c30dca087c0e38a6c953f383c545c5c9043d283e0e38a8b0dca2a324c0c1a702a9) (ReplayFast.packedGroup 6 0x2d54a1f80b7032a20dc21681ef036e092c30a8b811546010c17343d581aa1244183809907aa26821ccc39901ab01ec05980bd204203521ccc481060e24ec45e80f31099035606a93ef06fe11d20a1c14319a108ee1ee87ee846b0c1c118c6230cc617240888667260a2eea0b2c8bd020a4d24384870b260a1cc41ff8728828736c461783991a220c341188277046a36f475c87db0e261c2c925821302721cc40b28da515de35b40a18843047508d611883991a22050c11a823b85022eca11ac3991a220c3411a872904624c140e882770c46198c47181111ad908d60e8823104ee084c1168bb302860c1c2e8826084630e64688830d06621cdc31183991a220c34331833111561cc40e8871f0e52084c3338235176608c405a814282cb0e6468886230cc64c4c0d48a950cce059475c823b17660c1c5ef82318b9235b20b2c5c1073234449898277042608c45d9830717be09840b28d6d0cc630bc31187130cce17146d74aef985e188c2e4942515dd2f7e9898277109a238c09c8c8890b7188442d4bbb8e26156a577cfdb1b35271e2808bba87330e6466848058b8618bc2869244873330bc6d886230cc60e646408daf0b8618bca5a47ad900a51ca07ec62f01f91bce91785c11b7d0e666688663185e188c1cc934924961ef42e18dae873336c408294b91b12050c281847d094e0e646d286f31b3630bc311850d0f5a0e146b647ad99a2198c22446f38732369408294b91b12334461786230cc6240c1b686f31ada271c03e84c31a86116c2e487ac938f0414a5c8d890286140c1828177029e240c33289c701c91bce08294b915de36221ccd4b9098236220a1ca95185e334414d8daf0cc6170c1cc40a78c46197c4de8603245d010e27f8509058a0b2c34683050aee516c07082f9295a08ac730839f014a4a040be822927264e9c053841107ee1e34379804302852f262ae866b0c392f162e185c91a411ace1a883fd0cfe1acc04241038c2e18640814bc1803a376a4a3c25f0d8e251c02292e28e7f1cfc0ef4bbda74a0d1a5cbc29b05422ad25c0c66501de4ccc998821d263a02925bec1f3143603ba5b5c63f1baa009a5afc4ff28b12d662e593ae968f199c94d86428fdb074451f47b78c66386215cc62f05721fb43db420f8b3209fc0f1820f25a50bee18a82fa961709fc11f40fd81fa0c5471744998932009a32dc5c306764b8a11fc1d5047e196ca164b038e261c9c5eb4af3980236f46534add9a96339c1868ca4959f51845f04acd83ba076c01a4aaf85d618dc17a457d8cba1b1c7054575859a15f42ba82c10ffd2a7e33892e082d716a489b416982d605a446a4a7f80a60134a3a4a6f850a22aa536c6230cc6170c3f78e8b0fb21fac982868709b2515a535c5a5220929663468a2c94a3188c8b94a4f921e52cc84a40cd819a0c4a523d3f31c7528c65678af2945b173c9034a2b996606940d18ce0944b015c02e8f8091070d9c08c86c5110505360a68a0f870a5272503c2b7029927fe3398e90887b44fc21e914493a301143e0491b923627421f1c5f907c527e66fb8842935b1e4c3de49a586120292497c92f0a4126864928984930f0c1c2e980990a0a4c523b6c76d1d4241024c2c5d128e9250e30b86110a7a0cd249dccd7006a077431249338b5e3faa19ac63d0d8a0cd401a492f83ea1c52495c5d103ba0e2c90f49258ba214fc0ed855c8907185c86a8482921b143492d8ffc91df199427b823c8e2b18f438a48db8c5a24ca248c385092123561529100918f165c41048b18b962d5a44cc537137904f60898e110279225e2e589a090d311fc4344879870a28fa434c66525664b7a119c23322b9202e2e58599101520fe2e5880b9d324eba3ebc6210c462fd23dfc92f05151ebe2a3828a8f4b170c2e58b7c8d4f155c2ac80530d4d143e28285cf262910ae2e7842b0a1e19b49f9475d8c421d723c9c5cb0b862aba3aec62318051d3e1bc83890d891cb654b81131b19136e77f80d506da0f6426d442d885a11b211bc4ad046d1c56152946686ef0d9c1bb46e58ce219e41a5469d8a06045c44b949886430c1419083448d1f1ebc60946078cba3d322bcc63d08ce07c42dc426580f201d413243d581320c1c28288bd02ea03cc9fd43d387a60f5477f455ba6922dac46d4479832a11e209ec13d1d6d152e3308dfc850719743de402d805a0a0a0e7c543039d14ae32f89248893172498444478cc6111a0cfc449033d146608a880a89cb170c76044df8b56261224ec117118d11662e18458863b056c18e44778546181a227c29905362b321e1d27d068d0a4e03b807b09d9021e1828dbe804f18fc0138087029a137c149853b21aa04fc1bd8de70d8a504c53e4293829a14ec26f813f0ba20d4c04380cb26aa51d4026869d193209840468292873f0c1c60f43978a72250a14fc57911a9089639583c2829b053414f84df060e08941c08e0309210cd609588f6853f0cd40a680870c7e1a3c14f84df0a06174418385b108e50a7e31f8335010e0cec0a6868f08ee0c1c60f86470f921dbc96d85d126460e7c314829f06da487a14fc7d11e7a0a7c2e48d5c866b13042638334867b189c3214335829a0cec31f84770ba2487c2e8830709fe490c9fd833502f105360a684c3067a021c19d814d072e18fc34786470f92381432387cf0d4617045cc80cb294e)))) (q (q (ReplayFast.packedGroup 6 0x60c09b904d108a03c40688057000a397c0248033032e064486e84b7002202746dd8e2d0235004621e913f00de44ec024807502b6003c0e58035069a00441c992ed25e209bc8988249044d00461d48c3510fa106c9bc400fa27e01bc89682731c1a25747118011001e4bb495d87e5072608ac61a8dcb10f900ce024807506c22114078835905a60a8c0c484b72276047c1a6913f087a129443e839325da2574114912c800b02cc05b80050c1e00cc7fa8f57007e056c09b8359209a0124441403f800a00cc7fa8f5701ba44c4034914306c2451421b8183007e1b745fe912d0396211407d8137209a0124113808d023100fe0198ff5108a03748988361228a01a48a18005016e0364197913b05a60d62019c361228a01a48a18525086e0334063809108d21d9c35a8033010a00e47ab4033807e413401980b702b6057c032409180d2450c20080ff227900fe034914306c245142928437019a031c01f8163012244f407f8739010903fe0198069228602e41fb83fb0da64502019c4d5006603fc86e812102be3fd2090c361000a135407f851121ba00cc0ad815d209a03d409040ff8066056c00280b701fd02462008739019d00ce1b0914500d2450c29280911fea3d5c42284b7006644fa048c06922860d848a28437000a02dc06e91310a4a060c422809122760cbc06c86db0f0a145a048c0fb05a604ba032c15321b900161b0806922864514292800480bb0f3425a84ab06c900168a281cd227e00147fa8f570067060c0349143086e033406380b900661da43c4846907ee0fec2009141227a05ec369403380d2450c9768845026e413407881b30017211c89e4005839a44fc8a28005228a45041aa818301ba44c402e8069228610dc06680c7001644b403283128017450406e80692286002c1268f571ce2063487f400b86aa01a48a18437019a3fe2002c069228610dc06680c7000a1aac35892b90e5e002c234834d07ee12548a4400581ba44c40349143086e033406380b9000a11a42f283f7228e4524488849512b215c42d9400b819a01a48a184370725001602e8069228610dc06687690eca4bb400287450015001606e9131017209ac896800507de00cc114400581ba44c4135912d1eae01a48a18091082a1d6489e8e710009033606681cd896e2112066cc3500d33d5c02b80df1fea00e403680e1226202dc0598e5f108a04dc1ac904d01e212dc25984ad097244fc21e914503060e6403486ab0d5e4ae44c180cd02da0e4c89d912d227a0d3411b81cd00a200d21cccf57108a04dc8268391896e03c41bcc84710f901a602b80e1018e02cc0348e710dd60d3413c92b486c312cc42243599eae211409b86ff209909a63be81f284971cc4a2641ff8c620c3c97541d98bae46f20bbc17704261e2a0b0c30b02c905064928cd70b5e4d52099c1d1105d040e2e786370cca0d5c29d874f26e503e60568a2d0ba203540828391090222bc49d803b01f214ec081814109a6500c3f841038c72500c93d858881f304141c880d50ba202b433e84f7145a040c24088af12761a7c0ff81d90aae03e420e806b12e63eec8ec83b923d9040e50f8a5b02162fd207cc5d70d3e07fc80c8fbb23b2040c07c81328207041408190fb096612dc0b091ef23c60ebc52e41d981aa04141c8869f03fe02b424088af127600ec2a681d90bae122430e80fb1f7604ce09990d683ff16642cb8a1f033107660568105072228b431a84d28077174466b80ad01aa4544a4e8a0f00761a7c0eb865f019619f40fa842104ce084c2eb85c3030211c43d0825d0f8506664f4810b157d00eea4e85d119ae02b401d83030cfa10843f4403b8ba202b489b9151293a0354507811d06da182c30b81ff056206642e8915119ae412478b824b20923c5c01d822b03ea41540da81d90dbe4afc3a5822920b1092e0fe8bdb20a9066612585a50b32272c6958ca103322fea125c25d12ea092c1ac82691646165c582435993ca165c4f742698332125c870815484972b942cb8aec83ff04744e182eb0b3607fc32c8af115922d0459389f3172e170c4c641ef8b8626f20dbc30d14d906263628740815b184406a85d1015a120489b855703120f6c20d8697154217941a441898cca20d49e4813f889603ba056c13f015a076c11440ad827e035477e8e350cde199430a86110c12184c2e88bc906fe0de4a0380ad04d205642f980ee815b4d1c3c3805b00f219941fb80ad0122106c12480a501da2a8434b843301b609b4077835906c21f1455183550cfe06246dc413f8c22437c337866501aa174409f8267139230fc0568158827f174409f866d0aa610940cad3b101dd04fe41b80ee81ab0c1c04c8043117a213407980d504360e7c287943f2866030c217822913f1035645e8307109a03cc03b80430132035409f8669117a0c1c42680f300ee02640ca8acd06f226cc9f78961239a38a20cac8bd060e2134079804311c606dc4718307109a04fc334804309ce521a09fc669117a0c1c42680f300ee1834307860b21be0654312813f0c920dfc41585b0836f19149014195832a22f4183884d01e601dc04c8acd06f226cc9f791cd2405065645e8307109a03cc03b80430132035605a8843159a19144d9920280870f541cc85531dfe4fbc21f81db01aa141404c83070ba222f442680f3159a26cc1b183d32406) (ReplayFast.packedGroup 6 0x2dba0bbc4c5199a327c57585a7188218ac32087c90e16061c664853b02ee05720c3c4c5030d06267b786571ef1061e5758ccd1b9231020c0cc410ac206046e88ccc830331042628065021e293c665417b821e108c866417783a249d45ec416d96ae043c5d241639a42326c5c18b0b17e5057e3ab8a0c82bb38b401341538fce0baa0a8c2850ff504ee38681548243044c42d411b85e20afc9b040ff809e3772078d26f01b351042ac40d18c5a4baa067c0bd0bbd03365248f7c819307f4893402d903217c401640c78d220e141ca828a816f04340858bc2816b170c34d40b183c6001204ec8691c59024623d81ea80f31414183809902ee02d2032cc1100ca2e84590862300ae33dc65b866300f20a140d1921914ee17240b28d4e80f332dc02b8cf7061a3612034c7b512ad015e311806900ae3fac49985931a52361403c8d4f0b921174303407980d201945d0805705d224cc6948b2101aa29dc08e806702163c22034cc1100ca2e846378b2100d250d402b84cb1a52019c048814103ee01e2048cb2118de01945d08d8100d235fc06a8a770216293a03ccd4f1a5211b422e8f5e80d301a402b8065174201e42e8808d86ae4b844cf80531be101e659080691a52169403c80570c6601945d085d306ae4b842d480570d1601945d080ad1a520c0c590806701f2003e0078f16810b0d5c041c3c5133d01e66378b2119ee0a1403c8c1100ca2e842e880570c9a0a640e8833125c21ccc6bf94350e32217203cc30f1b0901a626580579b060cec6c085c300ad01966c08cb718222c2c59040598c4604ea02bd4391b0900fe2e185cb175d00e63d88b58805b171c10b82a105f5004e016849f0046132c38a86c3000a00fc01c8013008a15540a1856300d2019456480572012016401a804f098600040878b2680cb004c01680050996127c02281430ac608140324069805a1c54011803f00261554566875880af00b424f8013008a132c00281430ac6015c032cf811f160e742ee4057805a001424f82b10752015c2eb916680b318f40e084bb2459004e01c802d000a0ac41d48f8900b2004c807805722c900e6361802d004600fc38a863d009606741e592710d8a5084171401380b23e24016849f004600fc00282b1075206fc126892f201e469c01c8bed26823b1435586ad230246d495f873d04da07b40f3801306e60fdc92689591865016602c86c3004601940e181c12841019601f802d0e2a127c011806503ba250c1e54065805a01640028f89040220e401184cb03be0a3c025804f098641b44a38305062d016601680051f120804011803f0e2a18f4265885505c60f2c151847703be19dc33c804f0e7e130c4a3906c80af37945f6403f805a127c01080bd0bba46f2016c023075206f40168561074225f41588a25007e01dc03c807500f600848078f8922ca46d48d690e901924fc421c874725da48cc3aa90b305ae466c0c3895c807f00b429d8023037a25f436194030742148426f83d6805b49dc011c735004e132c01184c3164e18845a0802d028614dc02b8ab128ee30e4578402d89961cd4013802316822c6c01f863914e6114c1a9853b093e0dd4335802d090a2cc45a29301098e2ce2011c02314e61cd42658027007e18e4229853b093e20cc1ba83530cd600b424480570742161c2ed9331277e12b42bc832b00b2223417988ff233501661788270805b1f9c35c40238046199424285d708e207e431e80588047008c2eb806480471cd401384cb263e050c02b803f274a4efc2ee847101de07e45ed80230c7a19c433b8059098612a43ae85990059019603280691f76081c8954069841a08247a84065a3223dec105911c80af132c39a8027007e335c0658e39226e17441b683830702148429a853b028607d402b807d00ca32644628d0b28ee2d0458d8c431cba16da032c07d28ee084c124820316822c6c0c087a90ec6102420583d91886117c0a48b3880af174466b80cb226e14ec0fa80270a6a51dc13382131a162c9c31089bd168100fe03c8075001a00f62e888d2801b008403a80791d3e0034449403385221b92016cb990f861e847a682bb107e2d046218e488023093c508885f146d003e2a68a46801703c442340059eae211425b8361228a04dc826884501e2034489f802d21ba0014005811d091e1294288913d10fa00f41a7811906ce01247fa815f0d660dc4200914107ee1a4c8a1400b832e056c8a2818301e20344423887d227a44ec86e843d227e015c72f84ad097200cc7fa9487001d00160168361001604dc826884501e2397ca1080051fea01d4024819c800b437421e913f228a03440af803901e200144238391227a05b4359874300224502016c361087a04dc826884501e203440c8894f1fea00b40ad8150805b44fc0788039005a45044238391227a26dc1fe837c805b06440788005108e0e4489e816d0e86004635a80cf102e450a005c361026e413442280f1000a397c30d860f00223fd401f82d30546211c89e8391096e44fc21e800b21ba01dc5aa822303225034016881704521bac8a185e30161002e8a2818301a2057c005403f80223fd41b09145030604dc826884501e203446ec81ab096e437489f843d02be0de4005c00b006744ec01c806d00ae00140b6874325da1ad4978808304de08ac1489130802318643078361228a)) (q (ReplayFast.packedGroup 6 0x283c5ad84c30b6109a680a909484cf1d24134425b8a7637a2127c30727cd09362a188a082d714ec0b54185830a524a124c395138d08f631c85b8844b170c40e42238b321eca080c2fd0201083614982248417170c4b142078b524da20c0c5cb04b502ee0c08af501762c441868ae483032aec10381cd00be1a2c18284c515ca2c1414d9017021e1bcc58340bb839a082c55d8207021e02ec58384f9030214245888ae5269222fc35440bb81762aea0c0cabb1b9e0604572420b898a2c12103c1cd099227940d28b08840317140f6c61f168d0736587833b161e2c4499487cb0c3e017c5198b0c837f172c2e48b8f01aa348a0d9c5cb1721020e63080830b2606cc62981cd18be009c99487c90e1606fa0e6c5c90b26188c2648c5908be181a0d9c59315a2188c0d98a23039a07f45ae81ed188e0a1462e85c30f6a3ba20fec62300be20fa0f6c68b03d907360d98a230b26317c2d893290a761f243e5870b0ede07340e88a3f02ba0db49298c54839b288c46b862300be0abc082811318aa271c5b48b5c83670734568408398c22b440418c5f05e2189c2d1902b0f921c2c0d98027037f07446de8c3a836706cc06a80c716ba31540ea92ae8367288c085906d055e04740e887e30299020e568805f010606cc0df81cd1446042c0f681eb16b907b60568303145a069462c41eb8c462da40ea9154839b03545ae8c3b161631720dfcad103660bac3db8c5b0b320762041c08303671a2c3448c47035e3162041cc530b92017c0418a23021648bc14d8c3a8107314c568808316ba07542e4885f1875020e3118cd7073e2df462b87dd114e4e2462a404382aa010c0e18083140206fc6144083805a010c2e1865f03860c0c6128ac30b32020c614868b05d230ac2eb862d1d5e03e63cb881c8107309456185990c5206ca021cac3008630a45e3862b07d9010e01685d1098a010c56180f906ae020c04640f9984a0734262802d0086050407c8bc6839b131401680430282301c5e385a90b5e30940fb8a0508da2b0c0f185d722b1010e26280650c42070c5e3865f005a23bc60d8ac308f6010c2c985a9184a14dc3188dc7001d010e0168ac30ba22f1c66b804306ae309407cc1f703c6166407c4043805a335c0e683d9098a070c5618bc706fe2fe42d28043184a07dc0f180f98bae456a021c68b015a08f4210841706fe010c18186330a7610ac07c81bc839b070c345802d158602b411e8043098a2f1c18181cd09ba0dfc20b8413084230945fc86330a7616a42d2842b01f242120e6c02d0ba22f1c1ab8c2509ba2b0a0e1cbe902aa30ac56182850cb630a426581c3184a05545f48ac3050a30ac32d8c290b5207346038bf9140a11b42d2918f23da3b4c2ed41e78bde4baa0e6c1cd158502463b7877b012107360e681c3184a16948db8bf8839b05542e18be9039a25041cd41cda7fe2fa20e1c1c30b322b0a0e1c561038630a447d87c723fe30ac0e68be8838730ac5f481c3039b4fac00741c38fd613140328c2b0cba04ea01cc631039900b601c81c31852079c5f48b5302aa003c5008bc710da00b4615403996a62b0c0aa8c250b32003c2c187a30071079e5a98ac302aa079c6128599107a003a0f3cac3038630a40f385a509962fe20f3c15516a62b0c0e18c290b520cb4147827f0cbe3a5441f41cd861e1a3a0e5c59f00ce3d8a0e1cb5302aa171c7968c2a837f35bc0228c2b265206fc3e441b3801e19043e48d6f036506fe00781b38c3e3a2a0c3c6230b961f7a0c0c139117105de09882c71b89028e1598dbc804b09fc0ea82b325d1003e0128ccd0996003a012c0250986003a012c065252a2f62007c02500ca327c051800f199a16845ec821f147a1be42e485cb195a03545b7400f814600940328c9f02ee2bac0078b6f04fe019c10886ed0e164df45ec400f95d605dc0128065193e17440c086330b524b841ab8bd900ce043c1a4800e8303061c6498bd906061a2c6648aeb02ee028c0128065193e019c08781810c6e0ba47f581b304ee0d0c4438f491e12152452341b3804a01945ec810f193e019c05182111e121bc408e87bb01aa2084656418795d605dc0518c9f050a019c10886f10f76068c51e80d5195a1724535417782ee327a051cc9f014605de2d28aea81472f640518aeb004a01943108c9f03aa2dbc06a8cad08ba17243038cce81472f640518a3d03a205dc66681b3030d028e0128065147a044c64f85d10b9e06fc5b78cad2906028c2368c86837f28f40128065193e17442e78b6f195a11b4040836f08ba00042b390788367327c9708cc90b3e2baa0c3c02500ca28f40898c9f030e06cc57581bd80ce3c5a0d9ca3d02ee333401280650226061c32b8aeb193e06460338f08831b195c8344187804a04720bbc02500ca0cec10f8bd8804b1314666802503a221e40134025830e2f642628ccd193e2bac2d38177199218a432087c90e160094157810517b213146668c9f15d6169c0bb8cc90c5219043e48ccb0006237c656402581aa32b42628ccd193e2bac2d38177199218a40128640830f13146668c9f15d605dc6648b6f04fe169c31486410f9e1bbc033821082ef13146668c9f15d6169c32387c90e162f642628ccd193e2bac2d38647098a333429d815d03a205dc31d861f12161f2c15482af0bfe0a5c08288f9197e229c5b48cad138e) (q (ReplayFast.packedGroup 6 0x2e64e780b900521a34037807300e20e7c1b885bd134502e644880b3939e218c46485c700da01c40ea80b30dfa090a059c07300e23b9a014c029017a02cc4ec8029017a02cc4d1806f00e6386c28689cf00e61b8a059c0e7017202cc039806f018a386c2628994818b1e0c39386f7018902e6203806f00e601c437391330efe0db43d080b902aa16fc1ab82fe81cf22cc262897f021e241c072ce2b0ded02f601489b5132e131402180570173043c70a402980f61a2c01489210cba02e405e80c5898a240205ec89d00de01b47318407010e202205cc5cb0b9221c447788fc80531a2c05c8407010e00a402181a5100500a6037806d00e21bdc39187250ec21b5c669881f12a61e9c2e58028817301cc03880b30dee1c8c3d084c50b762622059c4c5115902a64df8722812f01cc03680711bf238842dd407b9192188c4ec865d00e601c44e989ce8053205447787fc80330064014407791864f1a035c34d008500f601e8503019601ac0b94075896e098a035c00900ea01ac192407580ea01ae2e8806b094a045400480770a761f3449282a680ef00f4065847d0d3a045400481e1033a00240f084a500d60454262847d019600f434e84c3001224942ab8035054e23ac2d84075894a13042618503007a11f403584c500120bcc2cd888d23263df403a83b9075e46648ca824f0512110425a84af127a0f249f7407599ce06bc69f406b898a00f428184c3001211f426084a500d60bcc2cd888d160101ae3328609036201ac0cd80a5109e34c2035c78d08ca19940ad838f096e12bc91f8db50df61f549f7818505121b5455083f5081d00f6262806b02ce045408b8077001211f403a807b0c72119c36187cd054e0704740803c80f701d400481ab0bae270203ac00905e101ae00481ab098a00241788f2480230abc6b740098022130c03585d101962cfc004812b01ca01ea004c0cb0012004447680750a7e11f4920863d012e128473081f511d20b9a04bc4c300d6174403dc4c5243d01ae004801111da1534260854903ba130c03a853d0a7e11f492085d1098a032c04b807b21ca240c0548acd24621e540598021028a0994237806b04ee3b1c6d38382815318f408088d4812f15342e88503051614c4132407b80ea131417a8009002211f492085d10c7a374c251833324ee0b9a03ac4c300120044476853d0a7e11f492084c50c7a032c47b812b00ea13ec280807b12560cd203dc5d1003202cc05e8b3f0f2a11bc2a6839680eb0044065800908fa4904476853f0a7a1744262892b00ea0cd4a4a8bd080eb18f4004847d0022490447b812b11da14fc29e84c50b6224ac19a825b0f2a3ec44b7899d019e30ca008c6c300ea1304004807b014a0b1416382b101da004437d878702b201cc961869708ca05f406b826d01d64b5495484310bb901ee03a84c3015a19942e884c507e616c48ee40758982130c30880ad0cca1314004863d08fa1584361807500f60fcc1b193b307e24fd425f80b908960b2c06240758d860ac405280ed058e0b146db86fb0f0e1a5c136801127524b0c492846504521b340dc80a880231b0c05282c50f0e03b46db869704da0b1c37d80730cca0ac437a80e702fa035c96a92a9087611445514009898a130c30c80750ba2155c86a809709820a9430a80cb0b6200245e88c1907460df42ca811a801301d430c85d10aba130c2ab85b10ac243542c981d1012e130415282970c2a032c23e80112932380c0828c1908520e8c0048127122651dc0ab82ad1dbe1c3a0abd477122611b45ff8ac900ce377c7a641278c8e1f2438582ad0086055499c80b4801311b414b81570c8e1f243e7870b0d462bcc15685390086055416182c1057e06b422c87f7024e00241d54157a8ee30dc42f8cd882374ecc1f8844b02fd004603a86190ba21574261855721aa164c0e8809709820a9414b80cb08fa048c08c8157094e19cc08d80110afd046e339811b13fd004613b94c303ca191c31387c90f9e1c2c351839109ca2a2c0aa94790021079623689130eda29c45478a9726022a1a04bc075054a0a8c14f85010ba651b404b81e5006a04641b193ee853f01d415282a30c3211f428085d328da025c0f2803502320dac42783e904a901d61528615053e01d4072429f894a439415182a5053e1cac30c863d0196129425081790a3e185426289850ba20744072802107c20994763885f04ee248c48f89e3122d025e065847d0ba6025c1c3804f28e90a7e30c90d482ff0a8c15280350746113414f817e84ab0a9412a93f524050e461548042870734fc0d28a6486ff1d3c40340c981923e2a1bec53d06d50de6333922f0e260a6c1578af103aa2dca1bad2950d6d0dcea108e3e849b0e0c1ba86c5074216ac29d824d090d0dc6a3b80d525a10d9e08e8021115e41b21b2c11d1c761aec056821a86c30c5407440b7816e289c0878a08818b03142c843598cba202a07cc65d01f10d5613f85cc869b4d24007434386ee026a198c0bb04fe4eda197c1e318cd0ae614c93d1061e427c0fd82b8865736f4007431795b6189c700431385d21b0a17ec1d510bd0bee2e5805885c7188c25e885f0cce09dc0e88727289e098216bc5c31e410b4e18180ad0d810aee142865a85670c549a741998332043408789dc8527151c9f9427389fe21fa138c1d1020a0adc013426b804e) (ReplayFast.packedGroup 6 0x16c4063436b86d2339c311805f194a352c58193e91a4632946a5836919ce2c0c3f993eb02862b7429d80bb14de48ec0e887311c5a1c2ca3f8d2e86d32ffc652836b171e0da46a3436b9a8e0dac5328bff0c46017c2e186670e263294a3f8d2f1a9652dc0048c5e86d732941b58d3f17fe017c05d837d01aa02a4691437d85162e3a1b5cbff194a1a346a38d4b06d22e3c1cf824d10a6025c13983090fdd09ce126868d073e09cc2bb825302b10da658581cc86c70cec930898086c30cec4c0435580861ca4007434d8b96170c5b843439ade1e5a19ac06f0f921dbc0228375264617f48c593de865707443cb80639ade36f403142ff99de02ea17ec00301fe0bb62e78b5b02ba14045038385068502ce29d80b31be2155a163c61f058d0b961958042858f4d4403742ad8b9207b2151cd6f20ea37aa14fc4f928b109961328be117ce2f8c9ae815482cf14ec2c681671151082e29e8cd70ba22b3401a8a7f0abd07660378d8a8107020c5df414d829a1ebc0ae41bd841606ec67e804519fe197431388250c8506ee4128be5037a06ec67c8c8f10be07440b541bd96f22bdc5f2828b191d06ee57b8599054633f40dd851d19fe19742b08cfb0bae170c0ec86571dc606f40f284cb19b906f657b8be509a2237466e811d0eae06f20ecccfb0b8615842eb8af70b320a8c67e81bb17ca147467f865d03b23ac42d78cdd03ca237408e875720dd06ee5bc8c8f15ee16645ac829f0f61036e06d84370375083e1078318854733fc32e82d719f5082e1058cf919fe3124647836115ed082e105859b19f9082e1518cdd055a01942318af70b4a312467f862f19f6204c10542ad8b5218cc4d542a38b36132c67e429f8e1650b45f2428b8b960bf2144c3090ab5099614c810f278633b47f14263a45e181447241c394c234ec0d48ce2831701940e1800f021e062a12dc52f0a71093e3859349020a141438f830514b20b6420a89a50ab5093627e80ad2929092e5a688211695090e03787c9008a187c3cb943928a5090656082bb02a908a61268828841f17540dd4201860a122c0b994330e7d07d60e881ed83da17d42ff92fe83cb236403241e198020c545e941cb83963c62014c0291489077601485b4839700a434a41bb8052388a00ac029002906e601492888363058c05d41ad9116003a0cdcd711736085c65840138b56004a0c2d05f026e3de20bfd1a7144246b20b3cdf3286102a62e4862308be02a20acc5d1015a0da20a2c6230b4a118c0a2415783aa0d520a2c27f1cb5049e54f87b682372a149308d78820319043e4870b02360abc69b8100823719043e4870b1b7a28ec9308cb482030cec32087c90e1636f466188df195503ae2cc8b58818b4ed49cc8b7a813703146d1809b099634e2062cc23067603145d685cb25b64c8a062c0c50b462cca062c0c51afa03ac06a821f151103ae01381d11ac24b6c1008da0818b0b9404dcb33018a368c2d386470f921c2c04d80eb03a249d461140eb81362ccc0628da30b4e191c3e4870b004e308c9698bad01aa4264544409b966603146d185a718fa03ac6118101004e173c08d8a89043e35f40ae8a07070a140429e80090135046e0628da30202009c59985a70c8e1f3c35180d516b22eb2080cc23166603146d185a70c8e1f24385810081d7308c59980c51b46169c32387c90e1603ac080c1d11b7a331a075c53b166603146d185a70c8e1f241d4802702ba28fc6be836d021e1a940dd933c818b2ccc03380eb018a28046118c7d053204042e88bad004b16940124101818a308c0758a0118fa0a641ab836d098a4f046be40eb81d6195c599806701db175c7c540eb81d631f47f580c59a12132406240eb9b3a2ccc07385d1175a083c61140e783c60ac440781ca81cb009c9a2894902b903160d78d98817b043c79840b9845e08e488540b38c72387a054c85f142e3d343d882090bd5025e27f868d292211e40e3409183a21b2203cc10500f10206310866680f7024426d87911be901ce120870110d61a8c9b24071981628740408b5680db171c99a4029805201c4036862b0c4e23ca036c02900da4942038c02900da01be022864680db1f2403687a300e201cc2dd406d8f921c7c0aa86f7122900a605489210152025c41880a900f600a403684cf137101b6054806f00da265405987250dae334c46740b381ce02a604b807300e202cc014882701520312014c1a9005201bc03888f5126a170c05c40b3817a02ca062c097005201bc03888091c9a203205ec07300e216ec3d58727012e01bc05e8e4d0346202205ec029018902ce03d84c9135d025e04b891d012e232431180b31122198c37b80e5260a041445e811112ed02ce05980978052132404b80ed017a03aa076c09710ee23d4037807101d902f605e806f00e206bc0078e4d0e3e092c42b40ed9146439c0ea884881d722140d78876817b025c44a892100de01c4467938310cd025e06a84c5017a025c037807112ce26e400780650b921974726862105d9039e37b88ce818b23d437b88a2817b01bc038892711ea172405cc7a71145025e05c806f00e601b40388df90eb64c1404b8915126a39344ea40b980de01cc038892712f625c42dd87ab0e4e393447e40298052132401480bd017213044c740bd939e01cc03887a90b7502e605c882d00de01b436b8cd31191))))) (q (q (q (ReplayFast.packedGroup 6 0x1c05681a5145229d49048299021e02f413193c10e221e6c2e0836d0eea124c1ab8601010e2a0a056c1a513d5021e2cf93cc8107069450a407b89922caa02fd4971af101662cb85a10285015e032810f0085001e0df84c9037e1314003402b8a1a01ea003c02b015a001c5fd8d2b1a66043c0d08ca0800f015c0df805925c2017c04186bb00b206fc9708a010c6e1b0c2d4835701760a3c7d693bd000e20e2041c059037e4b8402b853b1402017c36194031c761edc33a867306ae014c2d4802b03b62f44353837f0c3637c4059825505aa05cc057405f80b206fc970805706ae014c2d48a01005618dc02f892d0582032c0598bd10e9d017e029853b00be07c416582c503be032c5e886a70c260d7202fce1f17960e940b3402b810e017c04181bf00ae016427c802b06ae4b842d4853b020603c202fc08300ae06fc02f866500b2021c1838dbf0ca606fc02c83570a76035406c8df106be460c2ba945c810f06fc02b805f05d228aa041c1bf00ae017c17480ad1a7606bc671405f80ae02b402c81bf00be03a43458a01010e2fec6958ca10176298414d828b04322e2c2e4808281d306fc02b805901d20d5c97087b700a619cc015810326aa37c49219183260e0832074c0ad1a762fec6958ce3017606a4530810f015a2fec02f81eb1716035468f85c910a1020e4778d1e80af06fc07780e90c660164041835725c216a429d80d9133e0db426284ab1be2015c600804317ea07843d68bf70cca23bc96f4057837e03a402c92e106ae07441b6808302f6017c0df80ef01d201642d484c5010602ec17d853b01b20d5c4cf8df100ae2e1406a81a514b503be07780e9037e016497081d119162f8442f85c319c903be0778c011a8206a453380f901de318414c80e900b206fc02f881b25c103e62e481b301aa3492077c08301760a1494640e9837e03a426280ad037e1a2c5fd80ad1a8a316c671830f00be34ac310821517161c5c2e48d1f01aa070a074c1bf015a34ec62d805f01d213145fd80bb1a560a6417d8b8b01de405c69940ef860602b402c8dbf034a2982074c1bf098a02b46a28c5b19c60c3c69d805f1a56188410a8b8b017622dc0e182b9073e24e2056c0e901de06fc34581fd015a0b4c3eb40e9837e158405685d70fae133c15940ad83fa07bc31680ef017602b418181bf0d162a442cc879b044a243c15040ad83de055431180bb0b3202b45e28d210c0e117c1b48d3c815b06fc077815501d2298c0fe83030d1607bc056824d1bfe0b4c69e8d351a5a1434089882322e103be07481ef01de03e45318ce502c6328a07cc0bb03de170c07786231522017c3d8879b0b3215ac2f4844303f6217c64540ef83de06c405d40e981d215840fe81ef0c5a06fc2eb80bb0b3203e417481b101de02ec2cc81fd00be188c22180d5178903be07481bf0ac207f40f7862d0bae02ec2cc80f905d2016418380ef23ea084c236858f063647b43298dbe81f302ec0df8059060e03bc8fa805f1d5e03545e2846d2376110c2c7868b01f10c6e6728cdf19c24c0466d42b388da188c1388edc842703540fe40e983de158405d81f90426020c15980e9061e3392159c1e30ac2017c2eb85c3121e39ac3b5421380b215840fe81f9017606fc3458087042605545df8bf703c61e1c444821b0fae14ac5f942138106188c0df80590d16021c2b081fd03f202ec02f81e30f0e222410d8213178a4e1a109cd2d1a3614ac69341ef9a9214dc0fe805900be300431180bb0b32170c54881ef0cce1ec410987130bd209dc1428ce9060609840e88af285430ba404141fd83fa0a84140832d0ac2017c2eb80bb0b3220fc1478e96854307f419680bb066216645a58623171a25145488e7c83fb0acc3eb81fd16960a8460041fd863606fc05d84c50b3207f40df868b00b2017c5c2810f06d6124c7fe8605170e021c4fe894504310dae08781bf0c7e1ddc38993490d790c6e5f08b7719d2188c150c359017508fe0f180b10cae41520d8cbe1159e42720abc28128dd01662e8805902ae17042e780bb051e0cc41b4846d17c22f4c5f98c01140a3a3c0a8415780b2055c67286790ce219ac33b8e6116ee02ec198823f1915055e15086770cf219ac02c86711cc2173c31185c101760cc40a8831b02ae06c218dc6790ce219ac33b8e6116d9055e31185c10cf219dc02f87c3063607540ab824514a201f408281791469058e9f58b030fe501662e880bb02c60e0c2e0805f06d6317402c8b8c86d7058c0aa42b3898a06fa150c0bb0ba20daa0b1c1bf01760e1c1c186790cee19c4335805f010639842e782a106d6058c15983150fd61c7ca228b4b015223c21c3c0bb070619e433b86710cd61704730805f18762f4c02c8b6c870717441c181bf1fd6164c17486790ce2170402f80bb0f6e175c757883f01f218b45c5438381760dae6a48c01194e2c2c5c84369899206fa138d33900850736a5f8271021106fe0df81cd0676187c02f89450f2e0da20e6c1bf0c3e017c1b5838318ba01bc3e48797178a0354531836303990e0e0aa833b00be22d4a5f8109178a074408280d5056e298c1b18d2c86d70cec30f805f0b862a441b4c6430f9218ac0378082839b002469641bf97fe0dac53281bf06d2339c02f81cd060e17446528add05c507365c781cd06d629940df885f194907360ea81cc86fb) (ReplayFast.packedGroup 6 0x2fc0a0845b0b4a0f043a887b9158d05060598087098a02fc0628077000e31dc02180650532043c1b78fe2804b019c01240f980ee043c9e08ff705322b5a05fc0870992021c3458045060a03e405f850502e203542e793450d86195c23986bb03be50cc9e241098a72001a05fccab0cc603140038d59010e03e46028d1d08da01dc6328b150b4a05145ca85d1028202340fb8d5b0162078c32b915680ef011404380c502120c4c182868b02e20ba419080bf08da01dc2b08007182a4bba0a5c309068901de022808702120c4c7f5859305d21a2c190830502e216a46ad8c1d19821724311866300ee364c05fc0bf038e237494941098136042408dcd03018a2f9c00380870166340407c81bb08c602f43d8814b1a090426043809b021206ec062800715f2169429d85a917ce18dc033810f06923c5c9f98e3b27f6081a084c09b010e03140038af90b4a16a43f184cf08da30540338fb48137026c05981af008504061bd838b0d8903e6262808681e3165c00340db8cae0d22060c30d05c5026e04384c90182036c0628007008a03540d78d59013619743118b2b050a169491540db835e2e9a060c0b30182001c062c4cb010d030606085a5035e2caa060c09b0cba188c06080c501360a0432e822b065a0a3c06d9186818b026c32e80870b2616bc00380c501b70c34007814515d103162e58281073502ce26480878166021c022859b067601bc3e487cf0e161bbc06280d5004e074406d8d0502aa2cbc14282af01df04dc10840db8136170c0628087008a035401381d10166166c03787c723fe1f3c35187c90e160ac419d862713c6438c34185e701e236f4077826f031e24a418c85d501b503c604380b304822f9a062c0f1018a021c059859b00de1f243858dbd15b6330a062c0f101660314043809b0cb61cec5d440f1810e02cc5f3815516a20a0432d809a81df021c03787c90e16011406a802703a203bc5608dbd15d103be043804501aa03bc120809a81df021c01381d100de1f2438582a91b7a17fc2fd90bb195502ce043809b06764ca43e580b30c3e4be414140b3810e026c02280d5004e074419d80ef24aa02ca077c08701360cec99487c723fe1f3c3518627008a05546028ac713c61a0c43080428167021c04d833b0ba2011405983050d1a122c27294c68167011406a8cab001e021c04d833b07ce4ca2043c0b31abe17246628b3118424c7c38380870ba2011418380b31abe1f643de885f260a492c0e880ef1a0e02a46cb84ff11a20a240ac40ef82a2026a059ccc5008a03545d58d9f01663082074c45d000d017e19d82ac808b017c0788007099a026c074861f0cba03e40778045004e074494a82af0d023532022c0f101d2017c003804508d646dc1ec8a8306462a12022c1a3008903e602281a314290116022809b01d2197416b8d0481e303c407c80450202068c5f3410181f2017c291810106da03a41e8809b1c1251ec3e4876f13ae32d2074c0f901d20114084410181f203a402281010213068c68341038b86098a080c0f9063a017c29183d101d243d40e883a9147e009a07cc0e9142a2a1c07880ef235229d2078c4c100bd03a6264805e80f70cec7b082b680bf011402f82bd01d1017e074805f0352285202fc0e9035201ec07481a91476026c2a5805f14ea21442e18a8480bf0c34004805f140503a602282b51a01020e19d81cc80f7011452689eb050a28a4946809a80bf28543118045149a197410a4045808a01ec074808300de1f243838a90808b03c4022807b01d2026c32e808300de1f2497c810300bd011607c807b01d2026c32e808300de1f2c383824d008a385c602404580f603a407c824d004e074404d86270106011408040f981f201ec383808301d201bc3e48a911b29040e03d80e90136189c041804502020744176802681f303c403d80e901361974041804501f2001c23180b50302046c0418009034a280a07cc07b01d2020c03787c90e0e2a44261807b023603a2078c07b01d2026c313865d010601146b7864280f7020c17484cb098a047407880ef00f6001c0c889ea80f7001c0c881a500f503c650a84c9017503be085810f14e903a60748cc5263e021c5438c210e0e042c9a4871327d209346af40e9950e06946cb4087810e026a059cb0b1661021e5988bab0b961c1c141924b184250b466240838106021c6108c7b0e0e02cc5d585cb16624b4c9258283013502ce04d8083010e02cc6af85c90ba2308463d8299150e1c1c32e82830f86492c3ce86a301d2044c6bd8b31055207446cf890f028652248a880070b262082074c083010e02cc6af85c90cba30849b58c7a8167020c0438a87184203a4059809a81d3041408982491af502ce32e8083010e31ec61084051b3d021e04380b3142a0d8c60740b3810e026c19d86270cba190c2e1811a810f021c04d86270cba0cec0598249049a041432185c301d2042463c40e9942a02ee0d280428167009c0e886430b923014a5f8c64815b17444af858a810f0cec04d865d010e172c04187072051021e0438b51252a2e7a043c09b010e130c00340878c4e19742d08087039a42345b14087912e2d42041c4c90996001c262808300862a0463b8065063a482414c870f0e22252c3cf877506da0dbc2498d590c02173c59583570b4a4f346c9408381361314041865d0996)) (q (ReplayFast.packedGroup 6 0x48042cd82b1004a0cec99487c90a2a144c04a82bb0cb6170c43a8b49050e09e450b820e812b189c0aa91f31745012e332833b26521f1c8ff805f0b9e012c2cd848b0c4e1a0ca46896513f5012e26384f30c7e012c5b58a3f071202542a38eb50d9d02562e784f30ab2454430b860b28d6069c312404b8b9e199431f804b09160bd435d81d10b9e199419d93290f9e1a8c3e4870b090a18f40a4922d03be204404a802908aa1524437829705520cfa025c4850b9e1aec0e8866506764ca43e4870b00be18f40a4922d1022077c025922508aa051c7658297055223044fb417d8122053626180030c7a21a4072413ba8fe0552072c63f04d502d6072802716b63ec40a64091898605f202fc05f12ea2d0c2e181c480bf04ec19d805f1432130c592405f80be024419d813b000e118c05a8b2502fb0024001413b9c121f2c30f813b16320a0a09dce090f9219740be9261027505f604880d51c121f2430f817c81231e4c796407b9b7a074403d40839ade4c8a02fc08300be01bc3e4870b0122010c4f6810b00d50246260809082fb2a444f840918122017c03787c90c3e2a445924091a52a25d402f806f0f9235bc52f40838106017c03787cb0c3e024404b89751359024604880d5163225d4163805e812325d430f805f00de1f2c3de85cb156615944e8408380be01bc3e4861f15222cda03dc07b004d017e2cd808300be100c0218aab15b2003c59d844f062a4ddc3909445166d017e041861f00be2ad45658a9d156e2e5c40c815480bf113c0be805f0986024202fc027154a017a0bec007018a16840e882a9297e1c4c3a98ae0812346dc641833b033245b2041c59b0122020c18189750c3e17441268ded004e00940e8817d156a2b2c4ee8abd156e1724223417d8c3e113c15487131632199a041c0830123166c04b8043001e03540138091162d020e0218ad913da020c03281131b81017e0e8805f157a2c744f38ad30cba020c2708b1282f7532c0124175a49a39020b3c9f1153229043828a5282c713a4012413f8c3e1e5ca1c85f51299046e08b949881af0dbc0034099a5ee4dd45ab9429143a302c9bd858080b704fc3358305013209849a3866904560cb434b878700b609b498b817d068e035c954932f0371026609f830502c6026408d86090c26059c94586c3066e241425f41678cca00940ca87d482c719b43359475286605d209fc6c303a203540b1813f014a4b3495485d70b56286a09fc665027e0fc20b1c09708da2a8413881ad1b7a1c4c3e98b8105d201bc489409789fe1a34a4a80d5073e131c04b827325524c1c41b945a82b332ec7188c16823719949d984d68207188c3ec40cb9e7213647cd40799b7a4d240e880788167043c48640ad8cbe040a04dc2511472043c5054075986e0a6c66c4029800e155c618817f0a7a14ec7034019818a00a431f82f10d86001c2d3859b0006074404d864700ce15443e786ef09a6084400c848b04fe04744398f088053001c2d08003018a074401486470f921c2c6de807520ea30f203ac6470f921c2c05992ae8053001c2cd8029159619740c08a9c8053191c3e391ff0f9e1a8c196822b10762b2c01481548033001c7c484d30aa616c4065825b0ae63e2a001c4c10032000c5cc863f05e20cec30f846d02b2191c7549350803318fc17886c30b36000c08d80c5000e02b423681630aa616c429c801902b201d200cc1db003236ec241856e82c711b419d81592371000e08d80c50c7e001c2e783850a020ddc19d80031b76126c17886c3248216c4a34817e82b303140e882710676191c3e4870b20ea02cc49f83eb0c8505067d681df0b620704415411b807a046c5cc833b0b3605040aa86470f9e1a8c1258159181a230456541598c8e1f3c35189e30bce1f0413b885904e1050608d8b99018a0cec0fa411b818a074406a852d05462642062c027018a046c0ae8a0f072a1eba08dc027018a035407cc33b08524c8c1ba8d6e81cf1adc3cb40c5804e03145ad8b3d141d031601385cf067618fc003921f06da031407380f90cbe191c38687c881f3001c19d863f004e173c90f836d018a039c07c8a19165103e6003833b0c7e009c2e7921f06da0314073865f0b36187c07c8c750b8652340f2824d16c103e6003833b0c7e009c2e7921f06da031435f80e78b36009c19d8155258e19043e4870b01ce31cc5928d8f25a62e8c12680650e3a118c38d8025077e14241c78e790c72121478840e786764b1c32087c90ede4332062c33b0c7e16c464184990a6a03140aa86410f9e1e7c6f7821f145e27c49e68a92818b0cec6418a56817f13dc01240b38bf6189c31582a9179d026e00385a70c7e0bc41e3405980b2001a043c6370cb101fe518807e80ef46b41028f80808b001c2368df112b50096012809b0236031404d8025016634040438077189613140dd80450b9e0992022c087008a031403b80250136131404692e101aa07445bd8c910b96217c5f34025817e0314003802506de039c0a08ac101f22aa20a0c0bf018a001c012836f028100960738087098a031403b800718da303c5cf8299004a2c7a073c087098a02fc0628077000e05641b6836f18da17441ab8b1f03f2039c6bb4159810e131405f83f7018a01dc00385d1011a050458f8ac1165a43343b986a3118d039e058865701cd0506062800700ce) (q (ReplayFast.packedGroup 6 0x2e401341bf8452050a05cc50d0b864c0405c81ef214e073423d80d501660f940ec40b9a60207bc261800708c600240eb88050b261f8c99640718c4601c46fd4099813202e47fd822d200102e605c823282bb35940d78cf0829f48b415340d185360a640a440b583ae0764072832903b502668858fef045e445a037c6d1027d012e0a78024804f01bc2608027038e070402581a903c101be0ae824302ba009c0e380b500be070c0f08099056205742e081c5004e071c05a81bf00de492c3b8879d02aa097c0838f2f05560abc14e836d0c0617ec0e880470abe0b6c2c9814311b615a484e80d104da0d3c0e5409982ba02640e2415d8492009c0e286210096199c0e381e1016a0554581815c8097055405a8027038e0574186804a83870c340ae40998386009c0e380b5061e017c03781e124961a82037c027038e1ccc91d806e8007000c04c41598006056203ac00300e9066e001819a80e3000c038426f80060de20b6c00302d90036001800c8287000c0a1426b8006246a132c0032851098600188b084bf000c396425b8006244a12ac00309610946001825e849f000c446424b800650aa124c00326e9090e00192d08483000c97b422580061fe210fc00312f1084e00188ca8423000c447420f8006276a106c003192d081e0018d0c840b000c6aa41fd800631aa0fac003173507be0018c0a83db000c67941eb8006359a0f2c00314e107860018a9683b7000c5f741d980062f720ebc003179907360018c16838f000c68a41c5800636320e1c003190907060018da8837f000c4e641bb800631420dcc003168906ce00188648363000c5d241a780062ec20d0c00316fd06560018bb88323000c449418f800634620c0c0031ae905fe0018cd882fb000c6d64167800636420aec00319a9056e0018cb0829b000c5b94149800631120a3c003197505160018918827f000c61b413d80062d9a09dc00314a9040e0018a4281f3000c57840ef80062a6a073c003163503960018b56818b000c55840b5800636ca059c003143902560018ac88107000c57f406380062b7a015c003164d009e001802700563632013c4c3004d00ae0018063010636a40598cd500562a5c6d986210506492c09d40838006020c012802b152e009c66a8db30986363409e8154804f000c66a81550536188c0318db3012a009c6d480b30506492c260872d055502ce1268090804f000c04a8cd50106148c01340958006055431180070106018c6d99375012e0dc46d490f708c624da048c00328ed00ae0018155010600940318db3012e36a401e8d8d016600ac22f8d708107000c0318303012a2a5c04185c11bda0242041c003010602540aa872d19aa0a6c9ba922e80f31ef43ec924b260a01e204ac00301060dc46c68cd504ae0552041c063007a000c54b8083012306946d4408380c613d4332949480c7000c0aa8bb500c63352037c0031681018e1458b4080bf000c1b8404b800633549ba862306e208540818667176a4c14389830705c619dc2ad4027800636a401280071b664dd454b86e9190a055409e8d8d00122ed40a28b4080334f94012401188fe0092001c019004e004429d815d03a2000c21480090c7601bc3e391ff0f921c2c30f886905ca0094a5280908023009c0be80250006009c00880b503a218fc02584c306f9012e03787c90e161f2c30f80632849004600180270012009c0a6801100be000c04a805f05fa009a008d2db000601bc3e4870b004e0cec07281d1067a012c69b801080bf000c00480268007009c2618002804f009c02f80f901ce197c19d8083004e017c07c80e70ba203140e8833b0b8607b2073c5d1018a074419d92c702aa19043e4870b03da52fc1578c7307d6044c06a8a2e818b0d4c062405f867607643e4805f0c3e2a444cc405f8676187c0ec87c900be4f7c073405f867600640ec87cf0d461e7c032802700be04fc07780d5158e35449e78d52827f31d4638859d18e503be19d81d90f9e1e7c2eb80270676017c31f811d05e241bc34f81d7279e02da013c13f00de1f2401380ef0e16187c5488cb903ae4d2209fc06f0f92009c077833b0c3e087c09f84291b561e5a09fc06f0f92009c07791a9062e075a077c4290c3e0d0a013c361004e0cd2048d2cf0f2d009e214806f0f921c2c30f80d50656009a025c02703a2018a00cc04b00324b3c02f861f01221f2438587970bfe197c5db92e91ced024619d864680330064126859b00de1f2404880d5067604fc00c824d0b3601bc3e480910096035419d861f1b5635bc10f8a911b1d006619d802703a2006403787c90e1610a403193228033131c00c4095973a090a03dc3dd240a18042db404b812a012c19d93290f921c2c02f9439069a35bca16807b0ebe170c5ea4095812a093401381d106764ca43e4870b00c650e204ac33b0c4e1974321804b06764ca43e987370f921c7c3858d6f0b86059c04a936300f62f5c0de409586764ca43e987370096170c0b3821f1add012e02f804b012a131c0038097067603bc01381d126521f3c35182bb10422f8c92a8c8c81df009c0e8833b02aa495464a93290f9e1bbc313828501de43d204ac04b00be2e6480f404b8096172c796404b898e056c06a804b09820cec99487c900be18fc04a868d060a13945b8815524aa093c3f6409586764ca43e391ff21c6) (ReplayFast.packedGroup 6 0x3c4c844822f20f9000e262800305e2131400684c30982439412d846d20d204dc7c2400d898a130c001800d0b9e0e1400b803505e200a201ac00d002e0e142619385098a09e200bc035002e36ec26284c3000611f417886c312a9005e00684c5006a013c261800308fa00f408a80c705e20302006c4c5006a128c261805f022a129400b802112621efc335800d00b1005e26284c30982096c236847d00be04540248035009e005c8dc8eab0281017e01a80ff0093131401a84c3000611f42e8803d1b760bc43619241028616c407884a5005100d626184c510f2130426184c508fa11b412d80171d5600d492092ee806b00d45e0800301ea0a9a01aca4b098a130c01e8003004e017c260803505e611b4525825b020a3a9c04880b4806b045c08a803d000602ac0ce84a5002e157433883051859005e0019286801b000c23e863914fa4fcc0a740099f5613647d94003898a002423e8003001a13041c2824106f60e04138825b1542005c29d874d253e23840ef8213032209ac0d981d5221d005e12d80270cbe050c2d880f11db63d32006c00d0982000c31e800908fa005c00e80350cee173c26184a70232510c09580f30a760374a47809902ad00d623e80090c7a000c00680170986487a00ec66b05bd005e35d81df023248b433684a6801b0024124805f08fa52640828003001a07445288264801b130400484c300be11f4a4c8105022a18f490f8a3f0cd611b412d948f001a15142d8861d039e01d401a80170746027c16182c122de48848ef4017822a00d41d18518801b00342a0400388fa0e2c08d84c30716005c0278a3f0982002412181050092009c32f846d04b601c41378002802f002400e8227004e13041c5801f08fa4394253846d0cee19b405d81c3013214ec53e855d01ce49e41fc82c3002d02662d8809902f9037623e819f02e9027e04f91a281831b0c0a0409f9f0a097c8d540919c62003c0d7820c80eb084c718856c80df040c089814680471414048807501d6198428190a70fb21de4011806f12d6009a037c0750a06429c01180eb028e06f40b3830d00dd01d607586610a06429c33387370fb24c1428281ef02b607b40c0885f053619ec33b94012626030411681f480df1a142fc8184804713fc07586610a06008c28680650c4214140f58677001e17243ec9305040e0c3433d804306aa12f4171885f045a069a011c5050302172427f850302ce03ac03a8621031e14140c0866100de07440cd81b90046037404f419b82ce035c9514185a422009a073c1f501ce07bc585815a82fb009c12d846d22ee479c1ee819a81bf071c07485ec81bb117c0be40db83da0a14073409f8b264072047c249031e093c10a408b8272064a01bcf0904be419200dc4c1003600da036c105068e0c0c439827f030900de2648250806709440cc86c3038e036a00dc1050066025c34684ff060a05cc03682d90a66372c06f84c70992104401b848b083e027c00d8258806f025c27f866b0402487a019c4c9060a1a3408282d9006603741a582f1020a13fc18281730d1a0b6401980dd006e0d2c0f4848b011e022c81082c9057e138c30e821d033a00c426384af13360a22019c10509fe0c140b982d905221324810830509fe1a340f4824700650a2613c8288848f0bc428d887a83d307a41234291812e1a341828291068d0a262a291e31f76097c8ec425983820982019c34b0cfa037412c8032850f3ee467a8f4084f303c429d814284eb1f140038aa0813303c40e38b35034a27ba044c089045e0262139c0bb02c509c61c08c4e84db09348dc4265805a0392130c0b902c5001e1d8800684bf0ebc003424d8766001a11ec3b9000d08ce1de8006845f0ed4003406780ce001a114c3b7000d07ee1d6800683c30eec00341cb88c6001a0e3c5a5000d071626a8506838713541f941c189aa480a012c4eb0049064e276802482af13bc012412389e2009207ec48d004903ae27c8024817713d401240b9890a0092059c665004902560fd94bc80f7119c11e4073823a15f2036c1931779015602a866503b204fc6b7806d214e01cc2799495017501ce03981ef00da073485380550cca07642e8813f0cba35bc109804300f602cc13a800708be02e411481430c0e166404a40b99ade52dc0eb407b80da015403981ef027e429c32e8d6f00863ba43b08307214e1124284940d07b2269c6fc836d00fa0a7c4d0406d807a13040364055804a01ec09f80b900a901ee0e690a700e607bc01281d9027e19746b787010fbe1e843c0807a8177076c0a8809480f704fc6b78027047601ec17b920c80e701cc12681db01aa02760d180b280e70354036c0bb016501562608042805b099401381d9027e015407e81d7005a050c075806c80ab0994013826103b2198c85381cd012a09fc03981ef0b9e482c41f889903a2164c8a88142805b130401381d9012a09fc09f826504c2198c0168055004a220498083d903de130c5ad924703a20c044a88e972415015601382130cca027402a410182ae0c342f785fb1d0503ae3d187b101d6025202ac4f508fe14ec765874d054a040437085290246173c02a409d84ca04fc0ec80fd03ae025404e814300da47a4075409d97d6197c7d884f508fe199429d8ecb0e9a18ec3f382a50202089c0ef809d28a21504539849d1082096c73d883e8173)))) (q (q (ReplayFast.packedGroup 6 0x1b0a023c0150b263fac00b8055096e12b4265804700b31ffc9204055802a18d402c8593002e0154265800300d6038c023853b00db4fcc110405180a20e32035c0150b263fac182868b00d603841e1406b802a164c7f584cb099201ac03681f303f207244d8915e80db00542c9806b09961324023844508e901ae00a84cb099232f202cc01500aa0c1426584c90d16018c036801500c6132c02c806709923fac098806b03e601bc10184351f7501be00a84cb0992000c345836508d901ae001939c80b3005402a830509961324345805900c601ac036c6570d860d2c180821b108101ae00a800320b60c14265868b002e01a4675817128f901a600a8003157e0c1434580d702e22af2031c0151cae195c7da813521a5016602c8f2480c3143405c4059802a195c0984055802a1324021804b0cae000c08e84cb026206940e389dc809f005432b84cb099211b420c8417001d012e00180ae8093019c0e38fb4808f03c40e38ac48067005431a85090a1a12fc07589c502c5003e00a801700061a2c1998dd70036003c01981c700d900d608e802c8067000c08e800f003600b603381c71e2d003e00a8003002e489c7f58199001e00b44f489df13ba22fc05e87eb132627d2016c663000609740d28aab025201aa007c00f034a278200bc01509960d24019805b005a005c3e281fb0f1a372c3f040338006047401986f4805b00547f5860907be0e3c059866f0cda12bc6da8aa307b213643ea80a5280e50cc9ac805b0e7e3c52015c1e103f63e92012d1e104be3ed200bc2750691002600b8025005600b40f080091e7d00b68e784d921dd00ae119822901950096012823304523e7a012cfb303c2474a00bc28700c208f400b4007800e3e040038025235900a600a84cb038d009e00a86330cb219c429d801306ae0f142c6826722bd009611991aa8047001403b88391bee001a00dc4cb002b000c00a4011802209ca00ac01b002a099200dc055002b008c00a806f0035008e00a803504a238c200cc52707c61b2a00ac01b004a00ac00d80190492005404b80d5021e01940548204803700d40ac824904c5006601180270492188c00a803500361e5c01487b1005600b40a6827f06b220fc2f58143038e46dc00c402d961605b2015c0350056095c07c4029832a06e4145817e804b043c0a340238492188c01a826e8033003c22f815a802b009c01280150032197c09d81db0c4200d4333871328fe083200ac0350032008c01280150032027200ac621004e197c33387270e262a443f58029002a51fc0bf40158c42197c333871302260abc3e187a10db200b41868311028a08640908107053a029c30180470b6e0d4434c801525964aec6e185fb19a625a4167402d8c42227c2fd82188053009c077810303ca0c34a2b81b70fde1a1c09c80bf07b200a2011c023004b059c0de8035028e092c015828503ce0542011c019004600940d18102804b0834011c027006a006401186210cbe0a0c040870124961c9c3d08025027651fc0ed4025804e2a443f5830d0d0617dc11d86870bf60f64284944b027205ea011c621004e197c0c780ef01021c4c0bf8023032a51fc02a40238cbe0a0410b8580803300d4024801902ce06040bf8023032a00b40dc402384aa05fc09f8e31020a217c0e883070046092431081110ef2083c0bc8173012604e401393570096067489b859300d10066013804f0092008c00c81cd028e08140d8824b046900668538063009e01240118035003207bc0ad821f03ea01d40db9457061a04e4012859301b60e6a012c5d1007a00948ee815680331974011811123fe4c143cc801900b20c342fb889f04761a1c1ec85fb0a12022ca25405980421974040871303b2053402c81d126f9006632e87010d463d342f48ac708ae1184074827b050a03e432e811123fe0c349f5823b0d0e060c0a1850903ba16ac29d8019042208941e54063806a06f4106825703b501662e883070b2644dc8a88535041626ec0388098809f013c0ed80590419013e03180790c4600d432e80490cce1c0c14084bd061a08ac011824b02b6020c1b680d701f209bc0ea8359020a09140a1807d009e20a2041c0350cba0a0425e830d012219740c387750c4600d433387131e5e041414084bd061a15b43cb87b10e06091403e81790cf219bc07c80df06b206fa03cc1d9039a25b439b865d006a0202024d0a7009200d4041807900a9020e01390a7009200d4041802d032a05440d0402d804e2c2c0164083810606e408080c48093051c106824901aa053402491b7011e071c07c4049841a18841248d130092050a047c6211a2501e6331807880c700d405580d1016a093c05d80c1011e04f413e8062811f034412780c10c461c5c04781948183188c0d08e83004d02ee12780ab0c4600d405d81bb031e18bc44f40bb849e02d40558023017603040b281fc81830c1c011823081770c1c01a81610e2e08c40c040b5815600d410681490e2e05fa055c1d900aa076c0eb90a70cc60c2c10a80e48133142400c409183aa03e203ac1ed0e3e1cc406d931280e30f742db405f860a03ac33e40598516020a027c67902f101262cc80f8807b174430b80fd07960d7a003c03d045e001c7c2403d84da3e2201bc03720c500960ab9371004900d62e18026805314240c94017a1f247ac26c91e6801b) (q (ReplayFast.packedGroup 6 0x21c00a40ab801e062a054c1890029029e0938014814b003c17740a3801e2aba04fc00f1461027600786448133003c6fb40978f6e005204ac00f0f49024e00788a48123003c2ec408f801e345a046c3570029022e31b8014810b18d400a4083801e06f2040c00f19e101f60078be280f7003c1934079801e0c9203bc00f157101d60078bf080e7003c57e40718b5a0052037c00f051d017e0078afa80a7195c00a404d8cb20052020c00f169100863288014801b195400a4001802a132c00a805f0b260034000806f20b900362c9800c8003422c0078001208e010483c805306b60084709803b1bc615ec25581528003000483c804183c23c4a000c209211607442c98de300e616140269051000206d4020807080e70d6c6f18003071901c607880948083010411c83ce80df0054037863300e2387c25b80e280e3003c00d806f0a7642240108e13051e00342e88cd7095e03640f984b7280601ea037c0150996003c8448f13001a078483c8ed31bc101ae00782ea80930054007803b00d2195c0d78ab90996012202ac055002901a602c804280bf06348444017802e284a027c5a90029011e1d3800320b500f642380150c960a4a01dc01b1f0a04dc72b9069001601aa014c06700523e22016c02d12ea2b2c5a185c310a100b60018b28803b019402180571fc5005e00a80170992019200bc00f035206f2007c015003a195c00b802d0d160c140b8800f00060164032803d15ce32a422f803a807b0054001800f003a195c00b802d0d160c140b887d1008e00f414c862312ae217c3d081d1009e2c9402f8aa710322ca202fc015001e007432b8017005a1a2c182817100062c4c43f913701d614d4038404f802a011c001800f003a195c00b802d0d160c140b887d110be07444ab879f27be00f417d804f1aa62e4c487816b1aa1013e001800f27be016403280a9008d00f600a801d0cae005c016868b060a05c4007800300b20194174804715aa318c61e8663015100ee265805e805b005401e803b003a000c007805900ca195c023802d021629a400d81cb038e019c024804f00ea4e12016c015007a000c08e84cb005901562658066807b003c001805900e6019201dc00f00060164032803d007601ca01ec015001e000c02c8065003a0ba40d28a2680771724023803d00aa197c01d936a80ab003c001805900ca069453d403d87ee1744034806f002a01640018303003a195c00b868b1cc207142e88069023a003c02381d31316361c01e805480df003c001805900ca069453c85370445017e00a8059003a195c236804880ab005400e8657002e0ba432785610b32270c11f400f808e003c08785ff0bfa3f94023400f808e043c007403b802a000c00e82e9008e02dc17d8872801f005400e82e900de172c2e1805900762d9400a85c1003a195c00b80470d1609a402f8b99017e003a01dc015003a000c32b80170b82489c02385c30b9200ec13480eb023a02fc1748cd700d207dc6b58055163100ee0238077017e3ff43bb8713055e074400a801d0cae1a2c39a803a80ef005400e82e918d101be131804680d3005400e82e90006023400a801d05d20212016c015003a195c016401d802a01bc034801d0006047426484cb00ca3c240338073834a27a2037c01509960074001819900ce01bc0764069802a132c0398069021e011a034c01d000604740344073802a0074037807313de13240d28b3480e7011c05e8077008e0074001819900e61e4c1314077802a1fac00e8303099201dc59d81a513e901de00a868b029639ca037c7f5002901a60338f0880b70704244912e803b0054182868b069601a400d801d04a601bc2368015003a0c14345834b00d2094c02d806f860a000c5af405b80d2007400d805b05fe3e1409a90b1002a1a2c867855300d5016e00d805b00ce3e1202dc015060a1a2c1a58069003a006c0e88277008e433c2c98067014606b200ec015003601a4182868b068a000c00e805b219e01bc921854712123c940cb8237025d01be00a801d012e1a2c00d8003219e01a42368109096e01bc82d8b4f138101be236810900bb12dc792401d802a1a2c1828345069601a400d9293000600749218909063d007600a806f003a1fd4182868b0696006c17c93bf2526000c02e855d0cee05e482d83a70211017600a83050d160d2c9df801b05f2186402e810880df005442583de80d712dc0844069802a1a2c18286c302e10166264801480ab166411f4047802a132426580430396005402a84b30992010c03580470166005c565850d0cae3ab2023c0150992010c0358055008e2b2c02c8ac50f1e14341748feb096e132c03481a513b901a600a868b060a05c402f846d0a9e027a02cca010029011e00a806b00aa12dc2568047158a16a402c4047802a055403580550356000c55f8047096612b42658537113626a43d883d90ede048c7fe8f3d00d20662035c015008e015425684c9099618d4033806b00de3fac7da846d084e04bc37f80fb1e2e187403ac0151fd6000c345853b0b9e07e490a8f630d3e078c05b406f802a132402a806b0996019c256863500061a2c32b8f8508da109c037812f0dfe03ec784861d0fea173c0fc92150d3e02c405b406f802a015432b84cb00ce3e1400a84cb0992195c5008f8b019e239c21a8339068101ae00a80170cae) (ReplayFast.packedGroup 5 0x343618009001e0044002801f05aa14ec1b98004803f001404580d3096e1642008c009001a003c027800501160b84a2f8015024a19c414683a301b22002007c00f00362542007c009009e0034004800f000a022c466400f8012161400d8006801b006c00680050d8600240078015000e19cc33a801105a212dc94282a5011e000c9e24011801e12ac003400f809e0022006c42700f5002e001811d0396015c837400981da0154005801b0012381c001905b00b90026005801b007608f400684af234a12dc001802d001202aa006c01b007608cc00584b70021002e00d8003000a003412f824d045e00ec09a813700163a74855801f006e04b4010811d08da000c4c380ab035e020c04a8e548017006c002846d0836103420b8011096604b4095800b001e0984833906b291640e2008c0a11e4a00f46e6400f800a022c259812d0016098402d816e801b175c8d74005800a006c02c8011084e04bc01786ff035612dc04281f3001a013400786730cea05cc048400d800a006c02c8011084e04bc07d86c32842026401781f308da00842a48e710122261c03c800c8023001425b801b0d86001c084804f0016154c2a381f9284203ec09780c3032e1774008809f1efa04dc830400d8d76029c2eb81f91ce2003200ec085009a19c404680030089002601280ae800b006c02c802b008600140148ad900120a6429d804f0046173c2ab836d003900a60028029012d00c62e98b88804f01c4013402b803600aa014c021005100ae0028059039600ec04b8021189a00a403f4005803601640158004804b0184019400588da00ec01281f9000900ae02c804b006200ac0218ad9166a03c4016805f007207fc8f28133155500c602c802b039600ec6268295001900ae02581f90a0a0354002807900de033485f88391ce2024c2e792710aa651a413f80a922fa097c8bd402581d200240e5832f1ac5008e29d804f0d21007e8d3919f045e3dfa008c0c90009003604f919c80130bfc236803a80030024006803b003600040298023003600ec0298011004a0142008c03b00d6014c004800109564da471d80f51939002601d8001003600340158aa100a612bc00484ab074e0b3406184b7014601ac008861900f60b9a008c03b1542000c051806c80132714018801f06b6047c023801101860704004402b8076014c0128051094a416c01d8aa10146014c0128051094a51f401580f100d6142c42380f706ca03540b8948f00de05a404481c7155900ae0058062804b00ac01240519f3a475411791ca8047416c484836500a10036006803a801f003c01140b1801e057a043c00f02b901fe007807e802b))) (q (ReplayFast.packedGroup 4 0x160008059000a002c32e800d00360022006c00304ba22ec03b400b8006001c03a400580b2010c00281af00e90016183800100b2010c082800500162b8c365804901d602e4284816316ea05e2005c059003a010a002c00d0bde016402185090a1a03ac130865d060e000402c800b0086041445e817916ea001402485e50bc2003a006c003000201640218105035e22f4041800d00fa006400d80d6801301bc03381c7003e00247bc40018036000c00a80210046020c03a80590006010c0e58001121a11b404c80a501d600c2011c015035e01a2010c01b00b201bc00a8043035e007e020807704fe008200ac0030046007c0418015015a172403980810036035401a40238006007c04180950029008603381c70151007e0018059035e019400a80ad034600fc2e48a8d01aa021a00ec01b0395005613185fd0bfe3f92002c1770009004e029800480231b1c04d810d061a02c2007d219001b117c03e400b80d60012004c281050a2a72003c1af00ad001602c800700120014045804f001612dc70f4007800a001c005807b05b9002e004800503e2013c00686c30012002c0018005002a19c41b3853b014e023406c837f0039002e0138008800f0024002800f009e004c0068009084e00ec00385850015003e004800d009e027441c8090801b) (q (ReplayFast.packedGroup 1 0x1602c80430002041400281af0036072c024846d117a0022002c003000a00040088016801301bc00f40058006000402c8043000a005c08681af0161) (ReplayFast.packedGroup 0 0x4c02c80030002001408780070105)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35960 : (runProg 6 (evenMask 217) (s35960,get4 s35960 0) p35960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h55 h56 h64 h68 h76 h84 h87 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s35960 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4058 u90 90),Z6985,(R u1 Z4 1)⟩,⟨Z976,Z4927,Z976,Z976⟩,⟨Z1937,(R (R Z5362 u90 90) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z6100 u55 55),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z267,Z4224,Z7158,Z267⟩,⟨(R u56 Z1197 56),Z5029,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2117 121),Z5501,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u55 55) u64 64),Z6488,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4383 u93 93),Z7495,(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R Z5126 u84 84) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2391 126),Z5625,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3533,(R Z6732 u68 68),Z3533,Z3533⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4562,(R Z7695 u28 28),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u114 Z1752 114),(R Z5246 u127 127),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2656,(R Z5770 u117 117),Z2656,Z2656⟩,⟨Z3739,(R (R Z6841 u28 28) u68 68),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4096,Z7041,(R u65 Z24 65)⟩,⟨Z1047,Z4953,Z1047,Z1047⟩,⟨Z1968,(R Z5395 u90 90),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6196 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z297,(R Z4262 u90 90),Z7224,Z297⟩,⟨(R u57 Z1248 57),(R (R Z5059 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2173 108),(R Z5527 u93 93),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3333,(R Z6545 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4419 u93 93) u127 127),(R Z7526 u28 28),(R Z491 u90 90)⟩,⟨Z1585,(R Z5150 u84 84),Z1585,Z1585⟩,⟨(R Z2451 u127 127),(R Z5659 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3593,(R Z6752 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),Z4642,(R Z7742 u28 28),(R u16 (R u12 Z769 12) 16)⟩,⟨(R u107 Z1799 107),Z5270,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2683 56),(R (R Z5834 u117 117) u127 127),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3801,(R Z6861 u68 68),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4128 u84 84) u90 90),Z7063,(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),(R (R Z4975 u93 93) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2010 71),(R Z5424 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6268,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4298 u90 90) u117 117),Z7270,(R u71 Z329 71)⟩,⟨Z1369,(R (R Z5080 u84 84) u90 90),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5561 u93 93),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3384,(R Z6600 u55 55),Z3384,Z3384⟩⟩,⟨⟨Z615,Z4470,(R Z7591 u28 28),Z615⟩,⟨(R Z1653 u80 80),(R (R Z5188 u84 84) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2547 121),(R Z5692 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z6777 u68 68),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),(R Z4696 u117 117),Z7771,(R u65 Z845 65)⟩,⟨(R Z1844 u44 44),(R Z5316 u90 90),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2772,(R Z5959 u68 68),Z2772,Z2772⟩,⟨Z3837,Z6887,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),(R Z7128 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,Z4997,Z1124,Z1124⟩,⟨(R u56 Z2046 56),(R Z5453 u127 127),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6416,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4342,(R Z7333 u28 28),(R u71 Z370 71)⟩,⟨Z1390,(R (R Z5101 u84 84) u127 127),Z1390,Z1390⟩,⟨(R Z2320 u46 46),Z5591,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3489,(R Z6708 u55 55),Z3489,Z3489⟩⟩,⟨⟨Z657,Z4516,Z7641,Z657⟩,⟨(R u65 Z1695 65),Z5212,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z5731 u127 127),Z2613,Z2613⟩,⟨Z3675,(R Z6815 u68 68),Z3675,Z3675⟩⟩,⟨⟨Z922,(R (R Z4907 u84 84) u93 93),Z7825,Z922⟩,⟨Z1888,(R Z5340 u90 90),Z1888,Z1888⟩,⟨(R u56 Z2890 56),(R Z6012 u68 68),(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨Z3877,Z6920,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4067 u93 93),(R Z6994 u28 28),(R u1 Z12 1)⟩,⟨Z983,(R Z4937 u90 90),Z983,Z983⟩,⟨(R Z1949 u46 46),(R (R Z5369 u90 90) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2954 121),Z6124,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z271,Z4235,Z7165,Z271⟩,⟨Z1203,(R Z5035 u127 127),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5508 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3302 126),Z6509,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z447,(R Z4392 u93 93),Z7501,Z447⟩,⟨Z1553,(R Z5131 u84 84),Z1553,Z1553⟩,⟨Z2401,(R Z5631 u127 127),Z2401,Z2401⟩,⟨Z3563,(R (R Z6738 u28 28) u68 68),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),(R Z4575 u117 117),Z7712,(R u7 Z720 7)⟩,⟨(R u114 Z1757 114),Z5251,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2661,Z5781,Z2661,Z2661⟩,⟨Z3753,(R (R Z6846 u28 28) u68 68),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u117 117),Z7046,(R u65 Z28 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4958,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1973,(R Z5401 u90 90),Z1973,Z1973⟩,⟨(R u57 Z3020 57),Z6216,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4272 u90 90),(R Z7248 u28 28),(R u7 Z311 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5065 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5532 u93 93),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3341,(R Z6551 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z519 u43 43),Z4437,Z7533,(R Z519 u43 43)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5156 u84 84) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u108 Z2481 108),Z5665,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3608,(R Z6756 u68 68),Z3608,Z3608⟩⟩,⟨⟨(R u16 Z774 16),Z4655,(R Z7748 u28 28),(R u16 Z774 16)⟩,⟨Z1818,(R Z5288 u117 117),Z1818,Z1818⟩,⟨(R u114 Z2694 114),(R Z5848 u117 117),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3808,(R (R Z6868 u55 55) u68 68),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4139 u84 84),Z7093,(R u65 Z66 65)⟩,⟨Z1105,Z4980,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5433,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3102,(R Z6292 u55 55),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z335 7),(R Z4307 u90 90),Z7276,(R u7 Z335 7)⟩,⟨Z1374,(R (R Z5086 u84 84) u90 90),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5567 u93 93),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3390,Z6632,Z3390,Z3390⟩⟩,⟨⟨Z623,Z4482,(R (R Z7596 u28 28) u55 55),Z623⟩,⟨(R Z1657 u80 80),(R Z5195 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u114 Z2590 114),(R (R Z5704 u117 117) u127 127),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3649,(R (R Z6796 u28 28) u68 68),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z853 65),(R Z4707 u127 127),Z7784,(R u65 Z853 65)⟩,⟨(R u108 Z1849 108),(R Z5322 u90 90),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z5964 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3859,(R Z6891 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4188 u84 84) u127 127),(R Z7132 u28 28),Z164⟩,⟨Z1128,Z5002,Z1128,Z1128⟩,⟨Z2052,(R Z5460 u117 117),Z2052,Z2052⟩,⟨(R u126 Z3195 126),Z6440,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4354 u117 117),(R Z7360 u28 28),(R u1 Z392 1)⟩,⟨Z1427,(R (R Z5107 u84 84) u93 93),Z1427,Z1427⟩,⟨Z2342,(R Z5597 u127 127),Z2342,Z2342⟩,⟨Z3503,(R Z6715 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z686,Z4528,Z7654,Z686⟩,⟨(R u65 Z1704 65),(R Z5221 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u55 55),(R Z5737 u127 127),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3691,(R Z6820 u68 68),Z3691,Z3691⟩⟩,⟨⟨Z940,(R Z4911 u84 84),(R Z7841 u55 55),Z940⟩,⟨Z1902,(R Z5345 u90 90),Z1902,Z1902⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z6029,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,⟨Z3881,Z6926,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4074,Z7003,(R u1 Z16 1)⟩,⟨(R Z996 u28 28),(R Z4941 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1954,(R Z5375 u90 90),Z1954,Z1954⟩,⟨(R u121 Z2958 121),Z6144,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,Z4247,Z7179,Z289⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5041 u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5513 u93 93),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3317,Z6516,Z3317,Z3317⟩⟩,⟨⟨Z458,(R Z4404 u93 93),Z7510,Z458⟩,⟨Z1562,(R (R Z5137 u84 84) u127 127),Z1562,Z1562⟩,⟨Z2409,Z5645,Z2409,Z2409⟩,⟨Z3569,(R Z6742 u68 68),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),Z4584,(R Z7732 u55 55),(R u71 Z742 71)⟩,⟨Z1771,(R Z5257 u127 127),Z1771,Z1771⟩,⟨Z2665,(R Z5788 u127 127),Z2665,Z2665⟩,⟨Z3759,(R Z6850 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4119 u127 127),Z7051,(R u65 Z32 65)⟩,⟨Z1080,(R Z4965 u127 127),Z1080,Z1080⟩,⟨Z1977,(R (R Z5411 u90 90) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z6244,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4282 u90 90),(R Z7252 u28 28),(R u7 Z317 7)⟩,⟨Z1341,(R Z5071 u84 84),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5540 u93 93),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3359,(R (R Z6568 u28 28) u55 55),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4451,(R Z7578 u28 28),(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5170 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2497 108),Z5680,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3615,(R Z6761 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R u16 Z782 16),(R Z4660 u117 117),(R Z7754 u28 28),(R u16 Z782 16)⟩,⟨Z1824,Z5296,Z1824,Z1824⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5868 u127 127),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3827,(R (R Z6873 u55 55) u68 68),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4152 u84 84),Z7102,(R u65 Z70 65)⟩,⟨Z1113,Z4986,Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z5441,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3114 108),Z6376,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4316 u93 93),(R Z7282 u55 55),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1378,(R Z5090 u84 84),Z1378,Z1378⟩,⟨(R u108 Z2285 108),(R Z5579 u93 93),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3446,Z6656,Z3446,Z3446⟩⟩,⟨⟨(R Z646 u93 93),Z4494,Z7612,(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5200 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2599 114),Z5712,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3658,(R (R Z6805 u55 55) u68 68),Z3658,Z3658⟩⟩,⟨⟨Z864,(R Z4716 u117 117),Z7806,Z864⟩,⟨Z1856,(R (R Z5327 u90 90) u93 93),Z1856,Z1856⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z5984 u68 68),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3863,Z6895,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4199 u93 93),Z7139,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5010,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),Z5468,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3201 126),(R Z6455 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4364,Z7375,(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5113 u84 84) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2347,(R Z5604 u117 117),Z2347,Z2347⟩,⟨Z3515,(R Z6720 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R Z700 u80 80),(R Z4539 u117 117),Z7673,(R Z700 u80 80)⟩,⟨Z1734,(R (R Z5231 u93 93) u117 117),Z1734,Z1734⟩,⟨Z2644,(R Z5748 u117 117),Z2644,Z2644⟩,⟨Z3710,(R Z6830 u68 68),Z3710,Z3710⟩⟩,⟨⟨Z958,(R (R Z4917 u84 84) u117 117),Z958,Z958⟩,⟨(R Z1921 u117 117),(R (R Z5351 u90 90) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2935 57),Z6056,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3885,Z6953,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R Z7036 u55 55),(R u65 Z20 65)⟩,⟨Z1038,(R Z4947 u90 90),Z1038,Z1038⟩,⟨Z1962,(R (R Z5381 u90 90) u127 127),Z1962,Z1962⟩,⟨(R u121 Z2962 121),Z6180,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,(R Z4256 u90 90),Z7209,Z293⟩,⟨(R u57 Z1239 57),(R (R Z5053 u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2164 108),(R (R Z5520 u93 93) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3323,(R Z6532 u55 55),Z3323,Z3323⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4413 u93 93),Z7516,(R (R Z487 u76 76) u90 90)⟩,⟨Z1574,(R (R Z5144 u84 84) u117 117),Z1574,Z1574⟩,⟨(R u107 Z2428 107),(R Z5652 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3575,(R (R Z6747 u55 55) u68 68),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),Z4624,(R Z7736 u28 28),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),(R Z5264 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2673 56),(R Z5822 u127 127),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3784,(R Z6856 u68 68),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u84 84),(R Z7058 u28 28),(R u1 Z36 1)⟩,⟨Z1088,(R Z4969 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5418 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6255 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4288 u90 90),Z7262,(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R (R Z5075 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5547 u93 93) u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3376,Z6580,Z3376,Z3376⟩⟩,⟨⟨Z599,Z4461,(R Z7587 u55 55),Z599⟩,⟨Z1639,(R Z5176 u84 84),Z1639,Z1639⟩,⟨(R u57 Z2522 57),(R Z5686 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R Z6771 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R Z4671 u127 127),(R Z7761 u28 28),(R u1 Z823 1)⟩,⟨Z1831,(R Z5312 u127 127),Z1831,Z1831⟩,⟨(R Z2741 u55 55),Z5934,(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3831,(R Z6881 u68 68),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4170 u84 84),Z7116,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z4991,Z1118,Z1118⟩,⟨(R u56 Z2036 56),Z5447,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3119 u122 122),(R Z6400 u55 55),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4328,Z7309,(R u16 (R u7 Z343 7) 16)⟩,⟨Z1386,(R Z5095 u84 84),Z1386,Z1386⟩,⟨Z2310,(R (R Z5586 u93 93) u127 127),Z2310,Z2310⟩,⟨Z3458,Z6680,Z3458,Z3458⟩⟩,⟨⟨(R Z651 u93 93),(R Z4500 u117 117),(R Z7626 u55 55),(R Z651 u93 93)⟩,⟨(R u1 Z1675 1),(R Z5208 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u114 Z2608 114) u122 122),Z5725,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3670,(R Z6810 u68 68),Z3670,Z3670⟩⟩,⟨⟨(R Z887 u50 50),(R Z4731 u127 127),(R Z7817 u55 55),(R Z887 u50 50)⟩,⟨Z1871,(R (R Z5333 u90 90) u93 93),Z1871,Z1871⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6000 u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3873,(R Z6900 u55 55),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4206,Z7147,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1189 56),Z5016,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2083,(R Z5484 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z6472,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4374 u93 93),Z7390,(R u65 Z424 65)⟩,⟨Z1464,(R Z5119 u84 84),Z1464,Z1464⟩,⟨(R u126 Z2384 126),Z5612,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,(R Z6724 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R Z704 u80 80),Z4548,(R Z7688 u28 28),(R Z704 u80 80)⟩,⟨(R u114 Z1744 114),Z5237,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2649,(R Z5764 u117 117),Z2649,Z2649⟩,⟨Z3733,(R Z6837 u68 68),Z3733,Z3733⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z4922,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1925,(R Z5356 u90 90),Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z6080,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3966,(R Z6972 u28 28),Z3966,Z3966⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4059 u90 90),Z6986,(R u1 Z5 1)⟩,⟨Z977,Z4929,Z977,Z977⟩,⟨(R Z1945 u46 46),(R Z5363 u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2946 57),Z6104,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,Z4226,Z7160,Z268⟩,⟨Z1199,Z5031,Z1199,Z1199⟩,⟨(R u121 Z2119 121),(R Z5502 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z6492 u55 55),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z436,(R Z4384 u93 93),Z7496,Z436⟩,⟨(R u126 Z1541 126),(R Z5127 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z5627,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,(R Z6734 u68 68),Z3534,Z3534⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4564,Z7699,(R u16 (R u7 Z714 7) 16)⟩,⟨(R u114 Z1754 114),Z5247,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2657,Z5772,Z2657,Z2657⟩,⟨Z3741,(R (R Z6842 u28 28) u68 68),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4103,Z7042,(R u65 Z25 65)⟩,⟨Z1049,Z4954,Z1049,Z1049⟩,⟨Z1969,(R (R Z5396 u90 90) u127 127),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6200,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z298,(R Z4263 u90 90),Z7232,Z298⟩,⟨(R u121 Z1276 121),(R Z5060 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),(R (R Z5528 u93 93) u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3335,(R Z6547 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4420 u93 93) u127 127),(R Z7528 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5152 u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2454,Z5661,Z2454,Z2454⟩,⟨Z3594,(R Z6753 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z4643,(R Z7743 u28 28),(R u16 (R u12 Z770 12) 16)⟩,⟨(R u107 Z1805 107),(R Z5273 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2684 56),(R Z5837 u127 127),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3803,(R Z6863 u68 68),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4132 u84 84),Z7082,(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),(R Z4977 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),(R (R Z5427 u93 93) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6272,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4299 u90 90) u117 117),Z7272,(R u71 Z331 71)⟩,⟨Z1370,(R (R Z5081 u84 84) u90 90),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5562 u93 93) u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3385,Z6604,Z3385,Z3385⟩⟩,⟨⟨Z618,Z4472,(R Z7592 u28 28),Z618⟩,⟨Z1654,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1654,Z1654⟩,⟨(R u121 Z2548 121),Z5700,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z6793 u68 68),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),Z4702,Z7776,(R u65 Z847 65)⟩,⟨Z1845,(R Z5317 u90 90),Z1845,Z1845⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z5960 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3839,Z6888,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4183 u84 84),(R Z7129 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1125,(R Z4998 u117 117),Z1125,Z1125⟩,⟨(R u56 Z2047 56),Z5454,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6424,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4344,Z7337,(R (R Z386 u68 68) u80 80)⟩,⟨Z1391,(R (R Z5102 u84 84) u93 93),Z1391,Z1391⟩,⟨Z2334,Z5593,Z2334,Z2334⟩,⟨Z3498,(R Z6712 u55 55),Z3498,Z3498⟩⟩,⟨⟨(R u16 Z663 16),Z4524,(R Z7646 u28 28),(R u16 Z663 16)⟩,⟨(R u65 Z1698 65),Z5214,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z5733,Z2623,Z2623⟩,⟨Z3677,(R Z6816 u68 68),Z3677,Z3677⟩⟩,⟨⟨Z926,(R Z4908 u84 84),(R Z7832 u55 55),Z926⟩,⟨Z1893,(R Z5341 u90 90),Z1893,Z1893⟩,⟨(R u56 Z2894 56),(R Z6020 u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3878,(R Z6922 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4068 u93 93),(R Z6995 u28 28),(R u1 Z13 1)⟩,⟨Z986,(R (R Z4938 u90 90) u93 93),Z986,Z986⟩,⟨(R Z1950 u46 46),(R Z5371 u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2955 121),(R Z6131 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z284,Z4236,(R Z7166 u55 55),Z284⟩,⟨Z1222,Z5037,Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z5509 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),Z6511,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4396 u93 93),Z7505,(R u12 Z452 12)⟩,⟨Z1554,(R Z5133 u84 84),Z1554,Z1554⟩,⟨Z2403,Z5633,Z2403,Z2403⟩,⟨Z3564,(R Z6739 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),(R Z4576 u117 117),Z7720,(R u7 Z722 7)⟩,⟨(R u114 Z1758 114),Z5253,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2662,(R Z5782 u127 127),Z2662,Z2662⟩,⟨Z3754,(R (R (R Z6847 u28 28) u55 55) u68 68),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4114,Z7047,(R u65 Z29 65)⟩,⟨Z1076,Z4959,Z1076,Z1076⟩,⟨Z1974,(R (R Z5402 u90 90) u127 127),Z1974,Z1974⟩,⟨(R u57 Z3022 57),Z6224,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4274 u90 90),(R Z7249 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5066 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5534 u93 93),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3351,(R Z6552 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z535 107),Z4441,(R Z7566 u55 55),(R u107 Z535 107)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5165 u84 84),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u108 Z2485 108),Z5667,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3610,(R Z6757 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z4656,(R Z7749 u28 28),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1819,Z5290,Z1819,Z1819⟩,⟨(R u114 Z2695 114),(R (R Z5849 u117 117) u127 127),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3809,(R Z6869 u68 68),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4140 u84 84),Z7096,(R u65 Z67 65)⟩,⟨Z1106,Z4981,Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z5435,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3105 108),Z6352,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4308 u90 90),Z7278,(R u16 (R u7 Z336 7) 16)⟩,⟨Z1375,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z5568 u93 93) u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3425,Z6636,Z3425,Z3425⟩⟩,⟨⟨Z625,Z4484,Z7599,Z625⟩,⟨(R Z1658 u80 80),(R Z5196 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u114 Z2592 114),(R Z5707 u127 127),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3651,(R Z6799 u68 68),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),(R Z4708 u127 127),Z7798,(R u65 Z854 65)⟩,⟨Z1850,(R (R Z5323 u90 90) u117 117),Z1850,Z1850⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z5968 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3860,Z6892,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z194,(R Z4191 u90 90),(R Z7134 u28 28),Z194⟩,⟨(R u7 Z1132 7),Z5005,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,Z5462,Z2067,Z2067⟩,⟨(R u126 Z3197 126),(R Z6445 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4355 u117 117),Z7364,(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5108 u84 84) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2344,Z5598,Z2344,Z2344⟩,⟨Z3505,(R Z6717 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z695,Z4534,(R Z7659 u55 55),Z695⟩,⟨Z1706,(R Z5222 u93 93),Z1706,Z1706⟩,⟨(R Z2635 u55 55),(R Z5743 u117 117),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3696,(R Z6822 u68 68),Z3696,Z3696⟩⟩,⟨⟨Z941,(R Z4913 u84 84),Z7846,Z941⟩,⟨Z1908,(R Z5347 u90 90),Z1908,Z1908⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z6031,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,⟨Z3882,Z6927,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4076,Z7011,(R u1 Z17 1)⟩,⟨Z1023,(R Z4942 u90 90),Z1023,Z1023⟩,⟨Z1955,(R Z5377 u90 90),Z1955,Z1955⟩,⟨(R u121 Z2959 121),Z6152,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,Z4248,Z7182,Z290⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5047 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5514 u93 93),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩,⟨⟨Z459,(R (R Z4406 u93 93) u117 117),(R Z7512 u28 28),Z459⟩,⟨Z1564,(R Z5138 u84 84),Z1564,Z1564⟩,⟨Z2415,(R Z5646 u127 127),Z2415,Z2415⟩,⟨Z3570,(R Z6743 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),(R Z4586 u127 127),(R Z7733 u28 28),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),Z5258,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2666,Z5818,Z2666,Z2666⟩,⟨Z3760,(R Z6851 u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4120 u127 127),Z7054,(R u65 Z33 65)⟩,⟨Z1082,(R Z4966 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z6245,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4283 u90 90),(R Z7255 u28 28),(R u71 Z318 71)⟩,⟨Z1358,(R (R Z5072 u84 84) u127 127),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5541 u93 93) u127 127),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3372,Z6576,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z548 12),Z4452,Z7582,(R u12 Z548 12)⟩,⟨Z1633,(R (R Z5171 u84 84) u127 127),Z1633,Z1633⟩,⟨(R Z2504 u80 80),Z5682,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3616,(R Z6762 u68 68),Z3616,Z3616⟩⟩,⟨⟨Z811,Z4666,(R Z7756 u28 28),Z811⟩,⟨Z1825,Z5305,Z1825,Z1825⟩,⟨Z2729,(R (R Z5871 u117 117) u127 127),Z2729,Z2729⟩,⟨Z3828,(R Z6875 u68 68),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4160 u84 84),Z7104,(R u65 Z71 65)⟩,⟨Z1114,(R Z4987 u117 117),Z1114,Z1114⟩,⟨Z2024,Z5443,Z2024,Z2024⟩,⟨Z3115,Z6380,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z340 7),Z4318,Z7285,(R u7 Z340 7)⟩,⟨Z1379,(R Z5091 u84 84),Z1379,Z1379⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z5580 u93 93) u127 127),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3447,Z6664,Z3447,Z3447⟩⟩,⟨⟨Z647,Z4495,Z7613,Z647⟩,⟨(R u1 Z1669 1),(R Z5201 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u114 Z2602 114),(R Z5713 u117 117),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3661,(R Z6806 u68 68),Z3661,Z3661⟩⟩,⟨⟨Z866,(R (R Z4718 u117 117) u127 127),Z7809,Z866⟩,⟨(R u108 Z1858 108),(R (R Z5328 u90 90) u93 93),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2818 126),(R Z5988 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,Z6896,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4200 u93 93),Z7143,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5011 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R Z5469 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3202 126),(R Z6456 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4367 u127 127),Z7377,(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2377 126),Z5606,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,(R (R Z6721 u28 28) u68 68),Z3517,Z3517⟩⟩,⟨⟨(R Z701 u80 80),(R Z4540 u117 117),Z7675,(R Z701 u80 80)⟩,⟨(R Z1735 u50 50),(R Z5233 u93 93),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2645,(R (R Z5749 u117 117) u127 127),Z2645,Z2645⟩,⟨Z3712,(R Z6832 u68 68),Z3712,Z3712⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z4919 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1922 u117 117),(R Z5352 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2936 57),(R Z6064 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3886,Z6957,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,Z7037,(R u65 Z21 65)⟩,⟨Z1041,(R (R Z4948 u90 90) u117 117),Z1041,Z1041⟩,⟨Z1963,(R Z5390 u90 90),Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z6184,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R (R Z4258 u90 90) u93 93),(R Z7217 u28 28),Z294⟩,⟨(R u57 Z1242 57),(R Z5056 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2166 108),(R Z5521 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3325,(R Z6536 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z488 u76 76),(R Z4414 u93 93),Z7520,(R Z488 u76 76)⟩,⟨Z1577,(R Z5146 u84 84),Z1577,Z1577⟩,⟨(R u107 Z2432 107),Z5653,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3579,(R Z6748 u68 68),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),Z4631,(R Z7739 u28 28),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),Z5266,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2674,Z5830,Z2674,Z2674⟩,⟨Z3786,(R Z6857 u68 68),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4125 u84 84) u90 90),Z7059,(R u1 Z38 1)⟩,⟨Z1089,(R Z4971 u93 93),Z1089,Z1089⟩,⟨(R u7 Z1992 7),(R Z5419 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z6256 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4294 u90 90),Z7265,(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R (R Z5076 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2230 107),(R Z5549 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3378,Z6584,Z3378,Z3378⟩⟩,⟨⟨Z606,Z4462,(R Z7588 u28 28),Z606⟩,⟨Z1641,(R (R Z5177 u84 84) u127 127),Z1641,Z1641⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5688,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3632,(R Z6772 u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z830 1),(R Z4672 u127 127),(R (R Z7762 u28 28) u55 55),(R u1 Z830 1)⟩,⟨Z1834,(R (R Z5313 u90 90) u93 93),Z1834,Z1834⟩,⟨(R Z2743 u55 55),(R Z5950 u55 55),(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨Z3832,(R (R Z6883 u55 55) u68 68),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),Z7122,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,Z4992,Z1119,Z1119⟩,⟨Z2041,Z5449,Z2041,Z2041⟩,⟨Z3124,Z6404,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z344 7),Z4330,Z7314,(R u7 Z344 7)⟩,⟨Z1387,(R Z5097 u84 84),Z1387,Z1387⟩,⟨(R Z2316 u46 46),Z5587,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3469,Z6681,Z3469,Z3469⟩⟩,⟨⟨Z652,Z4506,(R Z7632 u55 55),Z652⟩,⟨(R u65 Z1689 65),Z5209,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z5727,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3671,(R Z6811 u68 68),Z3671,Z3671⟩⟩,⟨⟨(R u114 Z897 114),(R Z4732 u127 127),Z7818,(R u114 Z897 114)⟩,⟨Z1876,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1876,Z1876⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6004 u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3874,Z6909,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4208,Z7152,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1191 56),(R Z5017 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2089 57),Z5486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),Z6473,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4376 u93 93),(R Z7397 u55 55),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R Z5120 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2386 126),(R Z5613 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R Z6725 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z705,(R Z4551 u127 127),(R Z7689 u28 28),Z705⟩,⟨(R u114 Z1746 114),Z5239,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2651,Z5766,Z2651,Z2651⟩,⟨Z3735,(R (R Z6838 u55 55) u68 68),Z3735,Z3735⟩⟩,⟨⟨Z971,(R Z4923 u93 93),Z971,Z971⟩,⟨Z1928,(R Z5358 u90 90),Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z6081,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4052 u84 84),Z6975,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4060 u90 90),Z6990,(R u1 Z6 1)⟩,⟨Z980,Z4930,Z980,Z980⟩,⟨(R Z1946 u46 46),(R Z5365 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2947 57),Z6108,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z269,Z4227,Z7161,Z269⟩,⟨(R u56 Z1200 56),(R Z5032 u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5504 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3234 u64 64),Z6500,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z440,(R Z4390 u93 93),Z7499,Z440⟩,⟨(R u126 Z1542 126),(R Z5128 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2394 126),(R Z5628 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R Z6735 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),Z4570,Z7702,(R u7 Z716 7)⟩,⟨(R u114 Z1755 114),Z5248,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2658,(R Z5773 u127 127),Z2658,Z2658⟩,⟨Z3750,(R (R Z6843 u28 28) u68 68),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4104,(R Z7043 u28 28),(R u65 Z26 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4955,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1971,(R Z5398 u90 90),Z1971,Z1971⟩,⟨Z3018,Z6208,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),(R Z4264 u90 90),(R Z7238 u28 28),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5062 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),(R Z5530 u93 93),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3337,(R Z6548 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z496 12),Z4422,(R Z7529 u28 28),(R u12 Z496 12)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5153 u84 84) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u16 Z2463 16),(R Z5662 u127 127),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3595,(R (R Z6754 u28 28) u68 68),Z3595,Z3595⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z4644,(R Z7745 u28 28),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u107 Z1808 107),Z5275,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2685 56),Z5845,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3805,(R Z6864 u68 68),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4136 u84 84) u93 93),Z7084,(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),(R (R Z4978 u93 93) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),(R Z5429 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6276,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4300 u90 90) u117 117),Z7273,(R (R u71 Z333 71) u87 87)⟩,⟨Z1372,(R (R Z5083 u84 84) u90 90),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5564 u93 93),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3386,Z6612,Z3386,Z3386⟩⟩,⟨⟨Z620,Z4474,(R Z7594 u28 28),Z620⟩,⟨(R Z1655 u80 80),(R (R Z5192 u84 84) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u114 Z2587 114),(R Z5701 u127 127),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3645,(R Z6794 u68 68),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),Z4703,Z7777,(R u65 Z849 65)⟩,⟨(R u108 Z1846 108),(R Z5319 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2780 62),(R Z5961 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,Z6889,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4184 u84 84),(R Z7130 u28 28),(R u12 Z156 12)⟩,⟨Z1126,Z5000,Z1126,Z1126⟩,⟨Z2048,Z5456,Z2048,Z2048⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6428,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,Z4352,Z7347,Z387⟩,⟨Z1392,(R (R Z5103 u84 84) u93 93),Z1392,Z1392⟩,⟨Z2336,(R Z5594 u117 117),Z2336,Z2336⟩,⟨Z3500,(R Z6713 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4526,(R Z7650 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5218 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,(R Z5734 u117 117),Z2629,Z2629⟩,⟨Z3689,(R (R Z6817 u55 55) u68 68),Z3689,Z3689⟩⟩,⟨⟨Z932,(R Z4909 u84 84),Z7834,Z932⟩,⟨Z1898,(R Z5342 u90 90),Z1898,Z1898⟩,⟨(R u56 Z2897 56),(R Z6024 u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3879,Z6923,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4071,(R Z6996 u28 28),(R u1 Z14 1)⟩,⟨Z989,(R Z4939 u90 90),Z989,Z989⟩,⟨Z1951,(R (R Z5372 u90 90) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z6132 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,(R Z4240 u117 117),Z7170,Z287⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5038 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 Z2128 121),(R Z5510 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6512,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4402 u93 93),Z7506,(R u12 Z453 12)⟩,⟨Z1557,(R (R Z5134 u84 84) u117 117),Z1557,Z1557⟩,⟨Z2404,Z5636,Z2404,Z2404⟩,⟨Z3566,(R Z6740 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),Z4582,Z7721,(R u7 Z723 7)⟩,⟨Z1760,(R Z5254 u117 117),Z1760,Z1760⟩,⟨Z2663,(R Z5784 u117 117),Z2663,Z2663⟩,⟨Z3756,(R Z6848 u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4115,Z7048,(R u65 Z30 65)⟩,⟨Z1077,Z4961,Z1077,Z1077⟩,⟨Z1975,(R (R Z5408 u90 90) u117 117),Z1975,Z1975⟩,⟨(R u57 Z3029 57),(R Z6232 u55 55),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u90 90),(R Z7250 u28 28),(R u7 Z315 7)⟩,⟨(R Z1312 u28 28),(R Z5068 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5535 u93 93),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3352,(R Z6560 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z538 107),Z4444,(R Z7568 u28 28),(R u107 Z538 107)⟩,⟨Z1606,(R Z5167 u84 84),Z1606,Z1606⟩,⟨(R u108 Z2486 108),(R Z5668 u117 117),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3611,(R Z6758 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z4658 u117 117),(R Z7752 u28 28),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1821,(R Z5291 u127 127),Z1821,Z1821⟩,⟨Z2700,(R Z5852 u127 127),Z2700,Z2700⟩,⟨Z3823,(R Z6871 u68 68),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u84 84),(R Z7097 u28 28),(R u65 Z68 65)⟩,⟨Z1108,Z4983,Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z5436,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,Z6360,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4310 u90 90) u127 127),Z7280,(R u7 Z337 7)⟩,⟨Z1376,(R (R Z5088 u84 84) u93 93),Z1376,Z1376⟩,⟨(R u108 Z2279 108),(R Z5570 u93 93),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3427,Z6644,Z3427,Z3427⟩⟩,⟨⟨Z629,Z4486,Z7605,Z629⟩,⟨Z1659,(R Z5197 u90 90),Z1659,Z1659⟩,⟨(R u114 Z2596 114),Z5709,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3653,(R Z6800 u68 68),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z856 65),(R Z4713 u117 117),Z7801,(R u65 Z856 65)⟩,⟨(R u108 Z1852 108),(R Z5325 u90 90),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u62 Z2792 62),(R Z5976 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3861,Z6893,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4192 u90 90),(R Z7135 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5007,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),Z5465,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6448 u55 55),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4356 u117 117),Z7367,(R u1 Z404 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5110 u84 84) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2345,Z5600,Z2345,Z2345⟩,⟨Z3509,(R Z6718 u68 68),Z3509,Z3509⟩⟩,⟨⟨Z696,Z4535,Z7661,Z696⟩,⟨Z1712,(R Z5223 u93 93),Z1712,Z1712⟩,⟨Z2640,Z5745,Z2640,Z2640⟩,⟨Z3707,(R Z6823 u68 68),Z3707,Z3707⟩⟩,⟨⟨Z942,(R Z4914 u84 84),(R Z7848 u55 55),Z942⟩,⟨Z1919,(R (R Z5348 u90 90) u117 117),Z1919,Z1919⟩,⟨(R (R u56 Z2904 56) u64 64),Z6032,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3883,Z6948,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4079,Z7016,(R u1 Z18 1)⟩,⟨Z1030,(R Z4944 u90 90),Z1030,Z1030⟩,⟨Z1957,(R (R Z5378 u90 90) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2960 121),(R Z6168 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z291,(R Z4251 u127 127),Z7185,Z291⟩,⟨(R (R Z1234 u84 84) u120 120),Z5049,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2161 u46 46),(R (R Z5517 u93 93) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,Z6525,Z3319,Z3319⟩⟩,⟨⟨Z473,(R (R Z4407 u93 93) u117 117),Z7513,Z473⟩,⟨Z1566,(R Z5140 u84 84),Z1566,Z1566⟩,⟨Z2417,(R Z5648 u117 117),Z2417,Z2417⟩,⟨Z3572,(R Z6745 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R Z4587 u127 127),(R Z7734 u28 28),(R u71 Z746 71)⟩,⟨Z1788,Z5260,Z1788,Z1788⟩,⟨(R u56 Z2671 56),(R Z5819 u117 117),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3762,(R Z6854 u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4121 u84 84),Z7055,(R u65 Z34 65)⟩,⟨Z1083,(R Z4967 u93 93),Z1083,Z1083⟩,⟨(R u7 Z1984 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6248,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4284 u90 90),(R (R Z7256 u28 28) u55 55),(R u71 Z319 71)⟩,⟨Z1360,(R (R Z5073 u84 84) u90 90),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5543 u93 93),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3373,Z6577,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4455 u117 117),Z7583,(R u16 (R u12 Z551 12) 16)⟩,⟨Z1634,(R Z5173 u84 84),Z1634,Z1634⟩,⟨Z2507,(R Z5683 u117 117),Z2507,Z2507⟩,⟨Z3617,(R (R Z6769 u28 28) u68 68),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z814 1),Z4667,(R Z7757 u28 28),(R u1 Z814 1)⟩,⟨Z1828,(R Z5308 u117 117),Z1828,Z1828⟩,⟨Z2738,(R Z5874 u68 68),Z2738,Z2738⟩,⟨Z3829,(R Z6876 u68 68),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),Z7105,Z88⟩,⟨Z1115,Z4989,Z1115,Z1115⟩,⟨Z2030,Z5444,Z2030,Z2030⟩,⟨(R u108 Z3116 108),Z6384,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z341 7),Z4322,Z7290,(R u7 Z341 7)⟩,⟨Z1381,(R Z5092 u84 84),Z1381,Z1381⟩,⟨Z2295,(R (R Z5582 u93 93) u117 117),Z2295,Z2295⟩,⟨Z3449,Z6668,Z3449,Z3449⟩⟩,⟨⟨(R Z649 u93 93),Z4496,Z7620,(R Z649 u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5204 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2605 114),Z5715,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3663,(R Z6807 u68 68),Z3663,Z3663⟩⟩,⟨⟨Z875,(R (R Z4719 u117 117) u127 127),Z7810,Z875⟩,⟨(R u108 Z1861 108),(R (R Z5329 u90 90) u93 93),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5992 u28 28) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3866,Z6898,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4201,Z7145,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5013,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),(R Z5472 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3203 126),Z6460,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4371 u93 93),Z7383,(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5115 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z5609,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,(R Z6722 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R Z702 u80 80),Z4546,Z7676,(R Z702 u80 80)⟩,⟨(R u114 Z1741 114),(R (R Z5234 u93 93) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2646,(R Z5752 u127 127),Z2646,Z2646⟩,⟨Z3713,(R Z6833 u68 68),Z3713,Z3713⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z4920 u84 84) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1923 u117 117),(R Z5353 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2938 57),Z6068,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3918 u93 93),(R Z6961 u28 28),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,Z7039,(R u65 Z22 65)⟩,⟨Z1044,(R Z4950 u90 90),Z1044,Z1044⟩,⟨Z1965,(R Z5392 u90 90),Z1965,Z1965⟩,⟨(R (R u121 Z2964 121) u122 122),Z6188,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z295,(R (R Z4259 u90 90) u93 93),Z7221,Z295⟩,⟨(R u57 Z1244 57),(R (R Z5057 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2167,(R Z5524 u93 93),Z2167,Z2167⟩,⟨Z3326,(R Z6539 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4415 u93 93),(R Z7521 u55 55),(R (R Z489 u76 76) u90 90)⟩,⟨Z1578,(R (R Z5147 u84 84) u127 127),Z1578,Z1578⟩,⟨(R u107 Z2438 107),Z5655,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3589,(R Z6750 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R Z754 u80 80),Z4632,(R (R Z7740 u28 28) u55 55),(R Z754 u80 80)⟩,⟨(R u107 Z1796 107),(R Z5267 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2675,(R Z5831 u127 127),Z2675,Z2675⟩,⟨Z3787,(R Z6858 u68 68),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4126 u84 84) u90 90),Z7061,(R u1 Z39 1)⟩,⟨Z1095,(R Z4972 u93 93),Z1095,Z1095⟩,⟨(R u7 Z1995 7),(R Z5421 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6260,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4295 u90 90),Z7266,(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R (R Z5077 u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2233 107),(R (R Z5550 u93 93) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3380,Z6592,Z3380,Z3380⟩⟩,⟨⟨Z609,Z4464,(R Z7589 u28 28),Z609⟩,⟨Z1643,(R (R Z5183 u84 84) u117 117),Z1643,Z1643⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z5689 u117 117),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3633,(R Z6773 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),(R Z4694 u117 117),(R (R Z7768 u28 28) u55 55),(R u65 Z840 65)⟩,⟨Z1837,(R Z5314 u90 90),Z1837,Z1837⟩,⟨Z2744,(R Z5956 u68 68),Z2744,Z2744⟩,⟨Z3833,Z6884,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4174 u84 84) u117 117),Z7123,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z4994,Z1121,Z1121⟩,⟨(R u56 Z2042 56),(R Z5450 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6408,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4332,(R Z7322 u28 28),(R u71 Z363 71)⟩,⟨Z1388,(R (R Z5098 u84 84) u117 117),Z1388,Z1388⟩,⟨(R Z2318 u46 46),Z5588,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3472,(R Z6685 u55 55),Z3472,Z3472⟩⟩,⟨⟨(R u16 Z653 16),Z4508,Z7636,(R u16 Z653 16)⟩,⟨(R u65 Z1692 65),Z5210,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z5728 u117 117),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3672,(R Z6812 u68 68),Z3672,Z3672⟩⟩,⟨⟨(R u114 Z909 114),(R (R Z4905 u84 84) u90 90),Z7820,(R u114 Z909 114)⟩,⟨Z1879,(R (R Z5338 u90 90) u93 93),Z1879,Z1879⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6008 u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3875,Z6911,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z247,Z4212,Z7153,Z247⟩,⟨Z1193,Z5019,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5487 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6476,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4379 u93 93),Z7490,(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R (R Z5123 u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2388 126),Z5615,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3527,(R Z6726 u68 68),Z3527,Z3527⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4558,(R Z7690 u28 28),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1749,(R Z5243 u117 117),Z1749,Z1749⟩,⟨Z2652,(R Z5767 u127 127),Z2652,Z2652⟩,⟨Z3737,(R (R Z6839 u28 28) u68 68),Z3737,Z3737⟩⟩,⟨⟨Z973,Z4925,Z973,Z973⟩,⟨Z1931,(R (R Z5359 u90 90) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2943 57),Z6084,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4055,Z6976,Z4055,Z4055⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,(R Z6993 u28 28),(R u1 Z7 1)⟩,⟨Z982,(R Z4933 u117 117),Z982,Z982⟩,⟨(R Z1948 u46 46),(R Z5366 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2948 57),Z6120,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z270,Z4228,(R Z7162 u55 55),Z270⟩,⟨(R u56 Z1201 56),Z5034,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5505 u117 117) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3235 u55 55) u64 64),Z6508,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z446,(R Z4391 u93 93),(R Z7500 u55 55),Z446⟩,⟨(R u126 Z1546 126),(R Z5130 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2396,Z5630,Z2396,Z2396⟩,⟨Z3546,(R Z6737 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),Z4571,Z7703,(R u7 Z719 7)⟩,⟨Z1756,Z5250,Z1756,Z1756⟩,⟨Z2660,(R Z5779 u117 117),Z2660,Z2660⟩,⟨Z3752,(R (R Z6845 u28 28) u68 68),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4107 u117 117),Z7045,(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4956,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1972,(R (R Z5399 u90 90) u117 117),Z1972,Z1972⟩,⟨(R u57 Z3019 57),Z6212,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4266 u90 90),Z7242,(R u7 Z306 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5063 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2187 u122 122),(R (R Z5531 u93 93) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3339,(R Z6549 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z499 12),Z4427,(R (R Z7530 u28 28) u55 55),(R u12 Z499 12)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5155 u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5664,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3596,(R Z6755 u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u16 Z773 16),Z4654,(R Z7746 u28 28),(R u16 Z773 16)⟩,⟨Z1814,Z5285,Z1814,Z1814⟩,⟨Z2686,(R Z5846 u127 127),Z2686,Z2686⟩,⟨Z3806,(R Z6867 u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4138 u84 84),Z7090,(R u1 Z45 1)⟩,⟨Z1103,Z4979,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5431,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6284,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z334,(R Z4306 u90 90),Z7275,Z334⟩,⟨Z1373,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z5565 u93 93) u127 127),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3388,(R Z6628 u55 55),Z3388,Z3388⟩⟩,⟨⟨Z621,Z4476,(R Z7595 u28 28),Z621⟩,⟨(R Z1656 u80 80),(R Z5193 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u114 Z2589 114),(R Z5703 u117 117),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3647,(R Z6795 u68 68),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),Z4704,Z7782,(R u65 Z851 65)⟩,⟨Z1847,(R Z5320 u90 90),Z1847,Z1847⟩,⟨(R u62 Z2781 62),(R Z5963 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3858,Z6890,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4187 u84 84) u127 127),(R Z7131 u28 28),(R u12 Z161 12)⟩,⟨Z1127,(R Z5001 u127 127),Z1127,Z1127⟩,⟨(R u56 Z2049 56),Z5457,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6432,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4353 u117 117),(R Z7356 u28 28),(R u1 Z389 1)⟩,⟨Z1393,(R (R Z5105 u84 84) u93 93),Z1393,Z1393⟩,⟨Z2339,Z5596,Z2339,Z2339⟩,⟨Z3501,(R Z6714 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z683,Z4527,(R (R Z7651 u28 28) u55 55),Z683⟩,⟨(R u65 Z1701 65),Z5220,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,Z5736,Z2633,Z2633⟩,⟨Z3690,(R Z6818 u68 68),Z3690,Z3690⟩⟩,⟨⟨Z938,(R Z4910 u84 84),Z7835,Z938⟩,⟨Z1899,(R Z5344 u90 90),Z1899,Z1899⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R Z6028 u55 55) u68 68),(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,⟨Z3880,Z6925,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4072,(R Z6999 u28 28),(R u1 Z15 1)⟩,⟨(R Z992 u28 28),(R Z4940 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1953,(R Z5374 u90 90),Z1953,Z1953⟩,⟨(R u121 Z2957 121),Z6136,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z288,Z4245,Z7176,Z288⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5040,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2136,(R Z5511 u93 93),Z2136,Z2136⟩,⟨(R (R Z3315 u120 120) u127 127),Z6513,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4403 u93 93),Z7507,(R u12 Z456 12)⟩,⟨Z1560,(R Z5136 u84 84),Z1560,Z1560⟩,⟨Z2405,(R Z5637 u127 127),Z2405,Z2405⟩,⟨Z3568,(R Z6741 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z725 7),Z4583,Z7725,(R u7 Z725 7)⟩,⟨Z1765,Z5256,Z1765,Z1765⟩,⟨Z2664,(R (R Z5785 u117 117) u127 127),Z2664,Z2664⟩,⟨Z3758,(R Z6849 u68 68),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,Z7050,(R u65 Z31 65)⟩,⟨Z1079,(R Z4962 u117 117),Z1079,Z1079⟩,⟨Z1976,(R Z5410 u90 90),Z1976,Z1976⟩,⟨(R u57 Z3031 57),Z6240,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4276 u90 90),(R Z7251 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5069 u84 84) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z5538 u93 93) u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3353,(R (R Z6565 u28 28) u55 55),Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),Z4450,Z7572,(R Z540 u76 76)⟩,⟨(R u16 Z1614 16),(R (R Z5168 u84 84) u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u108 Z2491 108),Z5670,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3613,(R Z6759 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4659 u117 117),(R (R Z7753 u28 28) u55 55),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1822,(R Z5294 u117 117),Z1822,Z1822⟩,⟨(R u114 Z2706 114),(R Z5864 u117 117),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3826,(R Z6872 u68 68),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4150 u84 84),Z7101,(R u65 Z69 65)⟩,⟨Z1110,Z4984,Z1110,Z1110⟩,⟨(R u71 Z2022 71),(R Z5439 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u108 Z3107 108),Z6368,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4311 u90 90) u127 127),Z7281,(R u7 Z338 7)⟩,⟨Z1377,(R Z5089 u84 84),Z1377,Z1377⟩,⟨(R u108 Z2280 108),(R (R Z5571 u93 93) u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3443,(R Z6652 u55 55),Z3443,Z3443⟩⟩,⟨⟨Z632,Z4488,Z7607,Z632⟩,⟨(R u1 Z1663 1),(R Z5198 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2598 114),Z5710,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3656,(R Z6804 u68 68),Z3656,Z3656⟩⟩,⟨⟨Z859,(R Z4715 u117 117),Z7803,Z859⟩,⟨(R u108 Z1855 108),(R (R Z5326 u90 90) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z5980 u68 68),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3862,Z6894,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4196,(R (R Z7136 u28 28) u55 55),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5008 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,Z5466,Z2078,Z2078⟩,⟨(R u126 Z3199 126),Z6452,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4362,Z7372,(R u1 Z405 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2346,Z5601,Z2346,Z2346⟩,⟨Z3512,(R Z6719 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R Z699 u80 80),Z4536,Z7667,(R Z699 u80 80)⟩,⟨Z1723,(R Z5228 u93 93),Z1723,Z1723⟩,⟨Z2642,(R Z5746 u127 127),Z2642,Z2642⟩,⟨Z3708,(R (R Z6829 u28 28) u68 68),Z3708,Z3708⟩⟩,⟨⟨Z943,(R Z4916 u84 84),(R Z7852 u55 55),Z943⟩,⟨(R Z1920 u117 117),(R Z5350 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2933 57),Z6052,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3884,Z6952,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,Z7024,(R u65 Z19 65)⟩,⟨Z1032,(R Z4945 u90 90),Z1032,Z1032⟩,⟨Z1961,(R Z5380 u90 90),Z1961,Z1961⟩,⟨(R u121 Z2961 121),Z6172,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R Z4254 u90 90),Z7204,Z292⟩,⟨Z1235,(R Z5052 u117 117),Z1235,Z1235⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5519 u93 93),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3322,(R Z6529 u55 55),Z3322,Z3322⟩⟩,⟨⟨Z484,(R (R Z4408 u93 93) u117 117),Z7515,Z484⟩,⟨Z1568,(R Z5141 u84 84),Z1568,Z1568⟩,⟨(R Z2423 u43 43),(R (R Z5649 u117 117) u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3574,(R Z6746 u68 68),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),Z4623,(R Z7735 u28 28),(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),Z5261,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2672 56),Z5821,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3763,(R (R Z6855 u55 55) u68 68),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,(R Z4123 u84 84),Z7056,Z35⟩,⟨Z1086,(R Z4968 u93 93),Z1086,Z1086⟩,⟨(R u7 Z1986 7),(R (R Z5417 u90 90) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z6252,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4286 u90 90),Z7259,(R u71 Z320 71)⟩,⟨Z1361,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5544 u93 93),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3375,Z6579,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4456 u117 117),Z7586,(R u16 (R u12 Z557 12) 16)⟩,⟨Z1637,(R (R Z5174 u84 84) u117 117),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z5685,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z6770 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),(R Z4670 u127 127),(R Z7760 u28 28),(R u1 Z817 1)⟩,⟨Z1830,(R (R Z5309 u117 117) u127 127),Z1830,Z1830⟩,⟨(R Z2740 u55 55),Z5926,(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3830,(R (R Z6877 u55 55) u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4163 u84 84),Z7112,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R Z4990 u127 127),Z1116,Z1116⟩,⟨(R u56 Z2033 56),Z5446,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u108 Z3117 108),Z6392,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4324,(R Z7292 u55 55),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1384,(R Z5094 u84 84),Z1384,Z1384⟩,⟨Z2308,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2308,Z2308⟩,⟨Z3456,(R Z6672 u55 55),Z3456,Z3456⟩⟩,⟨⟨(R Z650 u93 93),(R Z4499 u117 117),Z7625,(R Z650 u93 93)⟩,⟨(R u1 Z1674 1),(R Z5206 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z5716 u127 127),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3666,(R (R Z6808 u28 28) u68 68),Z3666,Z3666⟩⟩,⟨⟨Z878,(R Z4730 u127 127),Z7815,Z878⟩,⟨(R Z1867 u68 68),(R (R Z5330 u90 90) u93 93),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z5996 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3868,Z6899,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4203,Z7146,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z5014,Z1182,Z1182⟩,⟨(R Z2082 u120 120),Z5481,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3207 126),Z6468,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4372 u93 93),Z7385,(R u65 Z422 65)⟩,⟨Z1461,(R Z5117 u84 84),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z5610,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,(R Z6723 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z703,Z4547,Z7680,Z703⟩,⟨Z1743,Z5235,Z1743,Z1743⟩,⟨Z2647,Z5763,Z2647,Z2647⟩,⟨Z3715,(R Z6834 u68 68),Z3715,Z3715⟩⟩,⟨⟨(R Z967 u84 84),(R Z4921 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R Z5355 u90 90),Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z6076,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3947,Z6965,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,Z7040,(R u65 Z23 65)⟩,⟨Z1046,(R (R Z4951 u90 90) u127 127),Z1046,Z1046⟩,⟨Z1966,(R (R Z5393 u90 90) u117 117),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6195 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,(R (R Z4260 u90 90) u93 93),Z7222,Z296⟩,⟨(R u57 Z1245 57),(R Z5058 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2171,(R Z5525 u93 93),Z2171,Z2171⟩,⟨Z3328,(R Z6544 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4416 u93 93),(R Z7522 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1579,(R Z5149 u84 84),Z1579,Z1579⟩,⟨(R u107 Z2440 107),Z5658,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3591,(R Z6751 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z4636 u117 117),(R Z7741 u28 28),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1797,Z5269,Z1797,Z1797⟩,⟨Z2676,(R Z5833 u117 117),Z2676,Z2676⟩,⟨Z3789,(R Z6860 u68 68),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4127 u84 84) u90 90),Z7062,(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R Z4974 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2007 71),(R Z5423 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6264,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z4296 u90 90),Z7267,(R u71 Z327 71)⟩,⟨Z1368,(R (R Z5078 u84 84) u90 90),Z1368,Z1368⟩,⟨(R u107 Z2241 107),(R Z5559 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3382,Z6596,Z3382,Z3382⟩⟩,⟨⟨Z612,(R Z4466 u127 127),(R Z7590 u28 28),Z612⟩,⟨Z1650,(R (R Z5186 u84 84) u127 127),Z1650,Z1650⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5691,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3641,(R Z6774 u68 68),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z843 65),(R Z4695 u117 117),Z7769,(R u65 Z843 65)⟩,⟨(R Z1839 u44 44),(R Z5315 u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2745 u55 55),(R Z5957 u68 68),(R Z2745 u55 55),(R Z2745 u55 55)⟩,⟨Z3835,Z6885,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4176 u84 84) u117 117),Z7126,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,Z4995,Z1123,Z1123⟩,⟨(R u56 Z2044 56),Z5452,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4340,Z7326,(R u71 Z364 71)⟩,⟨Z1389,(R Z5100 u84 84),Z1389,Z1389⟩,⟨(R Z2319 u46 46),Z5590,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3488,(R Z6688 u55 55),Z3488,Z3488⟩⟩,⟨⟨(R u16 Z654 16),(R Z4510 u127 127),Z7637,(R u16 Z654 16)⟩,⟨(R u65 Z1694 65),Z5211,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2612 114) u122 122),Z5730,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3674,(R Z6813 u68 68),Z3674,Z3674⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4906 u84 84),(R Z7822 u55 55),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1885,Z1885⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6009 u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3876,Z6912,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z265,Z4216,Z7156,Z265⟩,⟨(R u56 Z1195 56),(R Z5020 u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2115 121),(R Z5490 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3230,Z6484,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z430 65),(R Z4382 u93 93),(R Z7491 u28 28),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z5125 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2390 126),(R Z5616 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,(R Z6731 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4559,(R Z7691 u28 28),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u114 Z1750 114),Z5245,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2655,Z5769,Z2655,Z2655⟩,⟨Z3738,(R (R Z6840 u28 28) u68 68),Z3738,Z3738⟩⟩,⟨⟨Z974,Z4926,Z974,Z974⟩,⟨Z1934,(R Z5361 u90 90),Z1934,Z1934⟩,⟨(R u57 Z2944 57),Z6092,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4056,Z6980,Z4056,Z4056⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35960 ok35960)
