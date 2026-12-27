import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s28699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85767678558219) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 119859250413626) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 1130534359360454692) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 828753601236353050) (lf 958547) (lf 958547))) (node (node (lf 81000834017453136398098442) (lf 1008911876090232843) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 7527172404258653405242) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322191048) (lf 1103509465343000646) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105565) (lf 882806693175001126) (lf 2105565) (lf 2105565))) (node (node (lf 1220629) (lf 7527109337371195686940) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 1117015860944044116) (lf 12953559227) (lf 12953559227)) (node (lf 14832738461) (lf 7305676342096147333132) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 972885284000301124) (lf 3244321) (lf 3244321))) (node (node (lf 8117288054694580748428) (lf 1116987273641639980) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907571876035) (lf 1103500665894404116) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 7305703368091958116372) (lf 131407143297191) (lf 131407143297191)) (lf 3424597))) (node (node (node (lf 1204363) (lf 1116987273641295879) (lf 1204363) (lf 1204363)) (node (lf 162734700544036) (lf 112163608428616) (lf 162734700544036) (lf 162734700544036)) (node (lf 114912724082885) (lf 1130512369530224682) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 7305703374689027883040) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 5772050443) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 1008911876090396736) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 5682263784414951669772) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 8560226090190170095654) (lf 3162371) (lf 3162371))) (node (node (lf 10604437650) (lf 1008892084881113116) (lf 10604437650) (lf 10604437650)) (node (lf 105565935583390) (lf 136347495776342) (lf 105565935583390) (lf 105565935583390)) (node (lf 141302345375905) (lf 1044936278015803404) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391797) (lf 7674728344649111994430) (lf 3391797) (lf 3391797))) (node (node (lf 10805829787) (lf 704564) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 1103490770423824406) (lf 56630687899719) (lf 56630687899719)) (node (lf 860261) (lf 7969876226739257507860) (lf 860261) (lf 860261)) (lf 3342687))) (node (node (node (lf 1351813) (lf 13422362631) (lf 1351813) (lf 1351813)) (node (lf 837764100167843978) (lf 704596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465227) (lf 1130534360165761072) (lf 5436465227) (lf 5436465227)) (node (lf 991351) (lf 7674728328156437577760) (lf 991351) (lf 991351))) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 109956934828104) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 7305586270103599759372) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 891813893100847152) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 1008900880973856812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7121298999747529801888) (lf 138004682154094) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007331) (lf 8781559983183671934988) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 8560226106682844512324) (lf 3473729) (lf 3473729))) (node (node (lf 123705863954589) (lf 1008916274136809524) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933703852103) (lf 1130507970409906202) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 7969786155846221561878) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375473))) (node (node (node (lf 106507) (lf 16644137080) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 14630600794) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656582) (lf 1103500668712976446) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303956185273) (lf 8560081973902582349860) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879587985) (lf 8412490002516081475612) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 981896874993303628) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007624) (lf 7010483400919983849484) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277079) (lf 8781560002974881234992) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 7527136367765052981292) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1130517865075179532) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 7010483405318030360596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 8781695132953935151192) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 7114244148) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1130514567882424352) (lf 14027399365) (lf 14027399365)) (node (lf 16040902862) (lf 8560181045397803286550) (lf 16040902862) (lf 16040902862)) (lf 3375485)))) (node (node (node (node (lf 155655) (lf 1026906483658555403) (lf 155655) (lf 155655)) (node (lf 125355869642884) (lf 12483117114) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300426) (lf 134702523793446) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811091) (lf 936849887898239002) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 109956800512011) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 981886979388653626) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 1130522267282505802) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007229) (lf 972878685722574886) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122309) (lf 864776895999770652) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559197) (lf 136347495776340) (lf 12953559197) (lf 12953559197)) (node (lf 745559) (lf 828759097855049740) (lf 745559) (lf 745559)) (node (lf 3260711) (lf 972886383511928902) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 8486511174787770613804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571875973) (lf 1130534358286712852) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076843046387410583718) (lf 855785094202769428) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178841))) (node (node (node (lf 1597587) (lf 102258474123275) (lf 1597587) (lf 1597587)) (node (lf 25841543503907) (lf 123158724870216) (lf 25841543503907) (lf 25841543503907)) (node (lf 121509793849485) (lf 1130534359763107882) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 8781442900588476366880) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 136348770959444) (lf 647199) (lf 647199)) (node (lf 4362477613) (lf 1035933474257289280) (lf 4362477613) (lf 4362477613)) (node (lf 12544308434414017740820) (lf 6272559594774731063308) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 8560081977201117233194) (lf 3227907) (lf 3227907))) (node (node (lf 1515671) (lf 8265123215508996046876) (lf 1515671) (lf 1515671)) (node (lf 1581121) (lf 9150612001129799385178) (lf 1581121) (lf 1581121)) (node (lf 1153045214430625952) (lf 7969849200743446724620) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3359035) (lf 8560181067388035842110) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 15435874356) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 1130517865746268182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 860233) (lf 7969930269934786052116) (lf 860233) (lf 860233)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 13690830859) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 15435874388) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 134703463465030) (lf 5302214727) (lf 5302214727)) (node (lf 974935) (lf 7969885240535582031904) (lf 974935) (lf 974935))) (node (node (lf 3288473613) (lf 123152416636939) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 981894675970048072) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882121) (lf 6125012663782550487052) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 1071957878195994672) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 105564659515436) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933327044768) (lf 1130488178260787212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134604255219359170628) (lf 7305586274501646270484) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3178821) (lf 8781560015069509140550) (lf 3178821) (lf 3178821))) (node (node (lf 12953329821) (lf 1008918473160097844) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874309) (lf 1130531060154433562) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 882806692101259286) (lf 15906676941) (lf 15906676941)) (lf 3482023))) (node (node (node (lf 1155211) (lf 102260353220619) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 15033253984) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 1130534361105285182) (lf 6510223439) (lf 6510223439)) (node (lf 9445854497302812229816) (lf 972878685588357156) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1543675923) (lf 85767544537116) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814563866) (lf 1026932872340865100) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 8560009903114404757516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 8560262124484747264048) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305635340) (lf 8412580083304722071596) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 1130488178797658132) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 8560009907512451268628) (lf 61029942616103) (lf 61029942616103)) (lf 3342667)) (node (node (lf 12013887651) (lf 119853881704500) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 1130522264463933472) (lf 14564335817) (lf 14564335817)) (node (lf 131407076245678) (lf 8560226081394077073430) (lf 131407076245678) (lf 131407076245678)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 1116978477548142599) (lf 286739) (lf 286739)) (node (lf 126455515504802) (lf 12885590080) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921925) (lf 1130514568285077542) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 7305649331493499338784) (lf 2023669) (lf 2023669))) (node (node (lf 112711552966797) (lf 112155958018059) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 8486484160886587736122) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1103509466014089296) (lf 6107603027) (lf 6107603027)) (node (lf 9445858999802391134396) (lf 8560145025396877279270) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10537312403) (lf 900805693018800156) (lf 10537312403) (lf 10537312403)) (node (lf 4362592303) (lf 1117012562409111638) (lf 4362592303) (lf 4362592303)) (node (lf 6510288977) (lf 7674638245168773726220) (lf 6510288977) (lf 6510288977)) (node (lf 3195179) (lf 1044946176573243466) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 9150611975841031946284) (lf 4228128799) (lf 4228128799)) (node (lf 8412634141899923931268) (lf 1103472078725873686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274597) (lf 1071957876316946452) (lf 7047274597) (lf 7047274597)) (lf 3342681))) (node (node (node (lf 1409392645) (lf 123154631229492) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 136352864600136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 1103489672657010736) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 972878685319921696) (lf 2007157) (lf 2007157))) (node (node (lf 1302673) (lf 136348770959446) (lf 1302673) (lf 1302673)) (node (lf 532529) (lf 9150566950839874437184) (lf 532529) (lf 532529)) (node (lf 48934106488855) (lf 7231790286609372577804) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 8560181056392919564330) (lf 3318163) (lf 3318163))) (node (node (lf 1777813) (lf 9150593952646429409308) (lf 1777813) (lf 1777813)) (node (lf 175926222913568) (lf 1035951066711900256) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 7969876222341210996748) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 8560226103384309628990) (lf 3522875) (lf 3522875))) (node (node (lf 35736342732817) (lf 981890277923356724) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035941177416278210) (lf 1130534358420930582) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 136904835899593) (lf 6272586621870053474326) (lf 136904835899593) (lf 136904835899593)) (lf 3408231))) (node (node (node (lf 188423) (lf 14630469643) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 15033172054) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 138002669437008) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 8781587015776552484896) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 1117018061242564708) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 8265123239698251857992) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 7305604284502109274124) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326223) (lf 8560145030894435418160) (lf 3326223) (lf 3326223))) (node (node (lf 120409073901723) (lf 11543429164) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 1130494775330652172) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 828747003763834900) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342661) (lf 8560262136579375169606) (lf 3342661) (lf 3342661))) (node (node (lf 123708011454621) (lf 119852807913524) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502125765) (lf 1130496975696117792) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 1071957876451164182) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 1155085) (lf 1008908580441292858) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 136354743648356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448785) (lf 1103500669115629636) (lf 5436448785) (lf 5436448785)) (node (lf 2056379) (lf 8560172045895129923620) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 123151745466452) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126020867820175514) (lf 7969732107153134878732) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326235) (lf 891817192172601406) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397517) (lf 8265060173910305767468) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 1103478675661520916) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726957799) (lf 7969732111551181389844) (lf 135805726957799) (lf 135805726957799)) (lf 3490125)) (node (node (lf 6778298403) (lf 123152416636980) (lf 6778298403) (lf 6778298403)) (node (lf 1663051) (lf 1103478676735262756) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 8781695096670051434518) (lf 7449747505) (lf 7449747505)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 94563771711499) (lf 1138821) (lf 1138821)) (node (lf 3288653861) (lf 125357211287616) (lf 3288653861) (lf 3288653861)) (node (lf 1495239061920104516) (lf 1130534359494672422) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007219) (lf 7305658338692754096160) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 112157300195339) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 1026922976736215098) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1130534362850115672) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 7969885243834116915238) (lf 17249018081) (lf 17249018081))) (node (node (lf 1252017190627065862) (lf 1026906483659014172) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115691405487) (lf 1117015860944044118) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401054597152) (lf 882806691430170636) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391789) (lf 1044953873154637912) (lf 3391789) (lf 3391789))) (node (node (lf 253979) (lf 12885426228) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 134702523662358) (lf 1630279) (lf 1630279)) (node (lf 860263) (lf 8560145015501272629268) (lf 860263) (lf 860263)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 12482723851) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649251) (lf 125358016593996) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132620) (lf 1103500667773452336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958517) (lf 7674701306558673305632) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 1026940571136852058) (lf 1433739) (lf 1433739)) (node (lf 105564995961004) (lf 1116998268758081600) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839052823) (lf 7969660049559096819724) (lf 5839052823) (lf 5839052823)) (node (lf 3482023) (lf 8560262121186212380714) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320429716) (lf 864785690750517292) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691323553) (lf 9150621013826612281444) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 7969885229540465754124) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 7674737355146901635140) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225564) (lf 918844280247222324) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1646665) (lf 765696606900404250) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 828753600967917590) (lf 136355080093896) (lf 136355080093896)) (lf 3457387))) (node (node (node (lf 1646725) (lf 15301959780) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 16643981398) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 138004682702958) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988130267224) (lf 828755800930730020) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14026940557) (lf 774704901304713244) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 9150611991234194735176) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 8559982881516640485388) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326229) (lf 7674737344151785357360) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539944263818) (lf 126455380754476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 138001058463756) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 7969687075554907602964) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260743) (lf 8781695125257353756746) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 136347495596084) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 1103489671583268896) (lf 14027399367) (lf 14027399367)) (node (lf 909415) (lf 7305793441184017317910) (lf 909415) (lf 909415)) (lf 3473785))) (node (node (node (lf 42334217805837) (lf 1116994970222804999) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 864793388808405050) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 1103496271203270726) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056413) (lf 828755801064947750) (lf 2056413) (lf 2056413))) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 119853881704532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 7969741114352389636108) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 1071961177267748926) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 1008900880974118956) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681079912863791333380) (lf 1130507970007253012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 7969741118750436147220) (lf 135805324288167) (lf 135805324288167)) (lf 3260753)) (node (node (lf 6778363941) (lf 109963645616186) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 1130514568150859812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317522141232) (lf 7305631313796454940698) (lf 202317522141232) (lf 202317522141232)) (lf 1138695))))) (node (node (node (node (node (lf 90117) (lf 981870486713761803) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 123157785346106) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416439491) (lf 1130496976098770982) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 828755800259641370) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136196747268) (lf 105560230330375) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243499) (lf 102260353433658) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 1130531063107223622) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105533) (lf 891813892429758502) (lf 2105533) (lf 2105533))) (node (node (lf 29139004465171) (lf 8043618171436002656284) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685107373) (lf 1117018059967332436) (lf 12685107373) (lf 12685107373)) (node (lf 6510305367) (lf 7453250294686092181516) (lf 6510305367) (lf 6510305367)) (node (lf 3277089) (lf 1044942878038360132) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939732) (lf 8265123224305089069100) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840311491) (lf 1130522263658627092) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 7674638249566820237332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473749))) (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 1335435) (lf 1335435)) (node (lf 162734700625958) (lf 13422461000) (lf 162734700625958) (lf 162734700625958)) (node (lf 130306155323595) (lf 1130514568553513002) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056419) (lf 7674638256163890004000) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 125351037141003) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 1116998268757901376) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486623812) (lf 5903624713299868942348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3187075) (lf 8781587019075087368230) (lf 3187075) (lf 3187075))) (node (node (lf 1237141) (lf 1026906483659030556) (lf 1237141) (lf 1237141)) (node (lf 864796144299262110) (lf 8412724223781565628506) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214430691536) (lf 7305766414088694906892) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3424565) (lf 7969876249829001691198) (lf 3424565) (lf 3424565))) (node (node (lf 10805829783) (lf 14630469684) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 1130512368188047382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032805) (lf 7674737328758622568468) (lf 8121032805) (lf 8121032805)) (lf 3490145))) (node (node (node (lf 1613957) (lf 13422362635) (lf 1613957) (lf 1613957)) (node (lf 837765199679471754) (lf 14630469716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465223) (lf 134702926594110) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 7969876233336327274528) (lf 8121147495) (lf 8121147495))) (node (node (lf 927837191354318986) (lf 1026943867054456839) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959857203) (lf 981894675970031688) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 7453160222693544607756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 936849889374634032) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 1026915279751774252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933595545776) (lf 1103463281961631756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1035953273856082082) (lf 7969930265536739541004) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506497) (lf 8560262135479863541828) (lf 3506497) (lf 3506497))) (node (node (lf 12953329823) (lf 1117002666804314164) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874311) (lf 1130512368456482842) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098538) (lf 8560081966206000955414) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408241))) (node (node (node (lf 221195) (lf 864793387331960843) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 136354072559706) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1130522266477199422) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 855785095276511268) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14027071633) (lf 774704904928591900) (lf 14027071633) (lf 14027071633)) (node (lf 32439015923739) (lf 1117004865827684428) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 7305631306099873546252) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 7969930285327948841008) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 864785692227010604) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1103500665357533196) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041038983332) (lf 7305631310497920057364) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195211)) (node (node (lf 12013838499) (lf 136347495612468) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906181) (lf 1103496268653133856) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040902830) (lf 8781541974282720559126) (lf 16040902830) (lf 16040902830)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 1026906486276390940) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 138001058676774) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 1044936278955327514) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 1008916274136809483) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1008908577555529786) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229187940496) (lf 1130531063375659082) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941725) (lf 1044936279760633894) (lf 1941725) (lf 1941725))) (node (node (lf 10182836931262867980292) (lf 8043645193033766928412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12684992669) (lf 1008926169741606998) (lf 12684992669) (lf 12684992669)) (node (lf 712783) (lf 7010555458514021908492) (lf 712783) (lf 712783)) (node (lf 3309863) (lf 1044943977549987910) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 1008900881645305900) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 1130488178931875862) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266164902) (lf 891813891221798932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211609))) (node (node (node (lf 1597603) (lf 105557411659787) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 125357748158536) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 101166881873968) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 882806692772347936) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 119852807929867) (lf 647215) (lf 647215)) (node (lf 401453) (lf 1116998268757917760) (lf 401453) (lf 401453)) (node (lf 12544308436063486509076) (lf 6493920523659648335884) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3252619) (lf 936849888971980842) (lf 3252619) (lf 3252619))) (node (node (lf 1777815) (lf 8486484144393913319452) (lf 1777815) (lf 1777815)) (node (lf 35738356162593) (lf 1035947768177016922) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214162190496) (lf 8781505939988143390732) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391803) (lf 8781541996272953114686) (lf 3391803) (lf 3391803))) (node (node (lf 12819095703) (lf 868404) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 1103500666028621846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 8560226080294565445652) (lf 136904835916005) (lf 136904835916005)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 13691347020) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 868436) (lf 24741897609229) (lf 24741897609229)) (node (lf 647243) (lf 138002266783818) (lf 647243) (lf 647243)) (node (lf 7986798679) (lf 8560181050895361425440) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 1117015862219309152) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 1008916274136924232) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332425) (lf 6272586616372495335436) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 7231979457584931782704) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 109962706092076) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602263833815416992) (lf 1130491476795719692) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13134604255219359170596) (lf 7674521155976508391444) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3195205) (lf 7969930297422576746566) (lf 3195205) (lf 3195205))) (node (node (lf 15100813469) (lf 1026932871938015284) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745221) (lf 1130534358689366042) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 891813891356016662) (lf 15906676909) (lf 15906676909)) (lf 3359091))) (node (node (node (lf 1269899) (lf 981886979388424203) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 136354475212896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 1103490773510832196) (lf 53331750395977) (lf 53331750395977)) (node (lf 9187586568371679461560) (lf 1044936279626416164) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1812111379) (lf 1026906483658752028) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 9150611993433217990732) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 8781370831999322030092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 8781623053369664536624) (lf 3244315) (lf 3244315))) (node (node (lf 1279038238836817932) (lf 8486367059599694495788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 42336097181763) (lf 1130491477332590612) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 828752501322055700) (lf 57731273252903) (lf 57731273252903)) (lf 3375437)) (node (node (lf 15235113123) (lf 1117012562409111604) (lf 15235113123) (lf 15235113123)) (node (lf 15638077641) (lf 1103509462792863776) (lf 15638077641) (lf 15638077641)) (node (lf 131407076245678) (lf 8781587010278994346006) (lf 131407076245678) (lf 131407076245678)) (lf 3506557)))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 548883) (lf 548883)) (node (lf 15436406946) (lf 12885606464) (lf 15436406946) (lf 15436406946)) (node (lf 44535388921869) (lf 1130517866820010022) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 7674584212968361459744) (lf 2056437) (lf 2056437))) (node (node (lf 6346382602072256233604) (lf 981896874993221643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 981886980462428218) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1130534362313244752) (lf 6107619411) (lf 6107619411)) (node (lf 974911) (lf 8781505954281794551846) (lf 974911) (lf 974911))) (node (node (lf 10537312389) (lf 9150503880653881835548) (lf 10537312389) (lf 10537312389)) (node (lf 4362592287) (lf 1026943867054456918) (lf 4362592287) (lf 4362592287)) (node (lf 6510288929) (lf 7969786150348663422988) (lf 6510288929) (lf 6510288929)) (node (lf 3244331) (lf 972891881070067792) (lf 3244331) (lf 3244331))) (node (node (lf 270367) (lf 9150620983040286703660) (lf 270367) (lf 270367)) (node (lf 1026930679425286276) (lf 1130494776001740822) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274597) (lf 7305766418486741418004) (lf 7047274597) (lf 7047274597)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 125351036878859) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 13690912844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 1130514568956166192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 991349) (lf 1044936279357980704) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 1008926169741606923) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 8486511185782886891584) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151175) (lf 7305577262904345001996) (lf 5839151175) (lf 5839151175)) (node (lf 3326211) (lf 7969930282029413957674) (lf 3326211) (lf 3326211))) (node (node (lf 1515681) (lf 9150611967044938924060) (lf 1515681) (lf 1515681)) (node (lf 106115691389105) (lf 9150621011627589025888) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 8560172032700990390284) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 8560262132181328658494) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293661) (lf 1008911876090232884) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457260597442) (lf 1130491477735243802) (lf 126457260597442) (lf 126457260597442)) (node (lf 136355080093924) (lf 7969714098252183502870) (lf 136355080093924) (lf 136355080093924)) (lf 3359083))) (node (node (node (lf 319495) (lf 14630871130) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 15301640278) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 909391) (lf 134704671424600) (lf 909391) (lf 909391)) (node (lf 13872496543863466164312) (lf 8560262115688654241824) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187981) (lf 126450951569419) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703188) (lf 1008916274808094792) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691792317210438565960) (lf 7453178237092054122508) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178773) (lf 8781505959779352690736) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868947) (lf 119858310889516) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 1130496974353940492) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 7010456383720266088468) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 8781623065464292442182) (lf 3162439) (lf 3162439))) (node (node (lf 15101075617) (lf 123151745450036) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147973) (lf 1130500274231050272) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960551) (lf 7305766419586253045782) (lf 7449960551) (lf 7449960551)) (lf 3408249))) (node (node (node (lf 24740957921293) (lf 1026922978950807610) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 15435907174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1103509465208782916) (lf 6510223433) (lf 6510223433)) (node (lf 3113076) (lf 7969930278730879074340) (lf 3113076) (lf 3113076))) (node (node (lf 14161191059) (lf 10469670940) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 125351037157460) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 8560027917512914272268) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 936853188446388286) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638235) (lf 8412634126500250615852) (lf 103914654638235) (lf 103914654638235)) (node (lf 55531042054213) (lf 1130500273425743892) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 8560027921910960783380) (lf 131407277777095) (lf 131407277777095)) (lf 3178833)) (node (node (lf 29140078338083) (lf 1117015860944044084) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979623499) (lf 134702523777060) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047094321) (lf 6272613645666841002010) (lf 7047094321) (lf 7047094321)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 1008900880973791243) (lf 1204357) (lf 1204357)) (node (lf 7046750245) (lf 126456722931776) (lf 7046750245) (lf 7046750245)) (node (lf 1495239061920104460) (lf 1130500274902138922) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056439) (lf 7674593220167616217120) (lf 2056439) (lf 2056439))) (node (node (lf 139275) (lf 1117004865827602439) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 9150611983537613340730) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1103512766159634536) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 8560199068592405823526) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256777031044682629126) (lf 1035913683047972892) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405471) (lf 1117018059967332438) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709890961617) (lf 909828289194442764) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457325) (lf 1071975470918910040) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 13422362676) (lf 4228112407) (lf 4228112407)) (node (lf 43435608825923) (lf 138001058545686) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121032807) (lf 7305793440084505690132) (lf 8121032807) (lf 8121032807)) (lf 3211615))) (node (node (node (lf 4630814725) (lf 12483387450) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 126457528238156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 1130522265537675312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040053) (lf 7969849211738563002400) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 1035947770391609434) (lf 1695883) (lf 1695883)) (node (lf 97318457409680) (lf 918844280784126024) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426780905495) (lf 8559955859918876213260) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 8781623050071129653290) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 94563637559340) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 1117019159479009382) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 8560181039900245147660) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 7969885260326791331908) (lf 3375425) (lf 3375425))) (node (node (lf 10625756967207516225552) (lf 109956800512052) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453701) (lf 1130496975293464602) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080077512) (lf 7305658333195195957270) (lf 136355080077512) (lf 136355080077512)) (lf 3506539))) (node (node (node (lf 1646737) (lf 868363) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 123159932829786) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130512370872401982) (lf 13893198023) (lf 13893198023)) (node (lf 141303956300009) (lf 8560054952304818077732) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1319057) (lf 94568469331996) (lf 1319057) (lf 1319057)) (node (lf 16644571321) (lf 9150620998433449492552) (lf 16644571321) (lf 16644571321)) (node (lf 15101272265) (lf 8781343810401557757964) (lf 15101272265) (lf 15101272265)) (node (lf 3162391) (lf 7969885249331675054128) (lf 3162391) (lf 3162391))) (node (node (lf 8043618171440365453450) (lf 136350985551916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235326147) (lf 1130507969470382092) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229124) (lf 8559982885914686996500) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 8560262142076933308496) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 119852807929908) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 1130511269347491872) (lf 14564270279) (lf 14564270279)) (node (lf 909359) (lf 7674728322658879438870) (lf 909359) (lf 909359)) (lf 3539321))) (node (node (node (lf 80999653353768227677749252) (lf 918839882200645643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8043645209526441345082) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 1130517868967493702) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056381) (lf 828759099599880230) (lf 2056381) (lf 2056381))) (node (node (lf 12013756563) (lf 125354795368476) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 1117012562409111636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 8560036924712169029644) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 891820490707484740) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 1116987273641623596) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681115941660810297348) (lf 1103490770289606676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 8560036929110215540756) (lf 128108608413863) (lf 128108608413863)) (lf 3342673)) (node (node (lf 6778429477) (lf 112162668904506) (lf 6778429477) (lf 6778429477)) (node (lf 99740291179273090748661770) (lf 1103496268921569316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317119488048) (lf 7674566195271317061658) (lf 202317119488048) (lf 202317119488048)) (lf 10470121500))))) (node (node (node (node (node (lf 155653) (lf 1008892084880637959) (lf 155653) (lf 155653)) (node (lf 125355869642914) (lf 125356808634426) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 1130500274633703462) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 7969786158045244817434) (lf 974931) (lf 974931))) (node (node (lf 112709673787525) (lf 105560230330379) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468971) (lf 1008908577555513402) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 1130534361642156102) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007277) (lf 909828290939273254) (lf 2007277) (lf 2007277))) (node (node (lf 46732801122323) (lf 837755299711893532) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685107357) (lf 126450951569492) (lf 12685107357) (lf 12685107357)) (node (lf 794715) (lf 8560054939110678544396) (lf 794715) (lf 794715)) (node (lf 3326241) (lf 1071964475802632260) (lf 3326241) (lf 3326241))) (node (node (lf 8117414157133615939724) (lf 9150566939844758159404) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840344261) (lf 1103509461987557396) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 7969786154746709934100) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133))) (node (node (node (lf 1597579) (lf 425995) (lf 1597579) (lf 1597579)) (node (lf 162734700625956) (lf 13422477384) (lf 162734700625956) (lf 162734700625956)) (node (lf 114912724082829) (lf 1130517867088445482) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 7969786161343779700768) (lf 2056403) (lf 2056403))) (node (node (lf 385035) (lf 126450682986507) (lf 385035) (lf 385035)) (node (lf 4362477615) (lf 1008911876090413120) (lf 4362477615) (lf 4362477615)) (node (lf 12544308436063486623764) (lf 6051198665889813790732) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195139) (lf 828759099868315690) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 1035913683047989276) (lf 1319063) (lf 1319063)) (node (lf 105565935485086) (lf 1008926170412744794) (lf 105565935485086) (lf 105565935485086)) (node (lf 1013430876934635680) (lf 7453340366678639755276) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473717) (lf 7674737351848366751806) (lf 3473717) (lf 3473717))) (node (node (lf 12819112095) (lf 15033172020) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 1130514567211335702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 7969885233938512265236) (lf 8121032777) (lf 8121032777)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 13422911560) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 15033172052) (lf 1417261) (lf 1417261)) (node (lf 663631) (lf 138001461477438) (lf 663631) (lf 663631)) (node (lf 8121147479) (lf 8560172043696106668064) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1026943869671735392) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 1008916274136907848) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348809) (lf 7674521151578461880332) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 972878686393663536) (lf 3293453) (lf 3293453))) (node (node (lf 102815008792731) (lf 1116987273641361452) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445602264933595545760) (lf 1130484879725854732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 8781695091172493295628) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 8781695121958818873412) (lf 3522881) (lf 3522881))) (node (node (lf 15100813471) (lf 112155958018100) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745223) (lf 1130514567479771162) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545428901930) (lf 8781442895090918227990) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3441009))) (node (node (node (lf 352267) (lf 918836583665713163) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 125359358771296) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523156041) (lf 1103509464806129726) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445854497302812360920) (lf 891813892295540772) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14027202705) (lf 9150359765465805717532) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629418) (lf 9150566957436944203852) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586635) (lf 7674566187574735667212) (lf 6107586635) (lf 6107586635)) (node (lf 3326231) (lf 8560226095687728234544) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 8043645201829859950636) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1103509461450686476) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 7674566191972782178324) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 15235063971) (lf 1008926169741606964) (lf 15235063971) (lf 15235063971)) (node (lf 14564270277) (lf 1130517866417356832) (lf 14564270277) (lf 14564270277)) (node (lf 131407076245678) (lf 8560199059796312801302) (lf 131407076245678) (lf 131407076245678)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 1035913685531148316) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 109964048269376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 1130507971215212582) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 7969930273233320935450) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 1026930672914726923) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 1116994970223034426) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1130534361910591562) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 1071957877524906022) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046450943836164) (lf 8265006121918684200988) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 1026940568519524438) (lf 1564735) (lf 1564735)) (node (lf 12913153246644708950046) (lf 7305703363693911605260) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3408169) (lf 1071965575314260038) (lf 3408169) (lf 3408169))) (node (node (lf 2214846491) (lf 9150593961442522431532) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878649893058) (lf 1103469879702585366) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870067985174806694) (lf 936849887495585812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993))) (node (node (node (lf 873787397950750852) (lf 112155286732811) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831894059) (lf 126457259802696) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 134702523875376) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 891813892027105312) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 123151745466379) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 8265123235300205346880) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973401671) (lf 828743704692031500) (lf 5973401671) (lf 5973401671)) (node (lf 3260675) (lf 1044936280029069354) (lf 3260675) (lf 3260675))) (node (node (lf 1319061) (lf 981870487788011548) (lf 1319061) (lf 1319061)) (node (lf 175926223028272) (lf 1117012562409242714) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746396616225063072) (lf 7453367388276404027404) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3473723) (lf 7969903271426765963326) (lf 3473723) (lf 3473723))) (node (node (lf 855771900802187414) (lf 16643981364) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127007486189767) (lf 1130522263792844822) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659657) (lf 8781587009179482718228) (lf 128108608659657) (lf 128108608659657)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 1138772) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 16643981396) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 114361558278224) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 7969930276531855818784) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 125351439925259) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 109958277021768) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 828747003226963980) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 7305766433879904206896) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 112161729380396) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 1103472078054785036) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 7969669061156398088212) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227973) (lf 8560226107782356140102) (lf 3227973) (lf 3227973))) (node (node (lf 106113677893777) (lf 1117004865827602484) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333810761) (lf 1103472079396962336) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906480301) (lf 936849887629803542) (lf 15906480301) (lf 15906480301)) (lf 3506547))) (node (node (node (lf 1400971) (lf 981886982677020730) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 126459138850916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448841) (lf 1130514570298343492) (lf 5436448841) (lf 5436448841)) (node (lf 9445854496202495295672) (lf 1071957877390688292) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1812127763) (lf 102265050841116) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559979) (lf 1117004865827848268) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020867820241098) (lf 828752500785184780) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277083) (lf 8781695110963702595632) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305586188) (lf 864785693569187884) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 46734412128323) (lf 1103472078591655956) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 7305649324896429572116) (lf 61029808136231) (lf 61029808136231)) (lf 3440973)) (node (node (lf 8338730055520019054755) (lf 1026943867054456884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 1130534359092019232) (lf 15638143177) (lf 15638143177)) (node (lf 7449944145) (lf 8560262110191096102934) (lf 7449944145) (lf 7449944145)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 11543085067) (lf 548899) (lf 548899)) (node (lf 15436464295) (lf 119859653066816) (lf 15436464295) (lf 15436464295)) (node (lf 42336231399437) (lf 1103500667102363686) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 7969732118148251156512) (lf 2007267) (lf 2007267))) (node (node (lf 7526974222789667537028) (lf 981896878281670732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 1008908578226700346) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 1103509466550960216) (lf 6107586627) (lf 6107586627)) (node (lf 909375) (lf 7453376409769309945894) (lf 909375) (lf 909375))) (node (node (lf 85771907383428) (lf 85767679016988) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228341807) (lf 1035951066443415638) (lf 4228341807) (lf 4228341807)) (node (lf 6510223393) (lf 8560081960708442816524) (lf 6510223393) (lf 6510223393)) (node (lf 3309867) (lf 1044949475108126800) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1116987273641803820) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 1130496975025029142) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032807) (lf 7674701299961603538964) (lf 8121032807) (lf 8121032807)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 7113965579) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 119860458373196) (lf 102816082665643) (lf 102816082665643)) (node (lf 8117504253868195217548) (lf 936845487368699952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958565) (lf 1071957877122252832) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 1008926172627337306) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 1008911876761583680) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 7453151215494289850380) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 8560226092389193351210) (lf 3350935) (lf 3350935))) (node (node (lf 1777825) (lf 1035913683316555804) (lf 1777825) (lf 1777825)) (node (lf 106115691389089) (lf 1117015860944126048) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 7453376395475658784780) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 8781623061066245931070) (lf 3277119) (lf 3277119))) (node (node (lf 10625612834976808796176) (lf 1026926274868150324) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663258823) (lf 1130493676758532122) (lf 126457663258823) (lf 126457663258823)) (node (lf 128108541542600) (lf 8560009908611962896406) (lf 128108541542600) (lf 128108541542600)) (lf 3391851))) (node (node (node (lf 581639) (lf 15033171979) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 15435874390) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 134705745166440) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583272) (lf 8781695102167609573408) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805715085) (lf 1117019160754192486) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 9150593976835685220424) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900407449987498056) (lf 7674539165976971395084) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195157) (lf 7674728336952530599984) (lf 3195157) (lf 3195157))) (node (node (lf 6862900449933387776138) (lf 123156845821996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 1130500272888872972) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 7305604288900155785236) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211591) (lf 8781695123058330501190) (lf 3211591) (lf 3211591))) (node (node (lf 8265006124671624773776) (lf 125351037141044) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490512069) (lf 134702523744288) (lf 13490512069) (lf 13490512069)) (node (lf 909419) (lf 7969849206241004863510) (lf 909419) (lf 909419)) (lf 3424633))) (node (node (node (lf 24740957888517) (lf 1035930178205564986) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488437388) (lf 136354877866086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 1130534361507938372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 8560262117887677497380) (lf 2105595) (lf 2105595))) (node (node (lf 10403111059) (lf 10469687324) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 136347495612500) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126020317460381850) (lf 828753600296828940) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440925) (lf 972881985465417790) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682651) (lf 9150503889449974857772) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 134702523645972) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 828753600833699860) (lf 131407277777063) (lf 131407277777063)) (lf 3211601)) (node (node (lf 55528894275619) (lf 1117018059967332404) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 1130507971080994852) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317522337872) (lf 828750302701420570) (lf 202317522337872) (lf 202317522337872)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 1026915282369413164) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 12885770304) (lf 7046832167) (lf 7046832167)) (node (lf 1495237412451287052) (lf 138001058709546) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 7969741125347505913888) (lf 2023651) (lf 2023651))) (node (node (lf 139271) (lf 1117004867103031372) (lf 139271) (lf 139271)) (node (lf 16040452263) (lf 1035930175990972474) (lf 16040452263) (lf 16040452263)) (node (lf 119860928987282) (lf 1130534363923857512) (lf 119860928987282) (lf 119860928987282)) (node (lf 17248821441) (lf 8781559997477323096102) (lf 17248821441) (lf 17248821441))) (node (node (lf 1252047977422446598) (lf 1116978477548601372) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 864796144299262110) (lf 126450951569494) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890896033) (lf 936849886958714892) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 1071984267011932264) (lf 3522861) (lf 3522861))) (node (node (lf 253975) (lf 13690830900) (lf 253975) (lf 253975)) (node (lf 47833655337027) (lf 1130507970141470742) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121032805) (lf 7453367392674450538516) (lf 8121032805) (lf 8121032805)) (lf 3277151))) (node (node (node (lf 1155205) (lf 12885426187) (lf 1155205) (lf 1155205)) (node (lf 783720904639398026) (lf 13691076684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898083468) (lf 1103509463866605616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007269) (lf 8560145022098342395936) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 119853881704455) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 8265060189303468556360) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 855785096081817648) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 94563771777068) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 137999045009434) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 7969903243938975268876) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 8560181070686570725444) (lf 3408193) (lf 3408193))) (node (node (lf 10625756967207516209168) (lf 109956934729780) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166964805) (lf 1130500273828397082) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 828759098526138390) (lf 61030076604459) (lf 61030076604459)) (lf 3539307))) (node (node (node (lf 13422952580) (lf 1138794) (lf 13422952580) (lf 13422952580)) (node (lf 130303739125925) (lf 125358956118106) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 1130514569895690302) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456441) (lf 828759099465662500) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1450129) (lf 7084324429206577840156) (lf 1450129) (lf 1450129)) (node (lf 1531963) (lf 1008918473160163404) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 6272613637970259607564) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 8560181059691454447664) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539877081226) (lf 8043618180232095678508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 1130512367516958732) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 6272613642368306118676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 8781623070961850581072) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 123151745466420) (lf 2886000675) (lf 2886000675)) (node (lf 15638012103) (lf 1103490771094913056) (lf 15638012103) (lf 15638012103)) (node (lf 7449960551) (lf 7674737329858134196246) (lf 7449960551) (lf 7449960551)) (lf 3187075))) (node (node (node (lf 81000833945388945089052676) (lf 105558888153099) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 864793390150582330) (lf 4228259887) (lf 4228259887)) (node (lf 114912724066449) (lf 1103500669249847366) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105589) (lf 7969786164642314584102) (lf 2105589) (lf 2105589))) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (node (lf 9224218816401005428890) (lf 1026943867054456916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305037) (lf 828755799320117260) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 909834889216999492) (lf 3178785) (lf 3178785))) (node (node (lf 88521223348365) (lf 1026915279752052780) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943859833552900) (lf 1130514567077117972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143526599) (lf 7674611227969055965204) (lf 131407143526599) (lf 131407143526599)) (lf 3375445)) (node (node (lf 55528894341157) (lf 12482936890) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 1103500666968145956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974965) (lf 7969714100451206758426) (lf 974965) (lf 974965)) (lf 837755296490422283))))) (node (node (node (node (node (lf 548869) (lf 1008892084880637963) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 126456320278586) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 101166210785318) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 882806692369694746) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 918844280247222279) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 1116994970223018042) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 1130517869235929162) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 936849888703545382) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 9150422815860589019164) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 1117019159478976596) (lf 12953559213) (lf 12953559213)) (node (lf 794711) (lf 8781415867995595816972) (lf 794711) (lf 794711)) (node (lf 3227943) (lf 936857586492899398) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 8412724198492798189612) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342661) (lf 1130531059751780372) (lf 112713432342661) (lf 112713432342661)) (node (lf 8781695141208057757862) (lf 8560081965106489327636) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539285))) (node (node (node (lf 1335443) (lf 1138740) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 119860189937736) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1130531061228175402) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 8560081971703559094304) (lf 2056371) (lf 2056371))) (node (node (lf 385031) (lf 7114227723) (lf 385031) (lf 385031)) (node (lf 4362477615) (lf 1026926274868330560) (lf 4362477615) (lf 4362477615)) (node (lf 102762974708232082422267924) (lf 6124985642184786214924) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3219847) (lf 7010555475006696325162) (lf 3219847) (lf 3219847))) (node (node (lf 12416458903) (lf 1116978477548617756) (lf 12416458903) (lf 12416458903)) (node (lf 105015844126878) (lf 9150593986731289870426) (lf 105015844126878) (lf 105015844126878)) (node (lf 1153045214430691488) (lf 7674701295563557027852) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3522869) (lf 7969885257028256448574) (lf 3522869) (lf 3522869))) (node (node (lf 10671579287) (lf 15301640244) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821732469624815622) (lf 1103496267982045206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 991337) (lf 7674755343157132083220) (lf 991337) (lf 991337)) (lf 3375461))) (node (node (node (lf 11074117765) (lf 13690830855) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 15301640276) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 134703329247300) (lf 7449747535) (lf 7449747535)) (node (lf 974951) (lf 7674737335355692335136) (lf 974951) (lf 974951))) (node (node (lf 2214731789) (lf 1035951068926492768) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 1117002666804412488) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769431) (lf 7969669056758351577100) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 1044936280431722544) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 102266124582956) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445602264933595480224) (lf 1130485979237498892) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139018789) (lf 6051207677487115059220) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 8560199086184591867974) (lf 3547567) (lf 3547567))) (node (node (lf 10805813393) (lf 981896874993221684) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 1130517866014703642) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 855785094336987158) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457393))) (node (node (node (lf 614411) (lf 102260219002891) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 126458870415456) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 1130531062570352702) (lf 5436465229) (lf 5436465229)) (node (lf 9445854497302812360888) (lf 936849888569327652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 10469408796) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 9150593979034708475980) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107521051) (lf 7969714092754625363980) (lf 6107521051) (lf 6107521051)) (node (lf 3162395) (lf 8781587024572645507120) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 8265006130714777223212) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 1130534357749841932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 7969714097152671875092) (lf 61029942616135) (lf 61029942616135)) (lf 3293515)) (node (node (lf 11476983971) (lf 1035947767908483124) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 1103500666699710496) (lf 15638012101) (lf 15638012101)) (node (lf 16040706222) (lf 7969930271034297679894) (lf 16040706222) (lf 16040706222)) (lf 3441021)))) (node (node (node (node (lf 548875) (lf 85769020735499) (lf 548875) (lf 548875)) (node (lf 11678310562) (lf 112163071557696) (lf 11678310562) (lf 11678310562)) (node (lf 1679437) (lf 1130512369261789222) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 828752502127362080) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112711552835717) (lf 109958276907019) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 8265123232001670463546) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1103500669920936016) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 7305766428382346068006) (lf 1810621) (lf 1810621))) (node (node (lf 10182981059645083369476) (lf 9150449837458353291292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592315) (lf 119853881704534) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 7453277316283856453644) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 936859785516154954) (lf 3457321) (lf 3457321))) (node (node (lf 2214846487) (lf 1026915280154820652) (lf 2214846487) (lf 2214846487)) (node (lf 918844288368394372) (lf 1130491477466808342) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 1044936278552674324) (lf 1908841) (lf 1908841)) (lf 3277145))) (node (node (node (lf 1089541) (lf 5771788299) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 13422641224) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 1130507971886301232) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224480056518695862450) (lf 936849888300892192) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 7114244107) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 981890278997311552) (lf 4362477613) (lf 4362477613)) (node (lf 5973401623) (lf 7010429357724455305228) (lf 5973401623) (lf 5973401623)) (node (lf 3293443) (lf 7969849217236121141290) (lf 3293443) (lf 3293443))) (node (node (lf 1515669) (lf 8412724189696705167388) (lf 1515669) (lf 1515669)) (node (lf 175926223028256) (lf 9150612004428334268512) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 7674728317161321299980) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 7969930293024530235454) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 105558753935412) (lf 1318945) (lf 1318945)) (node (lf 113263121064130) (lf 1103509462121775126) (lf 113263121064130) (lf 113263121064130)) (node (lf 136904835915977) (lf 8781695095570539806740) (lf 136904835915977) (lf 136904835915977)) (lf 3506533))) (node (node (node (lf 13221798021) (lf 1138774) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 14630469718) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 647239) (lf 134704134553680) (lf 647239) (lf 647239)) (node (lf 16645021926) (lf 8560226086891635212320) (lf 16645021926) (lf 16645021926))) (node (node (lf 5436088337) (lf 125353654567012) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1117002666804428872) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 7010456379322219577356) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 7969849220534656024624) (lf 3260687) (lf 3260687))) (node (node (lf 102815008776339) (lf 11543412780) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 1130493675819008012) (lf 4765294659) (lf 4765294659)) (node (lf 13134604255219358924836) (lf 6272586620770541846548) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3260741) (lf 8781587036667273412678) (lf 3260741) (lf 3260741))) (node (node (lf 123705863938193) (lf 5772050484) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101532535098593321028) (lf 1103475377931894816) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 130307430383788) (lf 1044936278686892054) (lf 130307430383788) (lf 130307430383788)) (lf 3252619))) (node (node (node (lf 1663115) (lf 1008908577555300359) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 15301689444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223437) (lf 1103496271069052996) (lf 6510223437) (lf 6510223437)) (node (lf 2056411) (lf 8560145024297365651492) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 119852807929940) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020867820241050) (lf 7453223273088327909388) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293467) (lf 882809992917844030) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 9150449846254446313516) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 1103473178103300116) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 7674584206371291693076) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357)) (node (node (lf 1351717) (lf 1035951066443415604) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 1130496975964553252) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944113) (lf 8781623039076013375510) (lf 7449944113) (lf 7449944113)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 123158187999296) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388872717) (lf 1130531060959739942) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 828753601639006240) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 1008918473160097803) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 9150593969139103825978) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 1103512765085892696) (lf 6107586579) (lf 6107586579)) (node (lf 210014640652350) (lf 7674737338654227218470) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1237015) (lf 1008892084881096732) (lf 1237015) (lf 1237015)) (node (lf 11732417495893935505438) (lf 123152416637014) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287299617) (lf 8781442889593360089100) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 1071971072872398928) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 12482723892) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878649892996) (lf 1130500273559961622) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274569) (lf 7969849205141493235732) (lf 7047274569) (lf 7047274569)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 136347495333899) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431523) (lf 123158993305676) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707800064226900869260) (lf 1130517867491098672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958549) (lf 7305766425083811184672) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 1026940568519524363) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 1035933474525855808) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986667591) (lf 7674512144379207122956) (lf 7986667591) (lf 7986667591)) (node (lf 3449251) (lf 8781587021274110623786) (lf 3449251) (lf 3449251))) (node (node (lf 1777849) (lf 11543150636) (lf 1777849) (lf 1777849)) (node (lf 141300197744825) (lf 1035953265735155812) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181459491) (lf 7674737324360576057356) (lf 7181459491) (lf 7181459491)) (node (lf 3309887) (lf 8781695118660283990078) (lf 3309887) (lf 3309887))) (node (node (lf 10625756950164884652048) (lf 1116998268757737524) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126457663250626) (lf 1130494776270176282) (lf 126457663250626) (lf 126457663250626)) (node (lf 1117020816129425608) (lf 828752501456273430) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441003))) (node (node (node (lf 1187973) (lf 15033524320) (lf 1187973) (lf 1187973)) (node (lf 97318390292645) (lf 868438) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 134706147819630) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 828753601907441700) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 136347495776267) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461588500) (lf 8486529204579442917448) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691900407449987481672) (lf 7969687071156861091852) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3227925) (lf 7969876242132420296752) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 125355869110316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 134702523580428) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 7674539170375017906196) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 8781623067663315697738) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 7114227764) (lf 1335331) (lf 1335331)) (node (lf 128107132035271) (lf 1130507970812559392) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960495) (lf 8560145016600784257046) (lf 7449960495) (lf 7449960495)) (lf 3449251))) (node (node (node (lf 42333143932933) (lf 102261695397899) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 16643981418) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 1130514570432561222) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056429) (lf 8781623046772594769956) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 1008926169741606996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305051) (lf 7453232280287582666764) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 1044939579503476798) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 94563772039212) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 138001058529300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 7674593213570546450452) (lf 135805324288199) (lf 135805324288199)) (lf 3244369)) (node (node (lf 3557138469) (lf 105565599039546) (lf 3557138469) (lf 3557138469)) (node (lf 58829979607107) (lf 1103490771363348516) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317522337840) (lf 7010483408616565243930) (lf 202317522337840) (lf 202317522337840)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 94565113888779) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 136352327729216) (lf 7046832165) (lf 7046832165)) (node (lf 1495239061920055308) (lf 1130507971483648042) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023635) (lf 828759099197227040) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 5772050439) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 8265060184905422045248) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 5534689831825006821388) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303889002688) (lf 7969930279830390702118) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256777031044682629126) (lf 981870486714236956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565935583406) (lf 1117019159478976598) (lf 105565935583406) (lf 105565935583406)) (node (lf 141302345441489) (lf 972878683977744396) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375413) (lf 7305793463174249873470) (lf 3375413) (lf 3375413))) (node (node (lf 516127) (lf 688180) (lf 516127) (lf 516127)) (node (lf 47834058006599) (lf 1103489670912180246) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258185) (lf 7674728321559367811092) (lf 7047258185) (lf 7047258185)) (lf 3318163))) (node (node (node (lf 1220741) (lf 12886040640) (lf 1220741) (lf 1220741)) (node (lf 837765199746654346) (lf 136353133035596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 1071953476190060592) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 7305793446681575456800) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 119853881704459) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 9150503904843137646664) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348821) (lf 6272568601973985820684) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 882806693846089776) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 981879282806980652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695649) (lf 138001460928574) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 8560199054298754662412) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 7969930296323065118788) (lf 3440961) (lf 3440961))) (node (node (lf 10805829789) (lf 981894675969933364) (lf 10805829789) (lf 10805829789)) (node (lf 57729259987013) (lf 138001058578458) (lf 57729259987013) (lf 57729259987013)) (node (lf 58830516477995) (lf 7674638250666331865110) (lf 58830516477995) (lf 58830516477995)) (lf 3285391))) (node (node (node (lf 1138699) (lf 16643981323) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 126458467762266) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 1130517868430622782) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185305) (lf 7969786163542802956324) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1712273) (lf 8264916049926136627228) (lf 1712273) (lf 1712273)) (node (lf 34638576115755) (lf 1117004865827668044) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885001) (lf 828750301761896460) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 8781541988576371720240) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1130514566540247052) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 828750302298767380) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408201) (lf 8781695128555888640080) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 125351037157428) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013061) (lf 1130512368859136032) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076833871) (lf 7969885235038023893014) (lf 61030076833871) (lf 61030076833871)) (lf 3219847))) (node (node (node (lf 81000834017446539126980612) (lf 981890277923356683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 9150449853951027707962) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 1130522267014070342) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 855785095410728998) (lf 2105581) (lf 2105581))) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 123152416637012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304989) (lf 7010528436916257636364) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 936856486981271620) (lf 3211553) (lf 3211553))) (node (node (lf 6936696433977169445004) (lf 94565114232876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115943860034904068) (lf 1130517865612050452) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726941383) (lf 8560054943508725055508) (lf 135805726941383) (lf 135805726941383)) (lf 3391829)) (node (node (lf 125905692565667) (lf 12482953274) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 1103509463061299236) (lf 120410416455883) (lf 120410416455883)) (node (lf 958563) (lf 8560009910810986151962) (lf 958563) (lf 958563)) (lf 918820090991050763))))))
set_option maxRecDepth 524288 in
private def p28699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d3e1238b4ea07b1764539503b982215b463b46bf8fbe1afa7bfc60f0ce63dfc3e550038a96183c80187a6a073011c04950378fbe1c4281ac6c90fba1af2819c069007a024a818c67b0cf20494817c123030540b633d8679007a00fc0c3470b88aa1c2a815c44d08a231da35ac75d015a1ad436850298d9a02b2813c34f204b02b41d286cd20471f3c3ab502180a60154607470b80d219bc385501f86a612e41d5501d804e090a7f9c06b1fe5406e5e18fbd1789405e0208fa0a02701bc22a80c2a0234004056500d9fda02b2805c7cf0dbd400636f87cf0d993fb63678fb502313e461ec858298eb018c0328bba8ddb1f7436d46a78536083a351c7bf0dd90c8633d86770ce20c8480880690d4631d414d86a704da079c1214c9983f62c4a63ac6a3180240447f68c190432086c62c8c41193a00f402e900b07ce0f741f68129025e0fac5f68c75190a32645d88b8919263e44258851709422bc2353c67120020c7a351d0110642096c1308c291882019413c86a3031606ac0d481a517622f2c5f68fef00a2033405680cd18b2403435346a38d46057c3558bcb18b24036099812f17da05845c44ff982e21aaa351c6a31ff13fde2d682068d47403414d8c1900a640441908261188203347fb825b185209e40328671063e0ca40da86fd0d461b247f780aca023404405b901aa0232d9c190901320162fb4063829100c2405c6149011203606ac0d48bb11796058c0288fef1fee1a9c0568281041e306280dc32120260a44338901aa0230c8480982910ce2404480dd001064540465b383212026402c5f6802720122f2c0b19017185219ec33b827303be306414080530056031c7fb80610cde02fc0d5840d176232347f780ed09ce404280cc7df0dd1405e5b383212026402c5f680c71fee0a4403082450ce219bc12b82431802009c015803320122f2c0b1807b0d7a1a8c3739017064602fc0d5840d1762323407684e70281405e1909001202719ec33b867104e209d403682972025405613a901383c2090a3a9c7dd0ea540460a080ad0dd2403e3ef86caa0170694338829106720c8a190c32118b1401e37e81b68d4f03b402886a69ff706d47f8c0ad1fe21bf2355c6710cde0cd60358158864319c4803833506423104199832301620ada19ac671034a0cd419143219ff630a41908247180209248058b668d4f1b2436586cd0d461a9c35586fd0dd21b7c0db81410a06046a806c671064d402e02380690cf619e406982030126009c0978183201306a47f0500786423fec614867b0cf219c405980b9017a0a446208247049230045b3804701260c7c19a8203025e009c7f08182a00b1b843df870891bf1bfc36ac7df0da90c8646f8671064e0c8414d82911832310410c82051801400e3f887caa0030ccc62c4ffb8ce201b47fd4fff819e324a385c42508111ac6358870a9ffb1fcc3dac7e50f693fce338866f1fe53fee14b823e9ff32fb47fc8c58840b081400e82089ff319c419a831e9fef062c338866f031a063c5e58bb11feb01ac7f9c0f502b93fc63ee86c89fdf19bc227844b104732147de8c8c86433fb41868fef05360a4460c8c41043a327462c8fe500ba04dc19088229fdf19c419388df8352069462c8bed179619ec33c8675026e04bc64c85271712060c289816111bd3fb63388feb816202cc1934fe985363f9e0ef820e8f8f17dc35cc6b90f8d3f9633b86230c26010402185609fc70d541d94b41803e00ac101499380863e32411cb41104616c42d689930c8e1fbe34b86bb8fde1aec3f0c7e10ce5208e33b86750cde188c30d86130ab619941c28381132a2614411897508160fcc6464fe18ce219bc7b7c06b02b90c865a0858f0c823dba18fc321017a0c7a7ebcfd70e510736184850103993f7e043843c9fbb1f4c390c7e50e413f6e3a1832e9fb30794016472385623e1235bc723065e1adc39f4fd78fe21c7a7eac2d31f5b19cc7d687228caf18cc32b47938dea1e063eb87808de71e4c3f886f29fa71df47e8c7f10f253f3e0e8852c9f9b19c417c82fb059a08f27e5c7d70e453f2601380290a853f1e2808087039e06120e6c1cd010e06127e2c3090d21125e14a823c8917124424b8377002e1d243ee86a08903120405a848a9f8718dc260848f09453f060f181e11f753efe17c8fbb00da078414b823c9f270d747c94fbd80de116c1ae840c8cdb1a6433642fd8ce20c0c17e4fbb8ce20bf27dcc3070d213ede3ac8fb58f7e1b827d9c0bb00593ec631a854f1f5f19cc3d58fad8fae1f9a0f2c1e303ca18ba7d5c45b075d3ea6079849c9f4f1a6c3364fa58c9a19aa7d1c4fd08793e861f5805c9f3f18ec3364f9d817a07527cdc0dd00b93e661f3805c9f2f1f743b94f95852617a27c9c06f08b610127c8c6750cf214b2290c5210a3a1a427c7c35507613e1e22b8f869f1b037c1f0805c9f17115c1ec83b09f13115c1ec83ae9f0f0f642444f858ce60cb43f187e50e793e0e280830b0d213e0628086909eff1fc43f04f7d87e617127bdc6330caa152c3e987a98fca1ea27bcc24f1eef19cc38d87c90fd13dd62e68f7389fa1a427b8c3f309d13dbe32a87d18d2e1f447b6c7f10fdd3dae314861f0b12160c7b4c29d041d3d9e31986570c0e0b4210bc1e7052a085a7b2cf65144a13445284f65898e13245144f63855e093a329c6330ca5) (ReplayFast.packedGroup 6 0x19bc87e8c5d18b62a445ce50fd8ce20b8481890d509ce31dc25c89fea06319bc3388a0096cf41d414986790cde19dc61180dd16ce117c061806910ba214c425c43907e6212a5b3cb950cde3084548c4b909ce293a45ac125116a445c8298a91073219bc5b38c5d17ae434463485bd205e0f64818911b125a058c5ad502f97ae19e433786750a52317c28a8b2496cf414c34a82e1073219bc3388bed10462a741ec90312236240c0b18b66953b19e433a91249523049430d86230b1a19ec33c8671152231746068c5b18d243f42b685bd153a04f481789349523436c34a861b0c46163406e86790cea32142738a91224644962948c930cde19c41708695151e14545f64a918cde19c41708695152230642b58c9ca2470fac2da8fe500b9445e09291172155448664380cf17c12a262738a88a23f317c0678bd6916b22d486b511b807a3e6a45ac12520ea309414980dd1776308c33c866f0cea2f4488b80c30a52139c45a510ba2160a0c1408c0ca217442c60f5117a22e446a88ec4e71895446e05a911985260af288bc6750cf604a41a2511585220c9a889c43f089242e462d510f865606d2864d10f176131066198c1b0b7a3102272c4e51efd42ee85d90c9183544462de8c24a21f16f45ca510d8cf219bc33b806b00d201bc5a48439112a2f12885c287180544260ae90c5804e420280ec06b203a0572595cc0d18d219bc311861b0b1a316c2b68b2aa0c34184862510798be115c62d48b58a2a22d244ac4131129441684981ba87fb0d4c1fe4b0f8cde2c3a544c66f0ce22a3c2838a88961f2c3c2ee83a8845b118c33c8675035e1454294822c862b2f5c1418bd0845b19bc3388a8f164a08b418a8c1ea1fb31a4606866f0c46186c1cc90fca207039487f51018fbe1d8a87fc06d051a030a204c06f08112d4660190ad16a143f62c6856d0baa2caa87dcb5b215a307a87cc0d721e943de337840d80de103287ac28f018543ce5b090ad184930a661490ad16cd42e614e90b8a1e30a3c2f350ef816a030415d50ed853a179a875d0eb18ee308422090df18f543ae22484431846437c6434c0584fa0a1c60250e981da4002856c28d2159439e2b2821298d30c8463450e5816a0af2871c0ad0d9a1f3c3ab83a50aca178a870c67100da0a64121802b0cde117420650df88b2437614c85e6a19f12e45d8470b8cde2e746348c5f16b612e438590cf161d436e34a8c8ca1b32e8c6108c5b01da0b840a150d79fde307a368c6d1015943562738ba49047139c41150d3976211345d250cd8f9e1aa2119c2332199208e3378822a1a319bc62d8fbd09ce3172867c5bd18b9433660f828518d142de05880bd0575414e834905317950ff62de83fc84670a0c85b401585060b84009801502860fdc119502ba05632142248c8ca1971b2405650c9a17609f460f501b8cde112c227901aa18f19bc225844f18ba3ef462d44b7896e0a241458c0c896f30641438c68896712dc2598f7ea18b19bc50a4a798a1229e2861c355071d430605f80bd0bcd2a5605e80b70ce2075c0ee8a94a17f15942f550bd9852429460050bb850609e461750b98b0217aa85bc28b185142d619482bca0c319bc338830f14013fbe34a8c288e6b1efc39a4709889602b22efc18f0d5619ec337867100d605740778679035e062406b80e70502077403281190dc21efc3678709015a0834035843f0bbe030c1498fee94fb418453e500f802e02b480786a4a1671e7c38a50a583c24292858c0c109111d363e7874ca15f0784138475d8e721d72856c0690ce2096411f50ab8526179a81ad035015942a60f08202a14f1b2c0564f97815a11d47cb86c8a10b01b484250a58ce201b412b8240a0bf188c30d905e845f0b8411750a385220c8a848c0bd21214286032822e8e1f1c3c3ec506f8c6641ba84fc29104d90566035867b0cf219bc338828f056e02c406b8159213b3f840778188a1370aa41985099861e0cb284bc67b0cee19c413a8273212b0a3412150858ce24212395c7e50e55424e8058700a12302c415e506d8cf219d4836508f81c20af2846c77b0e721b1a845c45721130d541d746c58e2a1e7c3625087851e0af281cc06901ae098481c508583ce0a54121508384c20aea840c28f041d41fe33987d30fca1f8a83ec7250e1f1f24387507b803600f483cc18902b541de33d8675025a04bc1a2507585264152839c28f1fcd41a6337906914c141c652b850714d141be3208654a0d701ac337867102ba056433d8679004e006c077906b040541b628984af0a4e2c5a835c261031141a62848a56a0cf0ac419647d58fae1f52832cbc11fe62e723bfc7e50efd418e31c82c305a52a561218c1e952719bc3388a930a0a2a52830c3290ce228241878a1ca0bf16142c4845f0bcd417616182d0a0b731742268c68a0b303bc0ae4ff3834e3fca82bc06b0cde19c4077817702b5415622c85e6a0a72eec2de8bc4a0a31164061504f83520c9a826c0d320652da68268b69168a05845a44b6982ce058c5b4504d96d62ecc0b28b4a9faf18e47eb504b8ce20b6418f5049887e179a823cbe1031e2e927ebc2c31fad41060c58bd1031a063c5dd8ff317292d3e8208b4f16a5411605f80c1064d410e3e78706a08309341248beea003014408fc0ad2002047a7ebc2d11fae0b9a394c7f10e5140fe2b4856d1905)) (q (ReplayFast.packedGroup 6 0x60c840809503ae103c11790f317a2145423a41ad835a13944b2c133177d06b60d684e517822edc6028bbd176603345e280670322014c80d80ad0d921f7437e832b12ca037c10c821d176a405c5e44965976603345e38515037513962728a7d09ca06b462e806317ae06344b2905b17a631146178bd7019a3034029827b015a1b2c3ef871118d22abc06f83eb15c2017460f8019168d2b8613d867b0cf207742de8231048a09245ad8ae120652f4e6348c2f171717bc6334b4781be19ec33b867107d6405c02e801d007a09d41204aaf98d230bc2f88c5e92cb25946064a7b853217aa51ac04100b9259633a867b068e139c51a90df185e0ac460f80df185e19ec33786770ce229ec557822b12ca09b410e901718cd28d65eb818d00c630bc066805304f6112c05686cf0f7e1e7427385d1167e317c28a850d0c921fba495c30f1255280633882e1140113962728b4716a5212e33786711469139642584e521b52d26036867b0cee19c480a823e90972d245a981ad10962d265a48671053201b412181e1035a13946088c3304322fe25aec6790cde19d43388bd301a6139c06184590a5230dc28a8aad061e2a3a5aac3d900b92d260d68b4716922d4e0998c4a9693308c1708c330cf619d41a38be1065629e6337867114f229ea5a3c1ad1096139254ac67b0cea04cc1a1495d8d9e02b2272c6750cf606b41a384e4921719ec33c867704e2061448582e1152a139c337867114f62574195824916952a56337867117a62d540b184e71205242e3378c1b16a62f440b1832b09ce242a51ac4e714f5212e27381330cf619d41a190608e13208c61b8be5019a1c22411c441015a03440678bd285bf19d433c85290cde306c5e88c250656139c28a8aac835b0b7c0d68bc121821a545e541ad85be02f405b86711096208c60681ad183e42941218bf51762086c63341ad90462a5463482df18ba212c2de8a3503592cf61aa83d5076106b60d68a7d8266311251ac0b1034624b2411c84b05be02f405b86230c3619c454a8823191a28d4611824300562ec42c28c8b1f162e2a51acc8d0ce20b842ea8a08940316f453e48238c362a54425839905be02f405b86230ce2208c11390ad048600ac5008bb10b0a3e2a500c3990c46186c5d885851469208e7f782e10cde19c45048a010b7a208a595c34505792a76273869515392a5686082de9513136c296492b8cde19c45048a0107e627ea45ac2e11511212e03182df017e4084855902b109631746068c6918b62a541a9856d12562e7407688b50b7a307c87d90a517ea00cc5ae48b5817e42ac45a4ae1825e060a495cc0d017e42ac6348c5b0ada186c311858d0cf619e433781a317ae139c59585bd183e43ec8568163030a24aa425c61b05be02fc85586230b1a2d1c30d8ae110960b7c05f90ab0c46163405891231679212e30d82df017e42ac311858d10962d1e646903b0baa29ca425c61b15c20b7c05f90ab0c46163481080bd016e19e433b86711096435c856823f048610e412281d7168d2b8616f867b0cea068c094834509cb139c83042df85be13945e5869517810b7e272867105be01b41468243169231a406e80c315c20e645d891070bda319a570c2df044e2d2487d90a517ea00cc606805309ca416c6348c5d00c619c4036828d0486075c62d83530ada2b845ce80ed16bb005c35287df0eaa407a5a4c4e50ce20b7c036828d04860074856822716920e645a880dd01862d745d88a35191632345c5c5ed190d28d633b8679087228d45c585d320792ec606e801d17530f7402e4b5d81ba0eb402e4a358cde324c614882314692d46072845701852d1e5a390ad044e2e2c5ae8b511752304a5c5c66f1716297a5aec56d18f62d745d4c4130bba28f25c5ca7307e628ea5a3c0631762324c61490bd190a03b45a34b4989ca436c16f806d051a139406e861b0c461634061846122462b8459ec61b0c4616343378b3d1832303c60b84e70ace297a59ec66f09ce297c527903f219e3212570c67105be01b41468a910485139633882df00da0a3412190ad0cf219dc83a8439167a117c2728bc3178a2f1c5a48a9108262e2c25c8a3289cb0b7c59e845f0cee19e48569075087219c4036828d0486089c33784e518ba317c87d8c5b1522104c2738b9d09722b8259ec28d0bcd139603184e520ea0b7c036828d0ce2090c856822721d62a4459e8c11174a31dc6438b5f050e03b45b3c4b90196400259ed0ab016a42b483a867100da0a34121801d167a139c02e866f149e12e4257850718fe136c52d4b4786a600cc20980cb00fe005c86686c0967b19dc33c84390cde43545d48b47146b104c51a4a91804e048244ad03500fd13960cc819f17810b7e16f905309ca22545488c5d18d203742de8c45026624b61cc866f21a240bc1ec805d007e00f48168b6912592a4642590da912b139416f9053112a317463485bd116b139c59548958c360b7c311858d09ca414c33882e1112a323481d8a06912b139416f905310970b84273903089cb435c16fc8b50cf219dc1499075112a41a45e08bc517762f1c06e82df08be030c034884b22190b7e5c590690b7e2cf43378671178612e44ff8a4f0d260b7c2724895916a2d9c548839908be41d414986790cde19dc06e80c300d210e487e8c5d21a2317c44a8b5aa1fb19c4170883a9523) (ReplayFast.packedGroup 6 0x30c21c843f08be067c1ca8c23174a321c5af8c7700ca2d9a0d6c015035a3174035867b0cf219bc33884b3215a0a34121802702b606240978c448967019c5eb813b20ca063c7f982df20d2442c60f85bd18d241d462f911f088202b436687cf0dbe31140c7812f16f208b60748118841330742de8c58835b005406e806b0cf619e43378671035a42b41468243004e056c0c49077057906b600a8ff30c4e0374272805d035a12dc834806b0cf6188c33a862504120d1425981ed045a3e341ec83e902720d9c077802c8967037425944e5807e1392116c0dd1fe619ec33b82bf04e6415c01e813900ba137c11644b380d619bc33882bd0b7e02f482c420981ba184c30d8675025e04dc25984e500ba0fac332820889cb01ac33d86790cde19c483d42098966082483484e50baa3064600821b193913961f586cb1fca16ea104c12f01ba184c31186770082405c7c6855b00d619ec33c866f0ce2081c104802704c241e2259c137025e03747f982df20d219e4309861b0cea19dc27284b3007a017438382db0cca0f9c15e8433017a0e546088be1184644842ef8ba4872b0e548304707825e3fcc16c822c896719ec33c818909661aaa116c03d0d9608b46088bf90436322a116d0c903361c1c2de8b890e1603a4116470798062fbc10d8c268d97037402e86130c46186c33b8ba907ce16342b085b28b7f19ec33c82bd057e02f413081890d55139609780dd20d602f484184b3831641a47f9806b0cf619e4337867109ca06240ad80e721b608b616f806721921ba480641ada0ea0a4c00a906900d619ec33c866f0cee19c40d690ad048610e4013815b031241dc0979061072a312a0d6c293002a037433d8675221608b40d68b2a872b0fcc4958a0e835b0a4c06e82bd026e04bc83a8ff305be0ca40d6904717c244845d28c8716fa32240748517220a04620d6c0dd052641d40d690690b7e0e5415d80dd007a017416c829320d2179c2f180bf20be1aac2c785ad01221b2c1f9866f14c6268c2598a5c8d97267451f8a39096719041fec1fb1ef50e5606e82930cf619dc5a3422d845a005216fc05100a62e4a116d06b017e42aa0d6cff31846300c5e89041172a309403380530882033c05686cd0f9e1b7c383811900a6039c0088fe1041a02fc85f4015835a421400a9053045a0a747f38bbd053a2ed42f1821f0aea2f22116c015178a06b4842905315c22f0c1a98449053a2f045dd828318ea41d416f8bc717920f0c1168965176508b602a8191019e438a00ac22d188a04cc00a422d802a08b4099911d20c108b600a822d15290b8e0ef8f68845b0054171822d026631641ca8a0118950e5600a8133189606b400a9085045a19ec8398677072a09cc01e812501c242040eb828f042a017403481c90386025487a840f087e0eb4259439581c20a3c15d42e3802a2d4c0d68ae120ea0054070828f07fa08b41ca803d024a0b8c207908103ae0af4259c0150506065c0d6908518ea07248198245045e1c543cf86ef0ece139c86c835307f10e56070828f210a19ec33b9073168d0b8e311861305be19dc839855d15c241d4070805d026a42041f7802b07290b7e14785750bc508b60d68015210a04cc60e4015835a421463a867b0cee08b400a8c5d185e307c16f8c690b7a0b8c06f84b300ba00fc020803d205a09b45a78b6911c512ce6348c2f07d62e2a171c01518ba06b48428c75045a2abc16fc29d20aa444c5eb818d185e033484290bb15c2316c02a80ad0d9e1efc3ce8c1f167e19d433c866f0ce2317c29484e70a2a40bc547850d0b7e0b8c25940158cea19ec1168347035a421400a8c3317c2308c19582e114f100560d6822d0cea19ec1a3801505be1c2417086cb01be421402e83e90e211d5e0ef82068e2319d417086791096149c5498c410b7a0cac5f64709a10a3fba374c441089a324a16fc1ad045a19d433d8347210a005454e82de802b06b414e905500291b2e33c866f0cee19c401f803d205a010c5b4843b120624141f98900802b06b4570829d045a19d433d8347032e421485d8c7521da02ec05a80bf12160b7c4378b5d007a1c2436586cd0fbe1f3c37487110eae00542f1908515c221bc2b285750ec60ee402e476387fa0e9463d85f319051c2e7ff8bec89cb13945f280cb1695139606780c716c10ff6224844118f50c561e19024845b06b48428c750cde066418a8c5d183e2f5c06e844b09ce08b463482330b7a22f4817892d08c6316c1fe87650ec61f3c3ef87570d9602b40638b5b0e1600f402e812b0772318c2568b0e845b112c5eb908520ea2b8462f911f18b608b428a8055015a1b3c3df879d0a1a12e42568b9d0256318a18ac1ad210a0c5461182e121b62f8433c866f0cea19c483a8529190e1454547850915150c560d6831501ba0a3c842867b0cee41cc27288b5168f09cc15d48b581ba0a3c311861b007a01741f583d90b060852272ca9d1fdd0c560d6828f01ba0af48429075062a2d1c570886f116a139218ac283062a3094273822c968f0a3c82448b58cea19e42949085168e22d46124b47a10a033c45a8bd090df19d433c85290ce201546108c7b17be0b8428a886e95c3117c85c44e58332421463a80ad0d961f7c38886c90fba1dcc33d907301ba41d4147908518ea19e433b85e7057602ec122827300e200f402e90770772))) (q (q (ReplayFast.packedGroup 6 0x47208cc05102310fe603383f880fb018403e408180c2020216ac63905a90b4e31c82d285af18e416b44a78c6e129a255c637095512a631b84a8894b18dc25242d18c720b4232ac6330ca919663198658894718dc251454f8c6a153a2a4c6350a91152e31a854a8ed31f5c3d546e18fca1b8238cc7e50e311aa63e786a88ecf1f3c3c646d78f9e1b5a3b0c7dd21951a863ee86a08e8f1f743b047458e8e1d12398c7470e611c9e3a387268e3b1d1c38e46fb8e8e1bea3b2c7a50f451d8e3d287968ea31e943c2474b8f4a1dc237cc7a50df11ce63e487b88e6f1f243b747338f921eb2359c7f10d651c6e3f887b28e2b1ce43d047118e721e42385c7390ef51c2639c87508e0f1efc3c747038f7e1c0a352c7df0d491ba63ef874a8ce71fb433946e78fd619ca370c7e30ce51b7e3f486728db71f9c339460f8f9a183a359c7cb0c1d005e35980168d5f1abc00b46ad8d5a005a354c6a9002d1a9635280168d431a8400b419785c2065c141831687eb06341fa46cf8c72417224bc06d092d19b631d866c8d9b18ec7d246cb8c763e9a355c0df1f0d10160378404813301a404c409780d2025a2aec63d0ab9101e0378406881701bc205424380da090a11dc06d047508f6036823c847f01b411f424180da090217cc67105f1199631d866489df19bc27744f18cde13c2279c66f09e513b633784ec812b01a404a409380d2024a2adc63d0ab5158e31e85628abf18f42af45618c7a1582333c63b0ccd19ae31d866a8cd318ec33442ff8ce20bfa17dc67105f50bde33882f682af01ac0ab415580d605520adc06b02b513d633784f48c270d747d545df80823e6a2dfc0df202d139614f905087eb018c0758161027d0e5634f869086931c940c0c7c90e3505fe0c0868f02fd0d062e6826c85bf1a741838f74846717342194209a0161cca0d6c79f0e6d05761a486830681056639c8768823f1af4056c7dd0dcd005608f8c4b002a047c6224015802a047c0d681a120d202b4842866f0ce201ac0ae8027041e0a7410440ad802a186c7f9811f20d219d40ac867b068641841fa81ad0cde19c403581a102ba039c3558ff900ce19e4309867705be30141ca8439087604d41f0819f0cd2072c5cd81190dc21efc36780ad046603245ac4233987612bc7b28a58835b056408f90690cea19ec1a181ad072a31120d6c01509ca047c7f986790cee08cc058805d0b7e415c0d681388b7f19e433b84391f1a10ea119c01509ca047c7f9806b0cf619e433786770ce21aac0ae80ef031204e4069805d035b0fa41f28432823f04cc0ac8015027608cc84290bb035a419462e8bd7185e01440c7812f00ce03345bc80e9026e318c225811e835b19d433d8159068e00547f98679035a30cc5f08ba5065604dc6448527095e144c55241ad82b208cc84290bb0cea19ec1a3801509ca04bc09b81ad00a2066c2ef80bd016201741dc844b0d962dac5f480e9095e16fa365c6750cf2149c0cd86cb019a0cac028806700d619bc33886c902b6057c7fd46cb8ce230ec2578513154a0c3c54546c9804e083a2efc01502b219ec84290bb035a066c02884e500d619e433786710d5605740c480e701a601741dc86c90bbe1b2c2dfc11b0dc21efc36787590b7e3e341ec8bdb17be0d441d146cb895e2fa2364c43f01860a7437483d92055177e00a86ab02be056484290bb035a066c02880670bbe03341958ffa8bbf0054337867100d605740138159210a30ec7b48c4120d906b60338159210a42ec33a867b068e00547f98b8f172e0cac2ef81ad0892434c5708ba28bbf421402a888317462b84864423382b200547f9813b05be08cc8328c5d181a2f5c617818f025e019c066827b16f203a409b8c63218e047e257811e846700547f982df0cea19ec0ac8347046630cc8238be1174a139409780cd06562df411681370db632243ee8a110dfa12840dd8c6d0a2e3e346434233802a3fcc33a867b02b20d1c8308c0520d20b7c03383f5026e06b40cd8233016203142ef80ac846700540ac861b0cea19ec1a3906120d20fd4097813709ca0fcc309805d077208cc1f5866505b508ce7f982df180a019c0d6819b0b7e1b243ee8773046603a45b98b7f1706144423a80cd16d5177e7f982df00d619bc338815d01ce08ca2dfc067104602b461b80cd17c908ce0cd8fec835b3fcc5c78b970322033419580ad0d921f7437e81bb0a262eb20acc1ad002a01ac337867102b206848844159835a0a3c84280150cf619d433b8233068a056483984b784e612ce06b82bc846706b414780150c46186c8408215003a009c0158fe1016201741198f8920ea0fac2c14233802a06b484080271fc23fcc83480b1026e062c05f867100d619bc0ad86790cea14a41198be1174a322428984af14a108ce0af828f210a3fcc87882332192014415e8329096e1ba403384b31ff512de5e885bd17d912ce38580cf222106b600a806b0cde19c40d681a102ba009c2598671212912ce00a81ad221629f4337867100d606840ae80e70036009c35580e11ff241a47f986790c26188c30d867700ba072425984b71f1a0fac1ec855b087616147f78207072a425c5fc8c8d16be40ec1258958896f0b7c33c867708720e546118c8d174a321c5af80650336046422380cb202112ce337867100d6057407390691fe619e433b829320ea) (ReplayFast.packedGroup 6 0x3b1a039c07310750bae2d6855a8597093467e42c98046083a09ec06f00d6187c27a407380de01ac0398857027a214c42686370dce1d444278c0d09e213ec3fd8107104d04f642b8503109d01ce0398861202e0b247fc87fb027a380c40b42c98d36405c037806b10a613dc279861f00eb137433440739fca01bc0358817203640943fd885700e6214c27b84f080e72134319813d0fc23f4438d8b59089604f43fc806900be01b4035885d04560fdc6658db105d601cc03a819d0c160b2c16485c30d4a175c8534e0380da01ac701822b10b940be0e98138a05711ec29650259ff2215a307c60f20431d44251501f8a0210e280dc84d099a18cc5cdc6e10fa62e6a6a8cd5f1aa2058c656501785b2405443047db85a61c9c3ed8656a02b19047ff501180d201b4138826b0b9637da803c7330e493fe6184806900d63fe2801c101030d2fb65f686729abb3eb43674d4f8a66152a66ec06d1a9e33740b181651ab933766a7806900da32a40b08cdc9fff18cc83f8ffb8b4e19527fcc4ff03a206127f9c5a10a951e1e25282d30e4e1e1a7f7c0190046080a7f6cfad05a13f9605b802102412ee636f86b90be90bae036806b05d62ee43dc4fe194fa09ca3e3c7c70dbd37ce36f87330a91353e034806d00d6332c6f981671a9d3efe39c85c29f5702e405782bc9bef006401182069ac32df42e14ce18dbe1ae42fc4c938b3a152a646cc93191a35840b28ce09927324c6fb4fa78bbe0d2a7d2c48908713e861618fd49f3307241a24f8d80d201ac27f8f87839606127bac16702c233527b2c0b9015e0aea6f1c6b90dbd2e765ce86da9aa72f4c2514c9d8d1e0d2a649cd5302ce333a646c16102c632ba645c16519cd21b6282886c9913012404b42e584561f8439482e483d307a40f5862e990f18bc0f58fba990b03942434c838ada0ea263fc0d704b2025a63dc6470d2d31de22f83b498eb115c242423b851a095c0f0823a98db34840188d8e98cf14cc2a64c639882030c0358fba98bf104c2088cb098bb0abc7c24c5b81c6035465b4c599bc2378c2b48dba9897139c1fc46c5849201ec36290a0988b1a8c361807c8f4700e43d14c4180da0a5c0614c3b81d203b46504c3781f63dba619c04f005930be0ed824b214130a605a80b30bcd02662b085c90b960262613c4510ace0e92612c0c1016a0844611c01d00b930860d380f50241307e0c79011023930762e182bf861a089c17b426584ca035c04b42b9857e02cc15c473f9f961cfa60dc5010122062260cc5270a52136c2424c178b4e16844fa4c138bb216642fb4c1189ba19b2607c5310a95303624784bf0949301629890029807137427f852698031a6c3484bf98baa1a5a469c29706492296033806511a62ed439c88a517eb18dc36f4bef81b2121a5f6c6fb02d50e5e31c86de871b0e3400f839697d31b7c35c85fa97cb1ef438e8f6297c3036404b4bdf8092109c5edc357071d2f5e332861d0ab92f4e3a886e697a30c3c1744bc980c201945c54bc7829a061a5e0c7e10e3617125d6cbad17692efe34e8522977b1b7c39c85c6976b17542e24bb389f62e925d6c71b0ed52e960a684ee974714f40164b9d8f0212925cdc6410cad2e5e14b8322972b14f429d802c972718742b04b8f86061a420e7c1cf0382030a5c5c2af04a12e26083816a9707130c5b04b7d8e721b7a5bcc7e105861ca41754b7385860baa5b5c1e104792da6033806116bd2d9e033806516b52d8683f865696bf11bc20d4b5d80c601840d9816896b714cc2e34b59892213a25a9c29705e6413a5a7c7370ded2d2e033844d0ec12d1e00d8202967f14040e68309018601a40c24b2b86aa0f441d747e7836a1f9c03d4b0f80920252570c6bf0ea91dee02884b90ef62abe7db811a953b00c402880c7152608b454ac6ed0d792a4e0b3807a951f09f4195831694fb18f41034a798192105401a8494940313fc0c44965807a0252496c293125711642f2490b8b9a10ea295c4db0a4b14ac3408524920b01ec3f381b692070374480c0431f31238e0cd8118917b01041f6805c8aff02c415d457d8afa15fc31748b588ae0ec2137c26504dd225607282bc910711143b0486f8356030a3c7c333056d1dbe025878f0edd212e376900690470fb409c433986720a4484747f185220af23f6c51708e91fae1a783a289cb06ac27247e9836e01f43f3c6bf0dfd1f9636b86c08fc71b5408647df882e01f23eec0b301620c723ebc0df1f411f3e01582068f9b115c1d747cb8a2e06da3e4c11b09073ed4356426988ae120a133c26904ce1a423dfc5730bd11ee639487e08f671ba420783788f5b144c25781b72126046a3d5c4b902351e963b090068f47128408647a19f82080a3cfc565076d1e762b58797869e0e92137c431012d09ae137868d04d51e467d7854c8f1f009c08a413f81da063435e86c3015a1c0c09f81b505ba0ca418e478d86aa0e4a1adc6730e8a0cba1acc35b06b218ba3c2c49106de128a24ac0611129122e24a848a845f0194117477b8896407a3b8c6711f7d08b60c7822c8edf012c101454d8c6a153209fc063027d01fe030807e81070184041423180ca08c20a0c0630281050e0318142874f01541d343a580aa0e9203dc06100f50fee03383fa874701541d143ab80aa0eaa1d4c05507510836029820c8237014408d411d80a2)) (q (ReplayFast.packedGroup 6 0x42b2071c0e3091144ee2828b2ca27316ac29c9132a26f142458b50958b56425289ac533102544ce3268582956f176455b4b058bb22c12898cfcb05ad070e0e182d90689441626384d115813f4e88284c113b9168e2488b591fa6128a1fec5a307f944be00f8206a25b1334255465583f61952600c63b180144ae2c685850b5e0eba894c47b09b2148a893c04f0879449623e9123870e10f24f0c50713c144865da85d5223f1ce43fa86969b230e2c10085609b13362434a8d90a23b18cc31b89d8a237176463d51178342030a889c38b087944462ce910d8dc21f4c8374fd7861e3f5a885c2b117d1442614682bca20f18d484b5105899612fc4de50f18996133425f8acea1c30784103506d8a2241b2869c30d068d42e639c88d4a15b1294855c60d05a5425e2998bbc97db18dc0838beca0ff41fc32c50318a2240c42898e40a10b133425f89e2a0db14545f3503f899613344e150318942144c6b24905818e24123d6c1930f593fce01c90f09fc3033485c47e9818e1fa27dec6851fc115be323856e8d8b0324362477b833a1dea641c0eb2155303e01990969807066481f4bcb8396300a5e2c45119051f7e06587de952700c4549422f850608ba452c4fb11492f0e22090d2977700c48564bb78a0241b2137c591181d036606c826e845b01441164ba981ba2ea238bc0630cde019c5e28fbd178601945dd9085176e43845e586230c361c5a5d2c66f0ce2056c0148335017e10340d48014919b00f481847b78f6e233404b42418812101c0158363174a0902466c01d003e08f40608406914f182427448a5829a13c2446c14d09de18b47dd481f80c601945b947b7816602d411e802b080d1c5e2b6858d114905a638b8ff302d11db60b58107114d05a6446806300ce207c3db86390d1619fc0308b6908362324231876d0a5a06bc0e8880f0ce61bec0b4481f911a1edc31c806700c2207c46686df0e6e10741ba88a6903f44144468639103e2f267bb8bc8a20b223444250fb915e140c45f4ff38e6e0e5a5bec1d30a4d223e0fe82528edb22343db88a70eda136c447476d80ce0184236836f08361db43c08fc3115d23362e588cc911b019c0328bb50c722df2444c4d9111a0dd444447b78c72019c03287b70b9222645b3cb7d176920d67bb82508f6f1edc31c88cd105b2df4033806517691ede41a882d0b9a1edc44c483580ca01840fe82530e3a20ce31c8672905b207c3dbcb670a661edc3b4881383f63fca38bc717106620b42e68812906720d4882883300ce018420d876b0e3643ea41ad10510661c5c2f8863500ce01945e08834a20b1c5c2e588138556204a87dcb6710691c5e41a85d521f61c5c40950fd8f7a1c74128471780ce018403282510e2e1c6c5da50fb8b9620cc41a8b670b421ed43e185f6a1e70a3c10a50f18942043a876c0270036081a875c1df042543a61a783a6a067117453d4ead83ba40ca6fec04b0229322e7888f1d0b7a3ab23a1c743191637f2871c59f0b2e169459c4adb8b4e166456d50df81ba0af286dcfbb04ae1dc286cc5a90b4e2b6286bc5910b3e167456d4ad795b2165456b496581a6259286ac5410059434e1a8841107f14346193832506023eea824c5732091125e0f38496a19f00ec1e4854706f1238686788d903f62382867c1f703f223aa2f1c1ab064917862f080c10bc543362808188a173059c85c50cb82e20252864c49109451fa601887e8a18f103c1c750bf89121f9e28d87e6a17b063c066900099af080c2b047e78a3e1a423b2c167018e1f9a3a1c16702c2335a28cc3310a321d943a147ab833a1eaa85dc421071d42e6126807aa15b059c063807ca15700c40b2810ca14b1b5c375411f8072047a3f4c1670fd1428620a807c8fcb00c406387e4a12f093403f50958a72156a841c50d0e2a1b922b7c5d90add41ee1828156a0f31c9c16b433b8676225283bc18f037541d63ac90231f6a40a4005811a9bf314e42ae4ce38b7616e429c85608b171c8416b45878b1618742c347e582ce1f92668ccd11bf205946714cd182ce05846684c1f850e307a836c5cd012210f2835c19521d1419639082d08fcb01f43f2810c95c32b8403e50618b961a4282fc2b10661417680382d0a0b70834802811aa0b3179c2c547f7865a1d143fb4c1b8616306a82bc4fb0d21414e29c85889fc31a247f04a8f83222a3a820c30305f1047e065819902ca139c3ef811f2081413e1a783bd0745412622f83b0a08f0d5c202504181d605940a04f81860a3e0281fc4e702851b1613c86c4a07b0654076811aa0770d943175035815e0d5c026802ca0670a0410640f981f20482818c0d300b9409622e8365080d406e1f884f09ae3073c3924d6d8dbe1ce42e047958e721e526a3cd6d1ae212c46a350178422008c06146f38de605a27f2c67106021a427dcc69d1f713f7630582d48f0f14cc2a446058c0a181c3c3472589fe14a232ac59d0e4a1ccc2a586030c1619547ee82d48e4b1c943ec82d50c0e1952701c1a5188136c6190829f0bc51536304849f0a9935763e185fa99fb1a3434581850306011404b42eb8a720baa20fc6df0e6e107a46ac5d30a6a17021c4c30b0b9a0244138438187020e24016485786860a842fb48538c723572427c5d31d191f163b487c4909b166446a483b8c723fb23fcc69b0ccd0fde7568d210492) (ReplayFast.packedGroup 6 0x169220cc36f08d6128c20c87370f051e160f791a08b4b16943c291c3099a45f23c2c3050b4a29ac31c87e10e363db437387630f0a133c5698abd236a2b423c2c6390dce1d4451b8a290f0a296a2d2c639148a141456185a515f5335e3ed8771232a158400e868b0306061c06a8096967f0074015838e964f14f429d91ce95f30c143ed85c90ab615741c18fc1239d2b5628085c9011a444a4e1c5010b92007c046838b22b11f6e315853d23291f6618282f90af20b348e7432d85520cb2327c64f1386476c4f9464f8c9e40fc26889ba8c9f270426789d2810f129c04345dd87fe10ca253c5c922f62292230c06900de02bc05d8fa4866f123c6a9408799ae0cdc8f280870392118403580b7017202ec59f446187160e141c185c92396473c0138ba323be456c51a4337866e475c8ea43378b1e335c1c2857707160e0c8d5830523ca021c7d481c908c20cdc2bc91ed0c4218fc17c8177094d15e603591d28aef2b54878910523c5129e04381010c72335c1b484a70aee459c86d8afa8aef14042e486570fa61f643bf86b9225a46b421c846315f215462ea85f4894f021c0808cd706d2129c8cb8b26894f195c3e9877f0aa2129c30687da8aa32bc42848af688c30e2c1c1830508c215448f091ce8aa30b3c7d9857706320c6c1788b3e88c3155c2a8838b070a0b342ee864f0af207b4230857792060572230c501060a0bcc8b9805c810f172466b838307160c1428091c9010e11848f291ab0aee0cdc17b862b059a080c2ae45778a020c148f4446183d6473a19fcf5b0a2a394a043c3050a0247248f28cd707160e141c191ab0aa2155c8f7833f066e060c0c491eb028a021c5ef842d23da188432785710aee11848ba91cea3df335c182850123ca47a61c284e123d147b68e78027093a17728f5c49723cf472c17b517583da08e40614ad5a3ce45d456a51e98392060c6108138a3cf2bc458084c91589479634f91aaa3c301ac0119194a3bf14042e483050ee205dc4c9843895ab2b542608b1899af477c2e48cd7227a193c28085c922b24784034808d0bba473a8f1caf5098a2b1a8f0c3050c5218b424e856102921dc28efc5c923be335e015801f0a76335a8efc5c90a0223348ac48319062473a8eec46f08e626e28edc4c513c5279e49f89e9136226fc4f382af08e6174c77351d98a06278a8ebc5070a0a276a8eac9e50a1227728e9c2f905f601b48e551d180d601b417d51cf860a472c0168149232938e628985111c71473671d85151e5d472e16682cf005947260358069030d471e3228a129fab18e47ea51c5855e26528e1ca630a0629628acd15908754706146823ca37f043446f81b6a37b296c51b91bb8fc23f447b84c1d86ae101a2eec63d0ce20b3429e862e8a6b14d42ee8c1d18f546e62d5866aa36f1fdc34b51b58baa0fcc7be82d50b82089c186860905f604ec7b851798ab645e42b151b383ee0b428d8c5890b0a46be22f83aea35b22345228505148544f62e4913ca35718f42e48f80a353163c2fb5003844e464a301c1e504050b562ea85c10c061a5a129c6390db61b7c7e5818105aa400c129474183021d04196500380e2400a8d3c4df0d9941fe2d08fb08b4b13442d2907ea3331b8439e833082db06cc8cc816ca34b0c347c251a383de14e48d0c58f0abd223627d888d048217248bd4af98a0a2be289bd1371649467e12682d6a33b16747bdc6411ef5466e3228b609ef741bc7bd87d30c1641928ccc6390df619ca586c50516193f767e58fdca32f14242828b18a32b3eec17c82970479464e18682fa9e730f341e583c51e713f6e37c8fda9ffb177446a8ffd18f5464631c86e0a1b7140c57a502189262bd258ec6430c8a2c723d7d0db0ac11e1e3c390210f5d463e2478b109fbf14047ef518d8c6e1b820bdc17b04e53ebe7d78786a3170dd46a94f818ce23e024f7c71b13dd46262488d52a30f142458951859f96181c16851838d2a3e128c0c6110c2a160a4f7c8d513ce14144f7517f844e2d6a5bec68b0cfe13745be5081803a42025d1c5630aba0e2c5d1514ba2962bf2803d00705ad45f63208b60a2f70c1427c83ff029a223427786290c5a1dc417c8561084e06148b98e02a2f318ac3b851778e8a426a8bac4c3099e2b2a6a9c6371aa545be3388305029a45ba8b9c087038e06128b8c5dd13dd223627d8305111940ee1b1903aa0f341e433950b9a1721b7a600c30118011ede26184cd162509063db806f04820c140a68185018202fc7e681c9064945be27786170d2145b60238094922b131c48a516b898627728b4c2a104e1150e3738fad05a61d4430684a886cb0d942a150ab820e42ac2544b618c722d828b3cbd3095545268a48b2ea2cb0d7422d8406a2c7130c49051618a66457e7d7854a9adb14cc6b64b8f8ce22e3a8aec4550911456e05a840ca2b3103422a843ca2af02fc192515580521032586c5071619454e1838c00a2a30a34121514f804e00a412180c1081944fe05e80bf227d2dce09d8b7288fb11f4061514d8c761a64348514b898e2bca8a4c4bf1635451e0df80c2a28b040409d81869f4318e47d051438ea21eba453c45d053244fa3cac8a70bfe18042e3879509d1229e3f08bbd1fa2229a8a0c36506ae156a0f5c1eb03c2157289fc24300561032569c4cd099e2b4a89ec38505d542b63e987210efe)))) (q (q (q (ReplayFast.packedGroup 6 0x260e04690cc892f01bc061431b89f605341828401135e472a18cc4fb029a18ec0438305092e1a6c7f28bb30b9e18b40e6c1cd23c20be418d83190ea3030c1ff88a4892f05341828bb30c5a478417c8fbb052e125c3a8488f8ed209ba24bc14d060a2ecc3168fbb092e089c17c830d09f6260c24c86290c3e211c05f81bf13760614278807107e22d6c3de871d111e3ff44c44983829a211c1828bb30c5a0be47dd830d044e277432489be908f021c42389831619211e4238bb30c5a141c52b89b9860a053431a87e10e363eec11389b893cb04ec0c1498393061a6c31d8305029a13ec5d98fe50c5a3eec8ca801d05b207241a5818518fe10ac45249db856216842fb47d187e20abc31a86730e3a09540388f630dbe1ccc63385bd06d21f444bc49d780e20da41f887d093a3175452b49c98c92294a4c1c983108d271e32489a084a707f412949c18c6a1b824dfc5d5223e170e29985c29377437489549b98a6626ce2ea85c2936319c4643919484833eec27d814d048213c24c1c9b1010e260c283897c9307260c0a68305176618b47dd82270c7213ec27883f120e22ef430581f704a526c60a68305176618b47dd8227130618e427d84f107e2425c83849839306021c28389de935f044c046818693070c1427d8635029a2ecc3168fbb0cb2089c0df818500e226644c185071279260e1578834927f13ec0a683050cb206fc278842b030920c63e285fa8fa3118c21a447d8dbe14cc7df447788ee11f23c1c1fd1fd9195e1b991888c9f0dcc4dc433787e60dd486485a30f0604ec39c917f1f750ab61ba83368213156c0278202810f193c04341058fa2195a043c087055a26aa043c2ad0212279408289830212021c08282ad0b6227444e386370baa11bc469893f12f226c2084c105055a141408489c3010e17241c285b10ab614f429d883082131414156830513a618dc0844983870a270c2e48087060a16c48bc855b00d62c9a3e0d1770ce5041608280868f0b0aac2fb477d8daa1d52082c2ad020a163c2d5877d0d3646ac8eb89c913e227944e083f322e211b44f787c10be91df608285ab0b1e0ab43be91ab0cbe1e144f889b313a625048b8863712770abc3e34785857217843c289af1276275c4dd85d508e60abc61f8be88f0b0ae42f08505137e26c44f4893f099617541578eea8efb04142d582ad0efa27c44e986370f091df624082b90bc214144f34105855a1df4082850113861724230898313e226cc4e9894113ca18dc4ed87e10dc219cc09d8fd10f861c745ac83f11589260e15689830a0a27424c1c77d055a18dc28289e9127e26fc4d884730baa25e61578ce0820b0414156899c820b0ab418291d713e2274c4f2863702091df615683050d3646ac8eb89c11392274c4f2836f1fa627c486487830efa1ce47b68fd12369234e26f82d90d951fe616c87f88aa311bc2a8488d8092061a156c64f055a211e28287db8a0e293a3ecd1cb0cb33eec46982f8894f176476442ad860a29a431c86e10dce1f843f987630e360ab48da864f14b50ab632c82ad0d3646ac51b42ad894e18e453486e10dce1f843f987630e36193c1828a37236a296a151c2ad054625723c2c3050b1e1b8437387e10f861fcc3b1871b0c9e17542fb82ab12e246d44c144a7894e1e144ed89c30cb21e1431c8ab5060a14042e486e10f8625e436d87810ce61c743f991ab0fb616ac3d085d50ac2211c1b48383092212a43ec8101061a061c63d8427156622344c4497992f22a844ed85d5055e46a255ac98b156a0abc4ed858f0b561b8459887c30bb217da4edc5010b920c148bc83850716118457c49678556255615889668f0b196409d814d0f0a1a6c8d5913712aa04ec4ed49558c721b9c3b189548f0b053409d86390f0a1b9c3b1913713b62552561c1df0b11276e52d8639092246f24aacaf715ba3dc42498af08f0b05343c289db14b6175431c814d0dce1d8c339871d0dc21f0c4e1813b00d62d641f88a170a022b0c4aa488d855e2232562c5d50a022b0e1578b2711192ab6466843893b714040a689c3027601ac31c8b2513162ad42488b27055e1b8433986e70f861c743b184e907e2460c446c5c90bf217dc231858f0872157403881ef04a91e1631c897915fe2a848d682af0baa378c3c2484793062ab415785ab0cc20ae42f08ec88f0b14042e485f90bee118c21983850b522b123a8c3251f991cde1b78fc28cb3021c327c14d09f622342784087810e447432c89eb13a2193c4ed4659810e19648ec89f28cb3021c88e91d713a6193c4ee410993e22724082c6e70fc21d8c7b6871b2369021e04381050212298a322d1c314d5042631c86e70fc21c6c7b68763060a042428291b515cd042689d8b34820b04140848a43099a2d843228a4e894b19fc2b1441983c24702084caf70c72193c5854105810e10642358737099a124431c83b9060a1b9c36d91890ea21d8c7e587d506d2129408081050212211c568813b0fb62b0c16086590f0a0b42568c4cd09223dc432b86591ece468c58e494d8a72157a423c369099a0c142a2894d108e04ec3ed8f670f0a1962423c847109213345ac835106f21d2435081f31ecd2b0e1828cd68e6f18e4528864f8c8a2e0a2d2c4130bf111ae2828a44883311ac04389a50c9e16944d1899d1336124420c83f3135516964cf846b810e) (ReplayFast.packedGroup 6 0x2e0e04a801f080d2de61a783bd16c312841bb4b5b97762a541164aaf88a20ea4074819b155d2d1e77c856d1de10b9e16182e6966b12e474141c38d36070a598c4fd22512cb60188fe089e7024427949d789fa275a593c5cd1b212c960648c0e9527031c549449189f61242569c5cb15a526fe33889be9643014c60f4b1d80a2403221bc05120e910d621b868b08692c460c78a08961701047ec43318dc21b6c39e8fcb233e0cc257fc63722cd2bee466826a95f3041c8314af780d201bc21d4aef8c3e188407f4579860a02dc05c83250af12bb6069809695cf0c240e88a0095cb2e5c0d281a903092b76205801495a714f40ff855c95a307ac1214acf834a05fa566c02d0292474a562c1a50cb1093e115824e95630b0c5584abf8d2a398a55cc68303110b2e75282cb1cb12ace77786951e09289e0378a26928f0c3c4a34ab1861e0b9a248c14b09212a86348909d030929867348d1f049a3b123efc04f0ab5078e01a87de821318ac0f18108949706a47b74a43804e2d1a513c35700592826074811a93df0a5c12142318b7a08c24dfc02b004e19bc7b79009017e26be87b80148d6f1adc16849958c7244724c4c4b920d50cbe187832e930b3bd434a8f1a892f126c27d849709de101c0a58fb292ff0c648c78afa8d671acc50f4977861e27e24a9c30f141124fe0fb86ce914b2a8c1878a868bd702cc05a85ea820b190408247d19e2e1a5477947a7828e06fc0c147878312061c0df8f6e8f0704c40bf47698122407a3a8c63916f11d0618789fe8e33072c29246b3861e282a32bc4ff2299170e07880f30c5d162e26f86648a43190456941c7838e451a279c5011215125e27d84ec892730d45f44491893613ba23cc58b0f85090615887c6839b073425e8241010e10ae27f869d03a2149a120c241084718d48884241839a2afc25e8087060a19c424984230cfe19f4120852108f1108e249808709fe0c143388491092e18b430c842b08461a4224bc087127e2b32249ca630a122962120c08709fe0c140a684930cb218b41204493810e07042924491897a021c27f878288f3021c27f8305029a061421288a48857053427943379d8a3c4c2f88f1a863702cc0588324855b117424b425185220c920e6c97f039907f61ba8976839b07340fe8251055a2934531918906ea28fa156c62d176509461608251055a14cc53b42ad8c6a298c18c8ad31efd0946316808709fe09060a684f300de0c6a0fec49103fa021c5508a4b055a2acc53041fd810e0b0419b825104822a84215847903fa0b044c4424193462a844a981fd0482289a23cd18906e6252a215c65713350cde043862105820ab44a78a43133e1a6419b858f0cca13642cf8a22866f07f429986351a9e29043d3864909261aca156c08704a30c1427f8671229a18b40a684f308563e1a120c37313dd07360e68491060a094412082ad063211e419b876888f314245714241860a0534120425195ea2b445848af50c920c140a682f91f760c3411389be839b2afc12881cd08f22c842848b2c88f30944043869d03a213fc2e183190a122bd43c38479159d170e0e689e9130909462e18b211572142459691c5132a021c27f8305029a0be48ca8fbb061a08e4113875103820614038874104a1170e04384ff158a2b742e183190baa14244c087d11555170e04384ff060a2ac44c28b11055e19242ea89eb03fa1c6434b830d05ee089c5f285c28fa31f446a98547135d2b76182814d05f23eec1868227114a0fc45ad87390fea2fe4569c64914b12b1657a897b15460abc5628ad18a122bea566c4ff22dd2b1604384ff060a053417c8fbb044e0a5c3a881c1114a06141f8807121fa2d6a4f8c64d13e12afe0438ab58d322f2a559c6570a122b32550c69909fe44a23c3c3730b3e1e1a4f8c69909b227862d7866493af1a6426c902a839b0c140a681cc93731aec88d498b8fe61a5a3a8c30523c2021c0a68fc70ea125de1b98abe8f07072c29647699612462c57642ad96220ab45724491860a021c27f86710b9e453223cc47b15110c66248902084a711fc23c80c2810f1e0c12980870ed20c6459787b715f91e0e12980870ed20c6459789ed23362c4a3b4c08704a6141c529425384a61da44c589f08ed32a844d2825392ee26e412982c10f061da44f047838c6a1e0a29fc53f21a9094e4eb82531566262e4c581fd233a26e2559c9d715432acc4dc49d784a627c4129894113ae094c18c89f284a7141412949e1a33625424ebc5d513ad25de4dc897706322a824bbc97f1371094e4dc825312ee25fe31a8b9a84a726e4182814d1f7627841298ab30a0e25fa559c6410a660ff2129c22704a527860a6822713c12a862639085139d278627d89e092ef131c2668aee8ed3131c266897684a707f427d814d0c6a0c1412986db0c161da464949e18c6a1b7c39c89e120362d6a4f7d05d18cd26e618c808714e20c6453589b90632256a4dcc9b9058218d43c189ee93730c644dc8319238527be18c89ac937326e453b49e98baa16844d749e7a11a11d24ebc59d135d26ee3a386bc935f18d437087e122c21f0c38d85f7048e170a423d1850db50c6618c8847010e299218cc847063229a24c4c6351fd91f4631a87d11ad90c664238a51108e0c642848a5a8e3314cc3f987f50f521c643da86b918ce09542e089d70bf1)) (q (ReplayFast.packedGroup 6 0x2bc00c805d064a234c4304073827a2184039880b061e1adc036822b10b91ade039880b061e01a403688170b9609ac138882703de0c2c1618fd70d6e1fec0b189cb1a1617bc695422b855e08aa405c58f101601bc035880d0d021a6443884f110d920362c7880b015e006402e84df0b3219943268874901701b403582fb119e1a34341880a80e701cc41f480b815e0064011805d09be080c5eb407380d201b443980730b960c1c13844d9815e02dc05d80b90592179c2c3422b84563a9a09ecaf3017602e405b80af00d20064036802300d6163c02e82c909be234c19282bd027a1364310864d11760bfc099812f02fe081c40e8cdd101a164c40544d98b1e02bc00c805d09b22e3445c413d80de01ac09e86650d0213c245dc06f0c3e01ac27a864d0b1e19b445cc8bb0b22231428288b89177231c28288ba971b02ec05c905896cb058c0db431580aa032c18a47f58eba1fd2439c06d00d621ca467c06d00d60c0c17d487386020bea40ec06900da09ac2d088cf103a08ac4394af38b4223424eec2bd04d5272e05d80b90bcd26f62e48ba28c9f17242ad46438606190c11b91e68c8700b40a991d2858f035c04a4103858e040c16945958c6616543e3459d84b2413201bc64f1395005e00b863b006e27744e740378c8600dc250863d0c76167458d81fb0c7a18ec7d88b1a8b3b005c266859c806f18f431d803715e9248e87a8584802f005c4de81cb0c8629042508b65124527d60fd8b02806f2bcc01b8f7a937b005c0e986430c760b6c4e789e30942133c4de8c4707ce31524eed08513b927b64fa81f9128925064f681f91281153e158854e8f9f013c3e78392930f07ec0fb898696cb07ec7d843a78c160b4200bc643097a1a1c33e801709420e9c5b28c5518e604a44c98baf0a5a3244588818f0a2e402c380903f0f952d96321801709420e9c25e86870cfa120c1f383eb188e31bc29681290a2e2e7c588818f13ba15de80581070e021f2a241c63d0c7616ea1fec16711c10e9e25e86870cfa18ec5f58bd907ce264c2968576802f005c01bc63d15e607ec4e74017806e190c00b83a717fe2fcc0948b9101d22c4436e86e50daa1c441fe88cd169a00c40b3810c87fb0ee41f584d30a2e2fea1d3c64315e20ee42418c5502522ebc0748b110dba1b9437486d50eba1c4426985171922264c1ec8c7319020d3c1fe83a689072bc431e8041040e07840eb82050b7e2d942414af18c7a010410381e1040a1a2434288cd0bbe09c2241c3b907ce120c0948c47189e312428b844309a6413c44fc7530f11120e44f88a115e2145c6378c79174e00e41a780e909063a7200bc63d0c762f545f58bcd025208142df8041171a2f8c103805101d2075c0f08bcf00ca2d945ee857707ce2f6401c8bbd069e005a5b2c6890d0a0f745d488cd04e100de32184bd0d0e19f4287852d006e2d945f585bf17992d9606f906b146a233402e8bf3169a00bc09480c702ce3ff45c84037897a1a1c33e852d0a1e190c31e863b006e417483588cd0b7631545b28129018e059c7fe8baea0d7190c1dc83eb09a631543c481290dda2c445d7505d8c7a18ec5f583eb0b752bf631e8afd03f6274a7f9c4bd20da144c5f14b178ea61d22570c0cb1766104c5704b13833628222cec63d0c7618c45788b19162612842ce8b16924718f449189de960324c40838b008f1b010c3c64923820e248a321c63d0c76169c2d08b1a87fb18ec2508039069e0dec7f98af50a62190c1fe4b7980722de281fc9dd020e2bc268fc5d31a3e2352815c23705f940862e5855c906311b42fd454f9062153a80dc2c505a54036345868d030940260158023003a0c148f34ffd81d2063c8df4f4789ee13fc0ab4d698d161a3c1384aed807a2bb24d7c9af06ae0052666cf471ad233322b1c5c90ac53d1e0b38ccc9993059c0b08cc89d3b12c458847f58322033c36846bb8532090a16ac7f50e72170416a85ff0d751fd63fa86df0bfa1a5a74dc45707693a5674a8e6b1d8e08647454e959d2a087c10d8e7a9d2b397410e8e568b3b16747d74df59bea3a6c7a3856d1eb137d66fa8e950ace3a726fac56b0ad23d2266fccdf1965359e3e68d63803e01726acccb91ab2058c6b34cdf9ac6058c6aa4ccd99be05846664911877a12844884d6982ca37d26adcd691976058c6ad4b398b4e2ce26ffc16702ca37fa7f6c1f703f227d27f0cfe1134e07dc4ab4fe183f607e449b46038082180a59cc5a10b322ce2164c2c901853f6618481849fa7079c2ba82109fa3138c0ab4fcd850e1d827e1c0b1017e12127dfc06500c6332a7d4c9930a593e9638486c69f2b010410382030b96156a7c3c0df07d61224466848108aa10ea7b3c6990a591f2e06787ca9ec738e48e64ea58a7216ac2ae429583ce0a541074e5981ba421a6c8c45b06ba0eda5aac0e516a91fde88d82b10fed35b614990e51f291fb61e087ec9a9f0a7410a48578cfe42523cdc50d028240643cd47c5861a1f0c42b45f58bea1f142a44d1f882217d266bc6332219324e0278a2697df10945f744d98d321364332447d8c6a11f2643d1d301ea00b263dc56d0ad23c2a633c235010d30fe1a8803b0d59005e3ae8016986b19b42444c1f8822433a607c3b70056084a5f2c19d095e28225e5c44f209d2ef622184b1209d2ece224835307452e6e075818d0281) (ReplayFast.packedGroup 6 0x262a052c1c3196e16e419d80110346328c08b8ca700a6062c143895d0e0614540dd80b1017a0ca419582bd195500460e18cb70b720b7c6598117194e02fc0338063014a32d4650835d034e06a464f8caf002212bc1d783db1971068e0e18cb70b72045c653818b034606840d28595193d16e606788d28677159416f8cb3038632dc5d08ca30b720f741ea83db197632c465c851706760b7c6598d91038632dc08b8ca700a6062c05e8cb511720d4423a87770ee61d343b08c1f050209ec6528ca91956078412b823c8b730b7c65980bf07690cee0338ea685bf0b7c64f833b025616e23cec3bb0fd516e60e18cb705be327c0d18ca30a2a32e429283c1095a2b2a19dc1c3196e110c16f8c9f034e3284031818b022e329c02981a31946033c0d58caf050e40a481180bf017a0ee419d8cb9095a0ea45e285650bd232f22caccaf194230ec143806316390cee1dc83ed07ca32ec3ce8cb085bf2bf446984b1038632dc1e08443022e329c029818b019e145c44e86e520161d7438883a307522f1426a800f205209ec2ca41c3822e329c0588ba11946070c65d821b195a329409b8a35025232e41ec82df193e32cc3ac8fb511390b7e0e18cbb022e329c1dc83e907b20f8465c8cb3196215ac25690e883b3087465341c39742328c08b8ca7168a2d0c0ec8cab04f603340e141d987d602fc05880bd0576225424482df1f85070e1f581d920b2018c0058ca1034e06a464f905b200a070a0ecc44f207e32ca0e1c117194e16fc65281d907d602f410682190aca32b4655833b112a070c2dc5059822e329c029818b12ba3ed44e58c9f1742328c08b8ca720b630ec0d48caf20b22c8282dc18b023641662578afca07f114c2258cbd196a0d748244fd383d2090a753cd9119692f6606688d39742328a3c7c6e50eba0ea208bd0c1017a083c0588215197a045c34a8cae8a83095c15d41e780e6030c1488ea6822f077c14d85410056008c00e8ba100ba045c659857b17b20eb41ea8cbb10de157c09c88d30f1e2f8a08bc01d00ba0ee40f38ca9197a0a14013856508a23f4c1d481171f2e327a08bcba119460a6c08b818f086e03340678cab196e0fa444a833302713f4e0138f97193e12c457e4f97835604827c5c19b19993e16220835107f53e0e1a983a49ac70f646b18f8a9ef717b465b4ea78bde32aa6acc29d0d2a32f2008c19b00a20034814900120860044106400d8016003482d4d51841a401481e4ba3974632da695c5ed1975317e06f8cb6940f264c65880df00ba281c65989470eb23ed408e4a078082329410c8cab195a03740998ca3043632ec00f8a071f1232da503ca070882019c06783dd120201746588c5f003e412465e8d2b194e014c1448cad026e04a465c8c9f0a2e0f1c0c78f969a570f742bd8c250761342e00c806f015e01cc65a8cbb00ba0fac65b83dd0fda32ca66fc0dd018533760c8827d0ec133360328283205131e613d82811956440c6544c3386ba3e221acc359186528062f98cba8fdb2fac06780550882019c3f68cab184e31e40c9902893e30c1450047ed93e2240c62f80dd15fa033c02a844100ce145c3f687730ef21d843818277216a06ea63cc9f1184e01540338441019e1d843b9835320460e942b28af3019e110465c87ed18be17c41f387430bd632f2613c27704f209ec13f8ca9194e3f4c65e4beb87822bf25d8c3a50ad632ea5aac18f0242327a469c01d03ce077c13580dd00ba32a40158bd917622d5465c8cb7195a04cc0948ca3193e145c028818f17d6328c0678cbb0652234c0dd86fd0666328c0678065195e0a0c59c85810ec22fde2238cbc97d7079c0ef8e5904d52f8e652821f19552f7601583ae97b30f6c5e7c3af016a01725dec5f119792e9e2f88cb6974717cc6554ba1826632b25c8d08100b92e361ea874293e3063c0c689f1193d2dee10e8219197632942f885bf196d2bf665c8af3826e32b2503c613196928162f98cb693e3308465049cb825232b24a3c56d069e11441d543d387a64122196c32d0e7e46ca468cccd1aa1232e50c830f1409231e50d830f140d23164a38948901b0c0c40648c19546243c08389b69177317c6cf48b99172369c20a8cb69173105c2088cb491632ff45c88bf710e62db2454c34f184d1d5e31e8756913b063c258811c90eb03a458e48738962005a438c045022921b6026811490c3005c426c63b10c2213425f84c713b12136430863b109a2bf2430c63d0c76218457e84c303f62cba430c63d0c7612fc26389f490bb2e8463e8b7b10b312bc00b484d898627ca413d001086e207600983a2902f1374332480d85fa06a417b410982120812405c30f1405055607d81548ff703743a1c04300b91ade1e48f4a89eb00740158392891b0c3c7c242c9820e3f5205bc7431ab101ce2d380b70d6e01cc037806b1152123416488c109f213c2164c0b70d6e0b24465448d817600941db889d119602ec037802500d60b2446084f509e20ebc458848d0d1612fc6a9836906ea0bac46842c98a0622c205bc073017600941db864d017602e405b80af0b1e272c16485850a72168442c46b780e602ec0128861075e27c41db44d98b9a3e0a230c6210c56160a09ec5c908c20e1457b40738b1e136403980b9015e006402e82bd0b1e234c42640738b1e04f4039422b99a2337a09ec0b9016e))) (q (q (ReplayFast.packedGroup 6 0x3ec65d800d0aca159c6598f7b022f037c6b1400d834632dc08b8cb308a203ec65d899319620efc1a783a50eb61ac40068ca701be03ec65d8ead043a086c6548cab194a0a342a0400d801a069607d8cbb21e643ac5f1400d822e32cc22880fb1976068c65b899319620efc1a783a5204601542e88ba1194600340088587034a048464f9073052a3fa40c78cab195232bc5ec8ccc834b174407d81170b0e0a5407d8cbb034632dc4c98ca5022e32cc2288cb1077e0d3c1d28755206e037c039801119522f8c0ed90f5051e115465a82bb048a08c208bc11708ae32dc0d1c0fb1a55045e07d8cbb00e6003408b8cab043a087c6538ca50082077c016835506c23e5208bc0fb197601cc0d18ba11946004406e90ff19be43d46548291194e01940ee8caf00a6045c0c883d9196e08342dc904315e503ee07d8209197a06b465983dd034a41220d6c1ad1956309c4e58c9f01f632dc5d08ca30b722bf40a9c443031e0f042588153001e209a104c1ad195603ec5d341538782054a0f3c3dd0af6070e61283b4835b2e846518d0b038632f40d68cac838703ec65b8ba119460044443819719661fb465a41ad835a03ec65b8ba119460f7416f41ad920632c44e58c9f026e32e425780fb196e32e41e38ba11946145c2928aca81f703ec3888caa81f703ec1f580df1acd03ee6138bd90b1e03ec65e89cb193e2e846518453031e32cc3eb84b9003a010c21b8cb1128e0d3c65390e70755065e22e8a0682a7063c25881c28233110c1dd879681f7037c07d8cab1976116400881190b2a329a08cc29d0aea405a07fc35507a503ee3888cba81cf121427e848881570394320400d81f632cc2278027001a329c3538caf001a329c0138d59041d00360cb8cab01f632cc07f8cbd0ada054c4e58c9f033a12e405580e702320034800415381f632cc4e58c9f01ce0a3465486ef0f5503fe0cb8cab1396327c0ce80fb196612e405580e705260c9c80080ff194200a4013806500ce32a40a98cb4832f272c64f819d01f632cc25c80ab01ce2f645d08ca316f632f4800802700ca32a435d80ff194203ec65989cb193e039c16e82f3195e1eac1048a8e82a7117412181530819050e227898881ff050c07f8caa8287079c65e89cb193e065403180fb196602ac073802100220a4c19381430186039465b84431639050e0f38cbd1396327c0ca806301f632cc02880ab087e117422c86d1196a32dc3ae835309722fac1d140ff81fe2f640d680fb19660084008843f08862ec207fcbd903ce32f407f8ca71396327c0ca80fb1966039c01480c1053e0a646578ca905c2065c0d6814308922f120f3c0ff194e0cec0f380fb196603fc65389cb193e0a3465481dd16a9079e07d8cb301fe329c2b6811901f632cc22881ac823303ec65989cb193e039c0108011018a16e40618cb708aa1dec65a40ff81fe009c10940ff804e1a9c65780ff197615d408c41ad9396327c031819501ce02ac58e411981f632cc65e84511396327c0ca806300a202ac0738029004e43146558bd9041e0a5485380c119524064170814309c610346018cb481ff272c07d813b0b1e03fc14e86c881ff2bbc23085830c5203fa07ec0b5075d03ee07d89cb193e10fc0ce8457196e16e407380ab08b632d40338b1c81f700a41d780fb0dca1c2c1dc8ba107b20f541ed8ca3196e32c465c8517113a262c65581ad110e2fda07dc9cb193e00a40088b4516860aa465781190152063c0ca8ca3194203ec07e83b70dc615f465b8c5b197a0f5c0f38cba8dc706b46558029168a2d0c1db857d177904664e58c9f01ce0462154c9cb193e039c47141ad9396327c02880ab01ce00a41548293051e0a441468cbd194e32bc654819b00ca06b481485b9196e0ebc1eb8cbb0ad23ab435886e311c51bbe8028eac855300840088cde835b410c3cf8eac832f1bbc0d690b303ba08bc1548196978b138c2068cb49763317c06143278042004406285b90186116465b42898486410411e40ab84ee009c107827700420044653827b1956337c6538287195e09dc0088327051232f422e8cb508be32cc1a98bc5196e0a04654827b19560a1c65780ab01ce0b741798ca109ce300c37586f1204605645e18cb112062fac5d84bc5851232f4008845918f12d5614484b90ada3542579c447051640a216fc5d90a2a06bc659844308c617b465d83ed1972149425685db115a0b7a503c29319bd262e3ae8cb1131632cc22184ad209d262e2f985f1197632f4469c5731b2122762dc8463196a22e42208474910f117c008829319be00640398ba919751c465d08ca307d603940088d0b0c8232f402e801f0e22329c44387cd1965221e5d08ca30326272c64f84b9140d1c4607283eb1721190614990508b2b086410e8ca50b7e32ea19dcb7b19550b7e2dc80551742240c6518cb103260eec8134231850a08c20e1c4370745069600f8ba91956309c5d08ca3019a0d7465a806706aa32c40148011196e10d445c844115e632e428b83c708ea221c3b98b550ec1068e008827704fe337c65541178436087465285df1955004600883b9038632dc0588cad026e32e43a183c7196102961ed86128023070c65b8445038632dc2dc8117194e062c19d81a3194600440528caf035606a464f8c3b0a2a2bcc65c84af2002046c14486e50e221354269918d0c82) (ReplayFast.packedGroup 6 0x12c40ef829520e6083c7f48d7d1b0609dc14e8d9500ca36b40cd8451104e03346b281331b190b8e11082e313261fd40998aab83be08844c99073041e0a7478b85ef1d851fd60ef9073041e0a745e542e381ea08841f283d513260ee40ef829520e6083c8758277053a159417185ef1bd63adc7ae8f4f01d20194258844f21790b8e6df8ee31db23b9c74e84b11a0903d6110807303be010407a42219326088417187f51bd103d607a8ce88feb264c0948f1485c70b8c8398cf307720f541108aab0fea3b1c2f88f1c8feb43ac2b281df041e09dc7f4844300aa04cc0948db51bca375c03387f51f0533ce0ef8041041e03041038aaf86ae0e142034aab9bc204a4785422184420f941ea89930772077c555829520e6083c7f490eb053a2abc72581331e152abe2b28051155e110c6808d0b09620ea48118d2b1afe361c6798d989a572c4c68ace3d02663bda685ce5302663c62680c4430dca402c3ae8d0109620ea2557cdab1eb63cc47af84b1155d3416228878e9a0301447748eb91e6633ce0688f8a95570f941ea899319e6077c14a9073041e3fa413b829d155634042f88f609a03033c0c780510a2e054c7588f291eaa019419584471fe241da679c18f04420f941ea899303be36ac7ad8f4d01d212c414a9073041e3ad47728277053a0194066900108a23d7a555cd011db90886679812d07ca0f544c981df03de082c839820f1fd243ac0918277053a04bc0ae88e3044237c46f485f11b8508867858aab1a0208842588f189a033b940a98ee895573cc40a98f3284430cac55591c7044133ce096812f1c6533a61c0820699b3010410340e5912a03040724ccd81e637f265ecdfd10da1582023c047040d32ee1d0822a997318e4083907887af0f5c17f4cb788ba101a178c4af207905560d482f102a9306605980c1183132d65148a6707422942659c0b1017e1222658c4110b8132be18082f6995b064c0ce8db4867f32b47278511067d06b60d6805c995b144c19f4cab822205fa63dcf1d18f63a2a654cf5d0bde3b8a3ecc7d9063d329e18f8ef2994b05fc0c484fb149503960728488994701940308d00994341f41124c9f895a12bc6e94c8988ba411a2a5c5a10a9531e631a8fae98bf017406e80df1dc517ee23785fa98b7264c7c34c4b81b628d2622cdff19d2058466c4c418b5a37e261dce691d8a08647444c2785b604e2612c29f06452fae181830721462faa60fc5d51771049e0938526932f307c38048ed932e23b408389fc97ef2fdc4764c1fa01640f25fbc30f11dd2fbe187899697d72e5c1354be3818e01fa5eccdcf1b6e151c6e44bcb9796388c2f78e50979717cc2f68e28978b3bcc75e85f11df10a0e14382831cf12ef60f78fd6976303dc7cb4af3831a2bca0a9c0cf02a5125e0138496839b15140e64ba788223e125d1c0e5113d03ee27e80fa8f3b110c3ce4b9181ba2e420cbc06f032d2e8603490f8973b11545f74b9b88ba43725bdc4ad179515e60b08b9a804b00942bc4b318d322cc25b2c0611f7d2d560d38ff48c1f18dc3074acd860a2b3224bc01b092d15e600c85788f4f13ec3d34085810a44925a2d08314112d0e309908b08712cee102820703c235a258ec0d5161d27ae319863913d52bf606a90ca95e7031c5b24ad783523102567c3eb07ce2eda14dc29b042914660d985189597021c55cc5cd1f012a3e1589198940f17645dc4a058c9a44e482982e31bf128062f88e3493cb072c27f84dd1ecd272e27f8fce931704044f249898b9a2e3a4a3c63d20c1238e2d791a691bf17542ec8b3a915313e42e48401070610ea44fc4590911227603c8f7704a9221e026839291070a5410a829b05ed09be803826e8aab15542da47ed8c6e2e722a5c1fb0a951e7e01a83771f4a01f22a5c6390dbe19cc3998727074e152a2bec0550af91e5e1f2838c8ef7063c0db47698aea353a3adc3850ac51d06276815a8e2301c412482ca8e1f009c0158b3f137a0e4a377c69d1fc902a626987890ece1d4c38083a30152028c0db46e3889e144c25683a3113e134a368c7cb11be1e8a364c44b18951ac60c280450305012e0258047030d19062ad853b22b117d607781568b73011404a45958e82284a0eed0e303b903ee308861b01f515f645484510d6915ee01a80c702c631140a042218b4e3fec38782208a830dd42a444a38d0210f2230c30b030510de231852487af41ec17b42998532345467982471a090f4e3478344874b173424243618b2214c42fa43598b96158219dc30b02923eec12d817e864f044460d42e1891e0dd425142df8b9a021a15ec5cd0ed10aa6222819f0ec10a6614c8ea90496398214cc24d0492396a118c681157108360d48ace8413033c44141dda1ae2b5a0ecc427191106b6059820e834b077c1ac41a38772184a07dc5cd1f71004614a907304e500360d2856503ba00341048caa801b07740068cbd01f632ec0398011035a32dc22c81a2835b03ec50041a581f632ec0ec81ad196603ec65d81a5194e15ac104821d195508260d68cb3001a32f407d8cbb00e62e84651801101560a4c0cb82bd196e32d419485b908860f0c1a983a5032614543ac87030375077607d8cbb03b3037406f8ba2835b03ec65d800d197a221c65581ad01be28120d6c00d197a221c655845f01f632ec03980110347030c14e81d8801b)) (q (ReplayFast.packedGroup 6 0x2a6e2d08a9a960f45245814079930201e457149319262247425f8926911f223c36d41fd86e207f23c8c6350f212a2e58f8b07097e2cca541c97b15be01e448e44cd9506130c2668a8a9017202c50b4f1d96d63b7617b83251d5f0bdc0d48fba9d1f130448e49fb93f60c3c5074de58d1e1a3421e843b1966037c80940e39be6038a6ced15d087532ee5fb89770b2a32ec4634b058182455a57fc5d516092bae2b485671d1d209e33790568a9b1b7c57f8d530e661532230c01f005601bc23084088d6f1adc79c8aeb1e820f0479e46b7904e1adc79f83c31e752bae1e383bd1e990dc61b88aeb160527f6508830f13f92bae1b7837315d50dc61b8837315bd16f67968eaf0b7a3cd24d7c66f1bc922ee31a915e802b19e43378677002a26bc76e425580f2095245cc8b911763672774c029072534ae34d8d2a9dcf3b9c2b4856b1e193b9e74185671d193b9678a8f03082e3482770c01f07653b7e82283b49dbb10f4204441984ae1062561c6290c3e2b0a76ccca91ec23ba42f88f5a9da704b47d3457f86960d1488a82910afd3aee33784fb128d3ae60a5802c883f0da420f4eb7919a09d272fc06d00d209ca4e9c8cd120609d2263ce5f139e131c4e94ce38b92338c2b149638556258a75acd5901c22b22758c27322a209d2756cbb7144e0af2728c1fb03f224e266ec28905fd2f1e2ec8f1a829f02f45e340218042053a387c0230e1d26f666b89bc93971a744e5433583520cd22a0c4fb0a81125e014849699af14ec728478f80c61e3a3c3d02d00362e9433d86790ce219bc01e803f0f0d0cc631c8330902f1a6440b479b83321e6a502c5ab140919062e4864086770b3c19d471185421c42387c01d0e1d321e0668cdc8413064c1044c3f80ce30fa467d1d1190d166e2cd8cd68c87233c3214e1fa3a2479a48ace1f099a2452754c01f011e01348ac4ced88b21212654cced19513a9e0e884ff15ce03bc7ec4e9d8cfe1a0c1364e9389b62efa72fc4cd22d52c8e75e85ef1df12c365868b22829f0c0c014801b23ce474c11a814f01851ede3db914a95872b0c7b54dff9bfe09b272dc53f0b09394e18589469ca30e0c3274e4b8a72414c1aa91b09c7b13fc34e8fc4862b0c542764dc98cfe372271ac5cb1f7101ce0158029003e2d042e58072950b02cc0608486913f30a444f407380e6163c1c08b950ab52a0e54184c7150938a61ea80f520a5387e8b18916984b06a46124dffa2da09c2625cc4b027137ce05a80bf03a937be7e485c29bd70fcc85c4de9820e1fb26f2c4f70d212c8e8c38b229bc313b4343862e8817102c1c3808f22b1375e1aa91ae9ba709b40238270994b006c0458ca49b931a2c296473f8d9e1cfc84c4dc589fa14b26e1c30b1b7b0244280818492ef25dc50641e584e207940234db58c6a37ca379c6f309d1346e0598f9c9a3336d468d84130822346268dcefd082e346a6dacd1d1e1e105477f4d999ede3f62564c30b159112de25b826c9ae306cc82f4437835e10da5e3c0bf1f8635c256cc5cd22a52b262e6809104e52b1e2738ac886c30dd41b041fd958e07f456c4541860a2f1a170c54122860b8219ac2f3066903860709108837b123c3f641b99e123a242b68f1a813f06f404f81b89b2b110c1d14d7f89c610126becf371d2615ac79548138f521c841d388129ac7181c8324d59861602442e682749aa30c2c2e586569a5719343344d17897237ba2acc5591ba9152629885910a912236026888c950311cc2378a809a1739743318e5e9a0b0ac42cc8eec894b16c425285b11a03199430e855e8a7b14f40ef855c99e74334280868d0879261e01f805c9283261c4a04929925205940b18d64925300340b08ce4924324a4284892099db17b42f98eea99d3259482684fd0465334e0359116979f2abc62a4b2f965e34740688d08965f03240658ec2965334840b38e3295df19f4344834a95572f3c00e8aaa955f168486c4aab841e03041d74a0187aa3f8a123c24719d903f61aa83d501f91ade1df86b6904f3d0c7a883bb1eb503d60ef804101ea06b23fac417006a0eec1a78119162e0de23c7c06100ce334a1ebc3d71edd11463c7811a85ab175416a43a988a20ea23abc30305ed1ad62d08aea80ff11042098475211a01fa0a1c0630285156625c84af1e4d05ce5978505165103d6875817301e9154e25086e282e705cc87543959b9a0e546de4173808205ca24dc4ad1b951186337862f062b126c18a4447839613fc23043958be2374218ac49900590b8e5008e1e84433c6c2f88ec481eb03d40ef81758082081c29c8f9482e7077c7fb40f5a1d6077c66c83d505c60f940ef83e7041e0a7413b80c11fd241cc14a8565044201cc1dc80410eae154c1c08aaf0b0603d40b985ed088e3cd46f78ebb1ea63d5c775819b00a201947c180d10d6905ce1ea8aaf088e0f9c2a9858322720e142ac8993135e0f942b287f502e625942f685f31dc23b4c18a8d1682e704445778719179605cc0ba81c907290c5676f8dc500ce0d4c0cd83148feb0f543fa44478886111c2208f4881eb0b8c1f380f5025e2aaa07ac3e701ea2bba3fac5f30bda37140a98ede85c70f9c11083e51326077c0928fe902520b8c839820f02ba0a743fa8bcb178a0cac76185ed1d911fd62d38a1e85c71b3487540f58772264c17180f51a960f546d183e51b52) (ReplayFast.packedGroup 6 0x31412d8e5700662c9412686c3092a1c0c28a81bb854e06ea12dc5570f9d094e1c88887081e2eec6ba41ff8a7a3da20e2cb87170a1a420c3c187044e2dca09ec2050572398205dc64d0cc902661878fce8113188c59385cb0112156c1c288cd0cf601743fd80b3169209c2044c6790b96022404c855704b602ea04cc67b0c4e188c30d86250b960c9c33b40898c462c9c33d80150b960224139809912060d02044c6790b96155c05d8089002a40e433d81ff119a04cc89e8db10686094a044c67b002a40e42e5813d011216fc0e2834703fe094e33888cd227a16c480a85e10d6631a20e2c6790aae10cc0e281ff0641071614f82ac827b172c33c85570cde02fc09e8029081a16fc219413d8b9619e42ab8af7126204f42df81c483ff175483441c5838a19bc0ff88cd0b62405432241ff816222f46e241c5838a19bc80a88470b62191209ec5570cf2172c05dc5bf0879005631e830b012202ec09e8c1b1b7a03bc0ff8ab909b232f45508a4b137e02f405f8015048637ea0ffc13d18360c2c6de80ef00d6094c564820103fe24c475685bf19ad094e1298675027a306c1858dbd01de01ac048863d051a24c41c188a909e640ec17a913f186d0a3609e8c1b061636f4077806b0176356414689c3172a0d641c1802d046e0af2146cd59051a0c2c09e8dbd04a619d405d863d029a27747e94253827a306c1858dbd01de01ac30e82531ab226f44818358857b42447b74253857a04f460d830b1b7a03bc035809112620e0c45484f304a644fc7b74253827a306c1858dbd01de01ac4988cd70cb6024445482bd01760514129869e857b18745938621027a306c1858dbd01de01ac05d809115920e240ff893121223ab445488951eea3dba09ec0bb0122140418585cb037e04f456a8bb7203e3f641c18641030e3ad40ff89310292052c15e914f0182423c1c446418b9604f45db83830a023f64088872a827b262c0e580910a020c2c09681870a0204f405d80910b963ad462d89931262052c320498b99ae0e0c29d85bf06b11cae05d89311d690af67a488a91d7102ee05d82bd0aae16fc5db40bb857a02ec18585cb0392306c6de80ef16862e542b08327870a274a15ec327017701bc05780bb1ff20af4279838509110c9e0e4832686b708dc0e6432f8c721f841ad86730e5206bc4c542e7861e0244197873d0e421cac831914505cd0cbe1979099035e0a846de8d5902762ef22a1c6370a85262e393898a88ef173423b8f5b1d59273631c8d610c163f5233bc63d0ac219dc31749759f8a23fa2accc9f0ab10a8e4e681f712e908a62dd8bce83e71b0c2258067018e2a4c4ae81b503e608a41518f789f1718d47c54ff589ce1e6a7f6c1631a4125166da894493db08145ff899193da3fb44c849ed83f627b2423c01f0ce2233402e80b501be3fac00a46338c66211c7ff40758d3201d27f8c64d2371094e11a82371386094c7564e278c9a389a49fc5390b5619348d88fe701820a741d79138849f0aac127434998ba0afc7bc424f83ee093c1a4893e8fe30c6c3f84ded895a12e46f6496985620aac4b44fe981b62402498c20103fe00b248ac915126136ee74c84af1b753f9602a8067089240a2251c67f0945394672889b503ee25a2714c27304ea0a3486f42eb9c520baa7efc6830cfe0ae484890ff04e53f762d59020847f021c11f4fd980d201bc21c4fd78c8a108c586473f85621cfa7e7c63905aa1f8439484e715613f260fb8852906316a44184f738c7a3dca7e2c10714993f0e31c90789f7f095c1024fb98ae631da40ec6ed0ea612e4227881d0f55237615888dc92c70ac44b14faf818243927d4c29521e609aa562cac520813ba600d8ee89eeb0a443ab4f738b923dca64ec6811939393e2278e829c4f16ac3334dfb912a0e225e5cbcb1c9e39542f88e269aaf09cc0708274864f335c1938ad2925324a46fd89291eea355a48fc505123d2b4e569802d040226f27d3c8cd08693e9633784f915b1174e2e98bb89bd313046f44fa388f617241c2904d1f453e762cc85d91bc7378c3c24aa18a0217245504f8b8c6e18e44ea4f87944e10e2776c5e111be3bb26dac97b020e23926a9cd530c1236d26cecd9d0901153631a83730a993d060b8827096870c240e48f408877184c5a1843a93e727cc84289d887a71a041e94c058c6a301245dc63511753e162ea89aa9f0708dc8044f7b8d5610d22bec7b10af93dde27f81cb15113dae0218392811b140404691269eb7140404691229eaf05247dd4f55826204d460d48bb8db63f7445d4f49a2aa3dba7a1c0df1fbd177606184770bb93d0608989829a7700ac897498ba0c6262c1734cfb99f615b469d4f299e5215b47484ebb8c6a1b6a48fc507123d15f6256856e8817007c20543bf877e15f2714c3e71c5132961858ca49bc319bc6f0457b831a15ea302c4cf0c093a9e2dd8c549b3301ac03784f0904f0c244134cbd86163aea18aca27062901fe065807e929b170c65e465383a213fc7538d988c0b041c30290ad0ca516b62d6894c92ef16544bb83a1118d3cf6466890304d53ce634782749d7b398c73f82191d793cc63a180db027126be34e89ae968b06745a249dd912a13ac15e40b980da01a405780b913b93cb60998fa8963f0ac458f4a97952e2a1c25f8a8c966716645994f2b8b422c0a58fc2ab12dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33d40348ce902be1dec3d286ff04ee44040618ba708be175c74640a38a4a035c0518db91d023a1c74483c7000a35d425084af1581035e0e981af1d023a240028d750942301c1ee8e8b0cda169c5478aa281470494292404598423802002c11d008a00a40028f891d05011602282ac800b0e640918db91c9e001204bc99715e500160988e8904a63a041de80050a1e12c43f587590e0e405426a408193263a1a022c045014633d40be800502621492022c0a319ea05dc700815f000a00040988e89008a115c1ec81231b721214076850f084a3a1427384af08961e6a022c1311d12020474080a319ea05dc700800509fe3a0c1de8045084a11ec74284f1095a2b1a022c0811d020d3c0988e8900aa028c67a817d1c2e05dc700818d00c601140af80050002025c07f826118fe395c73c803b03b62dec3aa80d70d4903fe2878e7b019a06dc380902316f502064c98e8701fa3a0c22180a319ea05f470b80050a1e057c06781311d120f0404040fd80022e32078c40f084e03f423a40a381e2028c0028131035e1492040c081031e1dec25882490df9028e0518e8100020f843a140a38146031c07840a3814604c474440a38102028c2588e83000a00d40af850f01fe01f436187030ef6072c70b40ff882e10547438c331d09028e01a815f01461d643618b7b03c601f47418e87081e115c00083d90909028e0af80050a1e3ed4381903d0ef638040b78e16800b058c1dc811d04a63a04002827302be0554207842519ea00d41ec81231d0636e4051807d103a1af2051c163023a09cc0aa8005084a33d41298e8107b23a0c0988e89024636e425880a3018e413c70b875902de3ed407f4155823a05540024321898e27ca139c001025a385c0b1811d07b23a0c0988e89024636e425883eb1d16001422a8253090e169c13985a10b322c6c89e8a8a84e7238c365866b0c3a193c1398599162a06cc49242739552164c55341bb8dfa06ea002c1230009046e13b80c2800b04c47448db9023a058c00284b107b23a0a002cdb91d0a094c740811d02c60ee41ec8e8317661d543ac86bf1f6a40f4700800502be05bc0bb8e1719ea00d406390a0800b058c1dc811d07b23a0c5d987591f6a094c740812d1c2e063c08d800504e6103c20a896519e909ce0b183b917661d6438387550dd2094c740835106f2108c28984d484a704741f08162823b04c47448e87023a145c078411d825a047474081311d123a1c0b183b91c2e033c1ea83e702463a0c7458db90962110c0a9818f04ee092437e90770be60ca486f8e7a84931d4c37683a30026046a08ec1311d123a1c0b183b9025a385c0408193019e111428884af023a380407682f10f5a1b940af870b049211d208ec253049211d43bb900b0239094e0af8177068233d2124c001081e105c2dc8cf482c700044c341558002115424340ffa07a3802078c12d1c2d03562f68e8c80ff105c3cf40018642036c70b819301be3a1c28a844504a6031407884750ef21c0c0db80d51aea036c70b80010162057c0b1807e81e3037c743841704e63a0206ac0df1d0e036c70b8515088a094c062803102ce0d04740827313ce01f2000c4e304920554700800119ea058c07f40018002138c0aa8e010492057c06a8e1702c235d4078887082ab0004124815f02aa0cd473f424981fe034c67a80df1d0e11140008253018a14540c983351cfe2ec46dc83411d0209242868715064d092605a84b9095e09247414341882e279c0f143358d2a30a474643278e0a06da156c03f022903f62208e8481af03b4040c1231b7101fe2fa8e008003000406f8e870a2a03fa000c0011d06034c67a80ff00c2015406f8e87088a094c06280b5010208243b98475081e104c20b807f1d09020615680df1d0e111412980dd1cf609f413c8e7f1cf203f43bb87752046440435f80811d0a0d4c2098bb30d920fe425c8e0109c636e41798b548103037c74380c501660c9c5928e5703c22dac35d824505e6035c0404327881e105c19340fd84a6037c74380c5016a302423a85f3081e104c74580fd1d090c9e7408357196d0bd665b8e8c81fb409465b90330ae2118203fcc1d1d010006000807f1d0a0bd407e40d782c6380203fc0df1d0e111403f877522021afc06b80fd81ba39ea06bc0df1d0e09f413c8e7f1cf2034c67a80d701fa3a0206bcbc303c6138c273815f066a380203fc25301be3a1c06284750826104467a8e8101ae39ec13f807e80030004190c0d319e90bd606f8e870be217cc74688d31d1509265958e888003000407fc0db1c2d01fe2f98e8d01fe3a2a000c06101be3a1c222825301660bd4104800101ba39ec1908e8500fe091412682491cae2dac73c432180b6184a17ac25301be3a1c062877308ea105c2098e811d0a0f54309425381be3a1c05a83b904a63a241e383c11d024224741425381be3a1c05a825306423a2c1e482f48643094c1dc8fb9055b0ab474642f596563a0215ec16710962c42156c0df1d0e03742f88e7a84a70ee406f8e871d060eec1e18e8104a63a2a146c12b1b71094e06d8e170326094a139c0df1d0e02d42078413183a3a12129c04301a633d406d8e1701ba39ec1398e8506ae04c40958d751b7203a412986c120161eaa129c253165a155c72b427381be3a1c221805501a633d406f8e870826036c70b80dd1cf6) (ReplayFast.packedGroup 6 0x3a341458e7f03562d447418163023a05960958e8882c700146ba815f02ce167467a40ab80123a1422580051aea02ac5d181a70a1e38040b08ff48237000413e827904fe39fc73c8e8d00da139204dc0091d0a264c74081f319ea23340028d7501d20024742844b07720f6404d8e8281e300140d7813881ab1c2436c40ad82be03c458740a9882a1f92052c045002700146ba81670025028e0638045919a33d2004c04519ea028c70b80051aea059c009800902fa0632022c0451d06029400440458152109474380451d020eec22180a31c2e033c207851508ea02b43bb40a98146385c0548e87019e064c28a80d5036e057c4b240d5801203540528e8281ab01147408701015b408c06b879c8153063400440a3826a002204ec3bb0886026e3d584b900fb1b943ae87ea808b00240028d75008a33d403e801302ce01fe09a8e1680fb0ab40044045808a00245ef83e307be3a1c745845d01a901162138c1c801301f467a803d01360024740842707aa2f6a004c07f02be026c1ae845b001238040cc80051aea03ac03e8cf51d121e8c36986ed015a2f940a08db909c610142128e870da2011203fc09b00fa33d401e80091c023a240028d750002025421284271d0e3a041e38511094201fc26984d7095e19440518db9122a04940b08e1680ff00146ba80eb0f161e2436a86ed0f462f940b0807e813701f467a803d1d1200146ba80011d0612b404d8095081e10942138e871d021e7458b8b7881373a2474184ad1c9e00146ba80091c0203ac03e8cf502be0474740842702de3a1c0d18511144a1e6c1f384e31d16322477385870e322c5203fcdb9008b049470b400981523a1c03e8cf51d120fc40028d750a22026c04e81711c2e064c03f80cf036e1c0437e900b17ca36e40d380091d02109c0d18045080d00260678511032606dc38086d70dfa01bc1f880051aea00041e387a30012002c022811b0411027604d807d19ea02a4743803d1d1214440028d7512ca109c2148e810942245c2928bbf0a461a640928909123a36e415885a7021639ec7458ba91d05026e03e8cf501523a1c7448511088a00146ba815f12ca103c2138e81007212841e3809b08ea1ddc3a6876706fe108c26b409b81523a1c744807d19ea057c1f88965084e3a041e380051aea00e4207904d0a22111409d809d0136033c0688e171cf6049412c90391b7239e472b84af03b62d1424586f2815301f467a800108aa1094054815f170502a6000807d19ea109422a8b8300fa33d421284551d1205c470b840700ff144c0028d75069a0d5c1ae8e811d0612841de84ad015101f603f807d1c2d01fe03f835d1f1201fc07e8e8108b63a240028d751d0e004c20b81651c0204946dc80cb088a12bc134407f9d123a0c0b18e8102de3a1c1e0807e82c73a0c744812502c636e2116c1251b71058e0028d7502172f947db8b7a80ff3a0c74480051aea3a1c0928db90a2212c40748443033a207422887890b36135203ec0051aea3a24063819302ce144c00981b702de1c04740902316f6058a022c7531d0a116c22e8e831d1a12b42ec83a8802700146ba801301d236e407580448027004c0008b8d1d0e042c009835700fa103c021838f07ce3a2c2f682f480fb3a1c741844300fe3a2408581a3019600146ba803100fa1b1c385851108e9068e1e081a31d05042e03f80131d0e032c0028d7500620004742841300fa1b0436b810d02160ee43a1410b802600146ba80311d0e3a247428413019601f4363870b0882000423a84bf15c22e34741407f897a004c1b48e87000a35d402183e5026a385c0958db900fe3a0c0858e8506ae08b40c790c70fd108b628a8e868217110c02880cb00620184209835300fa1f9436086bd0dae402c354874702162c4416283fb096a12ec29b860e80ff004c09a8e17025636e40c78e87000a35d419385151d0a104c3f440139d0e00146ba8e8103c61b048058013078e3a2409a812b1c2e08b46dc40139d0e3a040f186bd0e8e1b0436b8417000a35d40188071066a3a24009849f00fe042c1a08e8307b6028c3098a251d0a10d45e1850315790d060f186c10e9a408c35e841700c201541a7879d02320de4350864b03ea16441628c0480ff00146ba80e90519004e0f186c10dae032c018807f0026043219ac1e30d821b5c06584a10f46004c03f432787a2184a156c421031909a603080051aea0004074819d2002282413b86dd19a61afc5dd8e1684a700041348b3483e7063c0028d7501d201440b3803100ce301c58886dd20163ed435f86d50e022eec085840f082a3a0402183e1071e0d340f986ac82fb103c210842502fa3a0467a86c10d861afc03080c720161c0c1568e011866094a156c0051aea03ac579857b0a0640f41464273962236e2129ce8300aa00146ba80011c9e064c06b90a7141209dc6dc81a72025063622a800107d212120bec0051aea103c2128bbb19e905be1ab804307c242ea0b1cc331d050556066910e823b2dec3be87a281ff03a43d540d7895a12e41468e88814700045c680a301ae062c740850f1d0e00146ba83db0c263a140338441082204d470b812b019e1fa46dc8cf500a233a40af877b0f4a1bfc8808ba70bae430474640d7814604d40518e1707b6184c1468e811d0e3a14208844100ce033c28780051aea0004028818f0fd2)) (q (ReplayFast.packedGroup 6 0xda48558a22845b23c412c82d682fb00544a581f70a0217241168a0d0e7e27e480a817d146108961128a2304d209cc116c015129607dc1168633146108b634d822c84d30894511826904e723c40838cb90a8607bc1b4856284d3089450682b10b920054280894b057207dc39f89f904d214e480a817d15b63bb2134c305002a283442285c919ae18e40ac855d239642a48d282f6844b288411288f10c721b843e19015146209a42cc8a2d0c9a205c514846f04e61fe45064273856217e42ea8a2e84d31b843e182691822279416c846322162832134ca211452120423785fb1e2a0ac416c8a0c844b089412cc1071445089631c86df0e721b6c7e586e10fe6418c16b8fd5049e27e40f782c1129640542e583031462089451742538c721b6a127c6390db607dc898422d802a46ac4a589f9049e28ba112c5351d4a28b2104c2cd1ba507e62838a2483eb181452241f38bfa46da0edc69b1f3106be66b8ad2834f328436741a39b1a198c6d4419983f60ac411288130e19065634d880a831b33ec6a2407980f2249a0c3c2b1091905f63388305229a021a0bcc3750a6216442a482e10f5215f205dc5ab017505c627e898882df23b416b4165820e150a0b1c4b9057905861b78a2482b31f7c2ae41419c163fb4719411d92ea26b208dc53b0ac104667738c7a821b23844a081b31ca103f618182751d3a023c11b802c81e308d423b40d98c6e18e44cf40d786023faa056c63d1c6902ae280830b0122061c56440a78bb223f2052cf970271028e27e914c8137172c84a8ea5140a013c861409383f224f2040c0810846024c2dd83b90b6615944b4820505720f9c1f583dd05b6397475f8ec31d8200ec3fa8119069e34243aa87b315d9024e4b4809305720b6c76340938b4e020615c8b1f040a264416d8e5c80ff16844994049a02a2c7a022cea11ebe15b47a640139d4615ac7a740099b5e3d646f88f451caa35147b0819d0a26058a002c0b30526248a000c04901fa004c74480011d0e01240048e85000a35d4740803906a20f1c20884a106ee1d3c383804507ba3a2c2d3851109ad01160028d751d02002474280011d0e10440098e8909420f1c7d38aba8027004c03f40018026385c09a89930026385c1168e891d0201241ec8001146a395c02280051aea03a402880091d0a0d4401c806701021a9436e8be4810300247428351082a00146ba84a10072024c1be80e903ea043c04086d2812700146ba874901031bb45f240498026385c0928e830026385c6dc80931d0600247428353089236e404083ab009215942f040499d0600247428353089236e402480810756026c36e9101109e0fea050c2f313dd026e7418db9000a03fc6ba4081800a35d407487591f6a1eaa024cdb900123a14741840f00923a0420a8cf5000a35d407480091d0a11240098e17007a259457e813502be38047448195077a12c43d182490da501266dc8081081e002474280131c2e104c2088cf51d02012458e8afd02be38040ca80051aea03a40048e8501361b7480c84e70281026e0ca80051aea3a0c0098e171412024e25881351d11004e00980930149004e0498e870a2a033c0048e85089600146ba83b900263a0c04d8e8100720d4420884750eee0f6c3a68b611d11026e00983d51d05004e1dc8093002633d47438515019e064c0048e8500020d4c04d8e8107ca3a242568d950eb2408c3818777015a1f2a04dc0091d0a0d4c0498e870a2a033c225841108ea1ddc06b90231b29024e05383e9014e264c740819300123a140028d750142024c67a84151776058c360850320162c441464093814e026c0c980091d0a00146ba80931d06028c0788fe4812702ac04980a6814302ac05080a70136002474289931d020d440028d750896064c0868cf501263a0c0518fe501b2408c88083f906de035c5d94093801200046048c0b012504361a88415177626ec1fc40938f9a0d7c00f802908ae043463a842f217e1a0c0bc8741171e024a086c431074a2f8206cc09b00123a14225819300ce015405190a68157029c0048e8513263a041a880051aea380427385790dd61bc480581590d92103c20a8cf5025625945768db9088e094c81e40a1800a35d44c98e810072002474280ab1c0203ac0b084e701420432055c0a713263a040c980091d0a00146ba8c091816046c287816319ea04740668e7b007a03643f3826301550476053811d0519058e20a87e8823b029c08d851b0a3e143c04d80051aea264c740803900123a14225819300ce000460480e91ffa02a4800815f19ea12e474187cd0052007c1af8741012a2624049411b814e026c0048e85000a35d4225819300ce000424484571d060154051902901e3402c09580d704e502ae0bc904c814f3a244c98e8100123a140028d75014e380461080f0814f03ac0b084e70f46028685285788137000404d80a101ae359c74140a187b20fa474184ad1d11026e0048e8513263a041a880051aea026c1dc83d907d23a0c2a98e888137026c6dc811b1cf609dc4c98e81000a35d405080eb1c0201ac0d38b511d0628941de81648143026c6dc811b1cf6177c72b80a70142264c740819300123a140028d75000202ac73c8283050a076c73f8e8d187e13945d1870300d601a42878cc9036d02ae04d8db9023639ec13b89931d0200146ba806d0156) (ReplayFast.packedGroup 6 0x71c0308065184a33fc16f838921220ab216fc06500c22d945aa8cbf1f26328c25c8410855b3dbc01480ef211e306c20241c7817a3d220dfc04d063e01841e980651a0e1a5467f408d809a044c453808d172e02861d283d300c601841d1408d809a044c89f404d838e01340a281bf1b8501361e981c70142018c0308065009a332c11a8b9b19b60c9434a8cce809b071c02682f304a20e22026cf8302920f4c08981c70142005428082df009a02cc6338ac91926081c2058352809b05241e981c7061618ec56582df07522edc756808d009a0ab21d4c0a105be10847a1901281430b7c033806100ca407c681878f046e08d405090551a4a0e9e34a8d40838f0eac089c3d30616017c031806100ca13ec1d3814d0a821e3c0c28ccb046e08d41d48497038e044c2018fb2875313ec185814d030a0ffc0e343a7874e00547c5882d00c6019443b875113550e9e27d83d30616018c030806507be10941d38ccb15ca333c1d483e2874f0f7c1d3842580c601945018a4517a218dc3dc441190fa0c3c434440d90c6207c41543ab875622cc28488ac87570eac282889287a7215404883d287c70c3c43243df80c60194431875110550f4e424837d10b50eae1be90fa874f0e9c0a683a980c6019c030806516be1dac394837d10ee2f4444243a780c6019c032887b11322ed428287bd11261cc40a68bd110c90e9689f914f1edd0e8e667869519b50e463968181171505860b0885f06ff13740524283974a1c5a0b0c28310aa217c0b0850711550586052816909be12f434d863b00c6019c030837f0f321bec39883a3103e0e4428488a10b462e240b08f8110010e8e281882e8723140c434437f80c6019c5ac850311410a0e031806110be18ec34d80a507220dfc4d284df115a222c52281690506209c27c8807112e2e243c9873686ff0e4434d863b06fe05a4413850710010dfe0b4828309f20dfc1d1850711410e8e05284bd00c601840838b890dea1e042558c0d09be05860b0889087231a6c31d839110ce20a4031806117da05a441387fc87230e441bf89a48723018c032875086ff141c417437d80ce01840328bad16bd0dde07a800086a702446ce8bb683cb0794136434da15e09d21a1c02d239640aa18bc6731faa1c9c16182d703ee257a180cf83010d09be5ba8b770d21029616c80a4808f077c023425593821c320edc2150182303a0e9c0b3216105e60fd81f712e505760298fcc8127057404989de82bb07ec18b40d784ea010459d40a5814a2684052850703a62692052c0a50d363e7c4818fe902f2240406b815c81f73d2c7ae856d1d3d029631c81db014a1a6c334861d1a563e7c13785450b62028c07d83010742095434683090ac21dbc5a083b31b1503ee34d8f9f04de16c40ed85d9014a163c3348d2b1482151405180fb146611b41b78f051dfe17ac67640fb8c3a17242b081ef0682254407d8fa514a21414527434188f21e12137c1db0bb218e434d8f9f0b1e09bc1a1830706810d0e31c825484df18e40ed80a504aa0c1c7f0826e8683378c4ab425583b6176434d8f9f0b1e19a431f825486031a6c33481db0bb218e47cf858f0c7e0c1c12ac7ef0dc21f120edcd2b03b6299c695850714a9076e21581db0d363e7c69582550b62292452a848f11fa37a4516425583b6029434d8f9f0b1e09540fd88ba84ab34ac5364253855609520edcd2b1351074e0e9869b0cd218746958f9f16fa149c292868f07d605e42df830082f3240c7f4834a814b05e40ed80a5020e23d4129850711f1094e0ed8179014a041c47a81d304a613dc28488f6814b076c05281790d363e7c334861d0c4234ac52088f3068630841a0834d0c7207ec447434d83a6290452385b10146233412983a119a21a2c34783d3193a3f8c3d78ede814b05e40808d2b1492041c05288fc82f334ac34d8669020226a42ec89a11f3e163c06c899f069a0d0c61083530b62269c6f181790a0e24dc4ce80fb13490d4e4d0899b0a0e13044d281d3119a02da0edc101014b0c2434d86690c42076c0e4834b0272029414880dd184206ac00d8cab0576370c63f90d0869b2684473842b068d0d0e0808343134240bc1a3c50713490d0e0808107148240bc1a0c50714890c9e4d3810711f5029634d80a506890c5e0fb897c862b0aac158896c860315842da42f58ce61e4439383a685d71b3c50142e18baa152c4d5417b86161a2c0bd42c58c9a2782142c2b10bf5026e04d8284855b19fc6ab8230832b1a640ca4155832205520ffc76903fd0a361758c40851743ac7d4407380e634ea142c5391fb90a0e3388c0084f30f9c4e94273825e3b4a134cd99062909661f38f3c84a71a64116c4dd0a4d089626e842a83b70b640ed41f98cde211c56e409b8b5624fc66b809b1681022633a808882fb0c1417b40a3945608942c780a3144205f4518906f0faa094a0bec58f0c7216ac516817d145211bc503417d82fa23c431c84ff0d3216ac516858f140e118c39281350a4505f62c78843108218e480a86e10db628c43e187f31f9616ac51685d9140e446c2fb847108ce09f40cf82b112ba1cd45118af9062d028e2c78a2b0c7205f411685ab145a17640fc894b0146090450641f991e207dc65c8a2281471a6c51585c9060e022405181f9145108b60be88f10b1e28c483787d30e421dfc11681ef19c6))) (q (q (ReplayFast.packedGroup 6 0x53e0c8827d02aa1c0c0a740ad89fa022405641b58a12258a0d0c63d1299067e2688a448007000c3e44181800621d20bec0030f4905ae00183be82d3000c643416380060aa20b0c003201d057600190bc82af000c590415180061a820a7c00312b905060018760823f000c357411380061aa2017c02f18a5043e77f85571ccd042e5408a0281ff16cc04185b481ab16c41c2864f0c3a19aa050c1f704a5023e713867f1d4902361808acc8107137c0524067860a195a032c1b30f81015e165871104963972017c01716e9001e4668d21005e02c405a80c501be037406d8f151d8e019c02b80650262048c04180031c66373c0c780511e32145c690808d02be05042fa861309c63c442208413000e1bfc85382a720ed001e88086bf07f2001c5f1408d831e241401a90891e050196017805701b638cc06e8ec701be23346908d8f011a2ca454986c30e06055477b808f1b9e04e40c7806506520c6a047cd211b1e2a4c36187031e2a04ac78c81930f95019e785802f01be3c5422180db1c66037476380c5119a015c0338f190a2e0f0404781231b9e12c40a9818f049206ea047ce330a2e3b1c6908d8f011a2ca454986c30e060ac404f4067805e037c78a80db1c6603144668d21025604c46e780671b1d02367638d210107091412683f7215239aa033c18f0a2a058a017c003119a348402e8a350e8600fc7358f031b1e00bc785844f011e1b0438080671e3204ac09a8dcf195a38cc59480e90972031c5968a93036a40047638245065209dc15b4067869e12841de810b0dc6373c0928e32805f017401f802f00361d0c466806701063c0c6c78f190942348404681251b9e2f9436e91010daa320c70581a102ae184c2718f11082a0d4422583f8811b3c0c6c78f19094234847198b290326144c3f48905081e3b9480a824508ae30d4541406780ba00fc6c787431e06007c00e88cd1a4204d459483af0c263e240338f111e2a047c705408380ba007c1d7805d007e363c3a18f03119a057c0418e0b02fe03ac09a81251e32373c3d186d30dda0bc2041c15f0182017401f8d8f0e863c0c51a8e6b005e00744668d2100ce3c2c0468f1508aa3c4420a808f0d822eec0418b251c66091476381c9056d023e811900b16f63c6409580ff1b9d023600187431e060d3c02a805d007e363c51a8e6b005e2334690841703c60eec36083350e9a3c641bc812b17b207c407486a880cf000c21f80c11e06348422d845f08ae3c4478a8ee506a2032c0f186bd0e8e0fec645824305e63bdc0cf815d00cd02161a68cd880cf0a540004065919a04c46908c6d0eca363a031c2eb1349018634e814f0ca5017e0488ae6809b0b040be400f8c6e19ca005c83517ea2f0435c85a48007405400181611079000e00580031029002e41286391791000e007800300be002c52288b300c6019c0308b590f321bec5c489a48007002c031806700ca021400187950016019c0329107116d000e005805f011a1a6404787bb010a1d2c3de87310df61ce4026828302c2018c03280a110fe2f44001886b11260c0c7b940a1811e1eec3b1871b00c6019c27486010fc1023e005806700ca2ed4042c8bf0a1222ba02fc00b009a200c2848800801f002c28288508017002c007806700ca2ed43de873100be0584206405f80ce01945da87bd0e62018c5e88838801f0584005804d00c60184032880f10ee22145e8872f0df21db44d5400b811a0134141830300be0214047800b119213dc0b4914c80170c0c046804d0506019c0328bb50baa1ef43dd87390f6a1bec3a587c31092000c403869909ee251c4ed88088007003c005800300c6019c0308065083a2fd420d8397220e05ac236837b01aa043a047c0a106fa023c3ff40a1901e22645ae8b4f16d1023e033806516ba1bdc37d87390141021602f830302c2221443d8161009a0234141806700c201945da837d0f7622043a5869909ee106c20e894708c611b4444852280bf0584033806500be22145da8739072e20aa02fc08d09f2013414183030b9a453402f8629093202140338065176a1c6c16a91070fc20c3431b8643164e228a02fc4f9009a0a0c181808d0b9a4534033805f0d260b5440788c903663f6c5ae405f89f213bc0a884ed011a013414183030b9a453402f80859192141c457405f880213e418185cd00be019c0328bb5224217543da871b061a1f0c321808f02260e1c042843d0bba118c11a91690bf1044e046804d05060c0c2e6914d011e05840308113087a0e2c7c587e08227118c071889f0bf20cac675408d91ae019c0328b670c7220da026c85f02c22ad40268087009a023440d8507103102360468a030a0e21a2046c08d00c60194174872d0e720604398811300c201945c588848227019c03280a18b8e17fc339408d809a1044283806300c201944408a0310360e445e8404d81420f4c046878f00c2019c0328d03009a044c69287dd15ad044e033808d00c20f4c1d383d300c2019c046804d0f1e309469280a102262d546618411097212bc69a8d3d165634b40e381bf161a172c84a41c780c2019c0328a7b1a0506fe030806700ca340c2c0857319ee34fc2a38cef0476087468740a1822601341e9808d0f1e019c03080651a06030405f901c811b0134089808d018202fc22e8323014206fa046c04d02260f4c04681bf16ca) (ReplayFast.packedGroup 6 0x64e0c580ab03260fac099812f032e0acc5b641938156001434386890cfa1a140978b6d16e2087c0e2418b800a1a243428af11d6e2334055812f026e062c051807d0d0e1a2431d81890326067c0db8bcd169a2ff40b38e8f002d06de03e863d0c7626420cfc00516da2dc4126800c8327028c31d897b128a2e042608980831704cc055407d815604cc03e41698992005a03ec0ab04aa01f409b863d0c7604bc5c082930caa131a082c12f170101f60cf86870d1204040c488cd015604dc1dc819f0d0e1a24080818302be09542e880050c7a01f40c5824b18722f9c64780d1032611148368a45036e1bf4382870b08ea0dd44618169020901f61dc81010c7a0f641f0842318421edc5d5885d17ce31c425c8b11089e01f20cfc255033e07d41f480ab025e1744002863d0d1219f431d842302521edc61390d3020907d605581370156067c12a85d1000a062c0fa824b18722f9c64780d1088a41b452289a5020e20140a78104849712847f98a4483eb04bc31e863b17023fcc12589a4831707d47f98a450316269431e863b0497195414941f5800a30e46478c7107ce17cc64a419f84aa02ac343863d0146067c44f8137191e07d48368c71148a26940218ee9072621b40158b8104d2041c12541f5833e18f4647906d079229141b981f484ab02ac343867d026e149a055c005185a02ac13b802f18aa054c1f4825482a700bc62a8005185a314c159821d06ee2fca017c3e7188e0fb462983dd18920fac6278005185a1a1c344867d0d0a00bc5ea8aef0a2e2914250826f02462e640a984b1054a2a9213bc0ab04ee315444f828f1f723122147cc4f01460a3c1dd8c46851f1a1c31e868500860e341c98357155909de055863b01460a3c62483c504ed0aee5888a9517750a3e055863b014609b462383cb04ef1384629426d8c7a1e32055c63d0156313c13680a304ee0f241e18c470f1a312213bc26d0c7a18ec753426d81561a1c33e826d18aa0fb4017852c84db001461680ab04ab17cc62740ab8c7a1854308863b04520fac1ec8c55015608a41f58c55000a30b407a821f17e508a631e863b0451088e31d863d179d082e1e380a2834f0c9c52341978d0e19f4544418b8986005a0b9c591052503fe14a826c819f18f430a86110c76160c59c406d8baa2c2200cc56b14e9001603680051722001430a86110032033c8d8801f1f35006607f80050c7a18ec63b85b7190223342ef892d003103fe00280a30c7a18ec07f85b703ba03743fd805d18e6007c1d98c81077a325409b8c5481ff033c00286150c2216148c080dd00ba007c55540cf800a120a036c0050c7a18ec557401981461a1c31e868519220eec639838d1dd21c3c0218f86800b001400c806d004601a47de8f64800b0014067820b0b1e0a8407f8255044503fe31d863d01c3405453840cf819e0bac002863d01fd033e17580e1000a1a1c30a8611019e0f741f5858d1d26185430886190c2e05cc0cb82ba819f0384343867d019e136c29340cf800a0f74147818b05d60ccc07080050b1e186409483eb07da04bc06782b3034e22c41738cae819f2eac5f38c8f182a318463e8b81019e0a1c2218180834f0a8431d82b3064209dc0d38a96851f0a3c00286150c22186430b83dd19be163422e82bb9bc20bc2149c7b7160d0a3e17580050c7a1854308828f05260aec07f42eb85d60a3c31d863d0d121a1404084b300210bae86f82930c221854002863d0c7616cc15dc3dd0b19038615d908f05221864344863b05b6310c07082f705d3405435942bb867a0014017c12507ba0fb40968b991892314c258802e856718f431d8321109a07ec3db8b1a800b037400240ab8b122ce2002c323202a02ac00282eb05660ba415d85e723010ba680a82eb056602ac343863b0c2e0ba410a832523010ba680a80ab0c2a18442c482e8800b0c8c80a80ab0d0e18f431d861716724604002832588b2117474984ed0c890016055863b0c7a2ce48c08323202a001415985e68647405419241738d0e1a2433e861706f60d12055d01506a61a1c0b980ab07b23a4a0b9c63d0c760eb419140ab86a6037400282b301560de203fc63d0c7601fa055c63d0c763cac60b82bb000a0acc06186150c22186434485e70b0a3f9c14a8eaf15360b0c4298fa105920404430807f0c6218ec31e8c170ce61cc4795868901561e9c19a817312fe462a1bcc0c30d0e185c2f38c9b06f20dee0d484ef05e10de634a8c64857718f431d8322800b18f430a86110c7642dc87782bb05d6001459c435381ba0c9219ac63d0c761ad2192cfaf212218f430a86110c76030c002832396720ba2178c63d0c763f5a175c63d0c7627b2174c63b0bc2237c64d42e78c7a3efa16fc5d5166d078e27f81e285971b8439e8d7080cf19c4033808683c719c40f140a3945e028c4cd91350e660e5a15bcabf1cd90ab68ee89a485530c2c17342a791de041c4cc41f5934a07d44974283927235c446c419f899e067a123c137000d015e65c88f4808b0b2c02b82471a11004e009804484ef0a843288321034e1332031c94100c5094e2568d1683e3156452a81f11af9092e48f89208027004c2b485671d2d09262f188ce84870c0c68d8df319a62b12051c0a3133508ee80a8a7483e32bac79441e3860a45320e3c62d0cb106fe2d5864d102d06ee7ea860d0fd9)) (q (ReplayFast.packedGroup 6 0x40548cb4387a02a20421bed01510410dee80a8af486f3405452c4377a02a2a321bad01513c50dce80a8a7e86e3405456f436fa02a28fa1abd01515c50d4e80a889a867b40544894335a02a2392199d015136d0cc680a89ac865340544ec4327a02a287a192d01514990c8e80a897a864340544c642f1a02a25ba175d01514d50b9e80a8a0a85bf405454342cba02a21e2159d01512b50a9680a890e85274054483428fa02a260213fd015124d09de80a88fe84e7405448e426fa02a29da0e6d015039a46ac538411b8b920e0c08d42258922005a0fec5d905bd053e066814e810b23342ef808482df1b3c0b7414985560ac44b540f185622522025c30500961e82048c1450292024418585cd07120d3407841b79bee02e20afc4ed002d027e089871280f716a4051406186de028a02fca871f422762019c22504de018402f8033202a07f2019c06104de017c1c6869d044a074428782450612057c1948aaf0b76391404f86ff0d7e23345738d33018e01ec01982731ce10186137869d1ff213fc2e58015197a06dc466806084df136c215426d8982028a134c107037505b6198816c84cf18e43f042559dfa139c703424b8c720902114c2ab11b5088e3458f38800b00146f741e5800a07920fac005207507a60028e3c83bb001456541c5800a2ae20dbc0050ddd069600281a4833f0014301419d800a13620ccc0051615065e00285c2832700144d8418b800a2e3a0b9c00503d105c6002826682d700143484169800a18ba0a9c4f9002d017e00284ff03a21a7418385cd007e017c26c80911b8626bc75489bf040e3ac2082c4b91e0d01f641880a28033168401782b11ab9005e03e8019156a005a07fc597014503462d081988033405400c8a62813b11b40514019813a137434c89a30c7200642a586e114ba1f0c05d8c1314bd00661588018819f1534051401980322852055c3730145027647b80191346285452d807f8c720b2a03ed01514c500fe0028170805f07ec40940198032298c2d3801913d6443200cc0a509ba005e3ed8a5a800b00bc01f8019097a005c343863d0c2a184433e863b000a04cc097807d0a5a01fc1ee85b30b1a0acc07a88b080ff00140998687003212f433e812f00fa14b431e863b00fe1684149407d805e00fc00c80170d0e18f4344867d0c761a141f583d923022ce46408baf10e60712002c03f002e18f431d800507d60f648c0807c800b005c0028c57185a17c4627402f807e006425e86870cfa02741f58129024a14b4017409d802e00fc00c84bd0c7a1854308863b0252049462a815316723e440cb403f807e264c31e863b09062abc114812f01460064343863d0d1219f431d868518e607141de816919020dc4466843a807f028c00c863d0c7600fc1368483155e31cc1e38c90807f005c05180190c7a18ec241918103ba32041e08c90803318f431d803f0b7600fc00c83ed0252314a01fc017000a02ac01f809d192d00fe1f48017007e005c1ed80ce81570064095863d0c762abc64a409d987217bc64a407f802e00fe002803e80fb2ce462a403f993630f42f88c90803300fc00b80050cfa00643438137026604bc0828c9718722eac5f3852701d209fc22986ab02ba12e442e403f802e00fc00c863d0c7601f41f483d90156325203ec223007f006406f83eb0b7e0014343863d0d121a14466805d04ea00fc03f8137026604145fe8b6300fa2f9a03fc685000a1a2413a86870c7a19f46298bf304de2d5c09a8bd500fb06241fe40198c7a18ec03f801900fa027400b863d0c760f6c64080aba3022ce203fc017073201fc8c080ab192e2eac64a84b90ace2952055c07f013a0f9409b8017000a315c5cc8c4f18aa311c616827f033a03440b5409d8d0e19f431d84e1026a14a203fc63d0c76006403ec3ed0b75006600b8005192e30e42f88c8e802f02ac0c58129026e04bc00b83eb07ba0f9c42e8019020a2eac647809d18e100660558137025e04a40c5801707ba21741f581330cfa1a1c293807d0c763fcc2568b18802f005c05586850d1204bc09b81290d0e19f40e28c9510b22eba00bc0ab002e18f40c58611026604dc33e86870a4e03d403e86150c76163c03f83d90b1200640b98a7480ff163c05580170c7a08140978005026603d40c5807d0c2a184431d8b391e56305c2c4845f07aa064c07f8c1b00fe041c5b7821d16e1064e00286850c7a005c1028689008229f41a686870866259400b8041015629f40f0868502661a2431e8205025e1a1c0c18005069a034c8768df70c32185c27690c101860a7c1eb40ff802e03d4308861522ca162200bc0ab026e064c0c5807d0c7a18ec07f819f002e0f741ea8bff18e612844fa89d8802f064c0cf8017020202ac343867d026604a445885271099067e07f8193031602ac64a83eb07ba0f9c6478c7d18e204a45d5809d81d2027207fc07d000a18f4344863b0d0a163c0cf81b717fa006407f8990836f067c0c9818b00fa02ac0fa83e10252005c08088b1036e31ac2588b9e83eb064c0cf858f0202062c05583ef0d0e19f479682b3025222c20cfc193031601f41ec83d5033e07d400281b717e217cc5fd41f5800a30c42f98c6e836f18f431d84a10a8e2c0a0cfc005033e30e20c9c0ab032604120cfc5f3191d006660a8c950c2a184431d8c7d0b120062082c1370209) (ReplayFast.packedGroup 6 0xb0c0258507059209fa025c50706f500ce0078323074e3034147400f8096002c0078033044a280c28383768097002c025800f0066214c202801503920c240f785cb1cbe18e4080838b07be060c0c4814b00e2022c5ca82eb06de0d64237841e8097002c0078033044a01267d082f500bd003e005804907e6012c0c2811d00f607dc16b83410e4e003c03640498092002c08e82e71f920c84283828e8093265418b403b87f202ac18c400b80ca002c03782a506660e4c31b86730e4e093c57c82f1059e0dca005c06f0016019402483310c6e09bc339873100ee175431b86730e4e041c16b86df0e721bec03c830f06220b2c16481650206406c4e6860b007617041a88c3f023e1a8c8598c2f18062e2203cc6370fde181c164407784de0a4c19e830f1562026416a813b02a60fc41f4404984de1754167804900ca18dc03786e10f86002c2fb807b00f201dc13f833d0a0e44f47d183a280ef019431b82cf0dc21f0c03c80490bf217dc03d858f0e7a002c03b835306ae141c833905f062206c40a64079859e020203bc2cf00de3e8c3ad81ef19720762032c00b04de01bc508827306e2175403b82cf064627a407089951276019403d8fa31489002e137800b1422175403b82cf06460abc0378273132a0ca444e407794220b7c1c882b103e6061a005c26f02c6028400586370dc21cf42ea87c306ee141c50182b100fa417c2fc84db086d002e050863704de0b3c37087f300162fe43248c5d051d002e050826f0baa18dc36d87811f96058c189831106620b3c207806f001604ec03b848f00f22fb413f407780de2fd439c86370dc21cf403b816d0c6e25e423884672136027c083838702f9027e25482d30c1632c203bc06f06fa0cd41d28bed1f8612a4081901b139a01dc617836d013d002e03782cf05660c3431b82af0016089c17f827705820b22050c16300de0dcc15282cf05e2003c38e80a10665058e03786370db63f2c0c382a515f20cca0a6c50b02c61dcc1dc406f83820cc4192806f032614841378305030a18e42ea82e5055e0dbc1bc800b0a121fbc113814d23250b9613785d5060a284c5fa85090fde1ce40a690030829070619883ab05ce0ba40e082e5065a0aca172c63905e20b9413741c1864e0ba4173833106160704197416d82da141c13f416d820e05b218cc3c71aa50bd61cb81ba85b7374c0ef8e9c85a3142452a42cf864a0c0c11286370fc21c6c37087f3066209dc08382bf9faa09bc151c60b0582181c15f423b87fa269211cc027059a3f040f08eaf1fa107a60fb82b281f73cbc07d88c683a30a4c08382de839b018416841c189fe0e2c1ef404b80de09bc0c98995009604ec0a6836f063246ea025c06f0d16089402581d1039a0ae40248305010e3e340c981c104de0b6c32c8e5d0c560b3c166832905460e045fa855f0b5a3afc39c86b90b1e347c11d41d1860a0894037808703261a2c33f81d103d240343588be11eed07a61128087023a06140a6824f079101be037850906f107664d2850706e907360e683f2838302c40e0814519f907360e68193044a173a0e7c2af0691073633881e906c5071e7e184a105e9064e33f82250399046e5a0811a830b0894159406f829a06140378410830b089418281850c5218ac30e8192830b10441ef801707e6071c1ef8225060a18b41f08fbb0ee24654203823906b63f1c0e780e1030a07642b041c78ce207a418283df017e071c00b43f3844a021a1b1c081044b0cc4112840885a30fe48c44225844a0d8c1378015060a175419885cb08160fcc31c86db0dce1f847e587630e3617047be86090c16089c7b882d1027607bc17d909f096d0d8e1128033071508961ef814d060a1044112801700de18a41b185cb068624c44468560882b10441f885c4882305341ef83e8881b176449a440b8a120d5a0dec26d0379032e1d582d28193032c0648d828813152c070415182a21af208ec40906fe0472204c10108122b9c26d88cc86530ca40fb832288132b9c4e58033081211ec5764409919a2b9a17ac63505e9101607081fb0661100e18d8b05091110062cc85a114d90f3e07f83c714d90ee61dc847481470f3c051439d873a028a1cfc39f01450e6e1cd80a286d70dac05143bb8776028a1ffc46501450f061e080a2879b0f3405143c5878a028a1fec47301450ef61de80a287970f2c05143a18742028a1fdc4c501450fe626580a287ef138c24e43ef89c610221f6c4e31edd056e271815a802f13bc00b43e989e2005a0a3c147002d0f96275801687c7100400b414d829a005a1f0c499002d0f7e27d8016857b13dc00b42a98a020aa2048c06b0121031e06382bc87af0fac44f4209860a0822001c05100050f561818ac487a7123c32486e117ea3dfc3f9873905820afa1e4c50906e90afe4d982bf17f10f1e2cf80a284a7094c1e483c718b10f262b38dec84a7094c62c84af1ea50f1e6dd84af0ad23d421e1cd0b1cca35ac6db8e0f089e03a425c815c877f38b43318e48875b0fbc35b80a287570b0c1734209859e3d5a0d9c3030411035e4b280d68297052c00b416d836605b21d4d0151601017e80a805e80db4054036411da02a047218bd015062d01e680a8078874f40544a242a3a02a0a8a1d2d0151b690e8e80a8b32872f405454b4393a02a23021c8d01511490c6680a83188717)))) (q (q (q (ReplayFast.packedGroup 6 0x324029865d021a04cc02e81291aca02cc05a8d4b031e043c1af835d1b4e22e408987bf1b59044e5bf8b4b089a1af453c8b25048a067c6b7410f801603ac6d581a31b3e017405a83bd075e368a086c00b01da360c0758dab0346367c1de8da303ce35dc0208105843235ba076c00b001e367c0758dab03460ef46d18ba9003e3ebc1d740eb8066041407680eb1b06003c7d7908881db00cc6d183c501d903ae01980eb020b367c1e580ed826e36a2075cdd70bde36b2066c00f00322842065c07f123102a603f88f280b3016428389a080eb003c5094059934a002c007805913ca00dc31b87231331019600789990fee26a202cc00b13ca00dc31b84dd0d3200ec02c82c513523e7449b803f133a26ac00586991bd600d202cc00b0c6e137434c89ab00b226a432680bb102e269c2c780ab18f1016607f85d28077003c5f78998806f01fc4744035857a148a019c00b001e00cc01d85af006a399c01b80591e2d00de01a8e67006e002c019803b0b6216bc03281fd1e2d0196005800f006600ec2d780351cce01666b68ec30432353c000403b9e2a003c01a8e67043e086c7618e59000100d60058033007616bc36683db01ea002c01985af019634ec876864d006a01ac62885890c52066201dc0351842002c01984df1e26373425785e113a23c5a01ac00b0066238c01a8f15007643ac0008059043a3b0a02cc00b001e00cc47184df006a00ec87580010cd6188478a82b91ada095c8488f1705fa428c2b488c71de500ee0058033006a3c544718e67043e086c01d8ec2806b002c01a8e67006616c447185e11e2e00e60fe803783f63e1201ac00f001600cc2d88df721da34ec01b802d03be000402981e11d56075c1028343048a38241f383dd1dfe3c1c1a78059006a044c389822f194d00d67048281006a00e468e8d8d04c2048c0968ec31b9a38bc066814280b303b40758dcd0246363201bc059006700cc0a5806500ea02a405083b51e0e0004029812b0262233409a80371b9a363468e8b2f1c5e3b0c0748031031e09ec086810507360e740ae410d80ca04ac6e681351c5e04c46c688cd1a3a00cc02081d70406091454e410582c20e7c00140a980ea0004029803300ca1f3c69d82051dfe0ebc1228f07069e04ac09888cd026a01046e68d8d1a3a38bc10380e900722a4c0eb815080eb00cc0ef820f0d4e0a743e8403380663b0c01bc00f00ea0ae2019c00b001e02a401b808f1cce087c10c81051e2a00040a481e7006504160058037011e399c15082190002085c57d40a9801600dc0478a5501fe3134007910b142500de73380750016003c03284dd025604c446681351b9a363471780e9021a043c3cb8093006e184c08240379dfe34747878d19015205e401b410f99e643340218ee909ea1a34513901e80eb01d44668d1c80eb0914032812b026204d46e68d8d153a38ba032c00b001e043c3268ff10cd219fc34188cd010a38a4005800f021e3fc432686690cfe1a0c0428e6700ea3c4c15c894100ca3b0a042c0850409043e08781c30002053409d8e66829b043c1da814b816a28d209dc13b01ba0864761413b821e3b8402e410f9e0e3c4c1e283bd1dfe1d0c0078f151dfe240c76185eb0b6a3c5c08785570432000410b82590baa0c5208fc02b01c10476007831b00b903868e582370ead02b6007830323963b7203fc0a5133e003c508807f148901261588048814b267c005800f0c722844520854b148e06fc52487f713fa02947ce894e814b002c34c85cb0316142415e404987fa0122036c07b00d9003e00582d9001d00ee8798000801f002c1bf800f015a2942007c00b00760dfc00780a5097a141c0dd8a44815b141c01d80ad148100ee00580e100760dfc47c81038a0e23d2070c00b06fe003c0838a450a0e2902056c00b001e029425e81ba814731146ad403b839200ea04dc6470c922952041c11905a100ee005803b06121a6c1a585df00160c2434d834b01360ad401d8345014a04c4466805d0106062465282f302f5026e005837f010e002c184869b0afd02260fd81fc810723343c1400f8016020c00580890206003c4e780611389022600582d906fe269400791dd090201ec62680a5097a1b843af80a28077020c005400f8016020c00580890076026c00785c91d4a046c49f400f9f16277c4ea894300f60aac0de800f17d1026e044803b0136277c1a3837f0015026e04d800a8113002c070811d011202b456c89a50a0a054a08ec00b0076040c4ef40e18016038408189ce81c3002c070810386fe0d1a070c63714aa3e7449e403b8016020c005837f134a00ec28389ce8197002c32686670cfe1b3429c909507a216240ff91328143002c32685ab1c4e392c42b409f842a084c05e8a90813337442578f1a810306e4257849a80fb36440af407994aa141c533407789622952038c00b014a0c7c2ca8f6314a101be15c81b51cc101b604e910a80cb0fec4b1405f8016029415c82b107fa124a025c00b014a3d8c2ca897707f63c22024c3fb0a3100ce1d08f06801f047411d400b8662003c025800b006607440244033859e017c005863906422f4c019405f864a003c127810704ed002e005805f060e047431c86e10dbe19cc3f987390e4e0afc065405f801604740f48fc2809718e4161804b0ce61c9c169800f001604741d4404b801e) (ReplayFast.packedGroup 6 0xaec0858b531aa902de6ec8d9b031e031a031c05101be02dc1378062816f014402a80270162036c06f800b0056007401191cb02aa038406980dd018a02d40598f6b167e155c5ca8183081e03b40f685e5046e021c08a80b71b0a3b3c6898dc102ce2eec5a9813f1c0902de05b8cf1043233e205bc0b70be239da05bc24d07fa0c4202ac0e101ba036c01580551c9238941dd8e431ed6155c0768e150432387202ac02b04160f0471f8e211ed6155c70880ed04323862028c0db01c20374028805504160f0471f80ed0559015607080d301ba036c062802b1c9238946d98ce700aa0eec221827d0336390c0a08f6b167e155c35e840f164a3852028c0dd01a6009c05880db01be002c015801d0046472c0aa830d0602045407080fb00a20eec062813901da02da028cddf1a72369476d805102ce0cac0a78469037903ee10583c10a2e03ea0aac2730d1e3d1c12240fb861a009c00e8187134a0c0408a8a45032203ec0aa8d810656044a0aac191018e041c5898d0d2126055207dcdd91982352459f840f0fd102de05b8d4d198e377c07d8dc0816f01440ab8e7d1af233e405b8e9882af064414381571a7236945ad83ff0301055e14381910776110c09c81570302096c6a382191b090ab610583c11c7e388470c825b04323842129c0d301ba037c0018d431a220cac0d683f90225000e06f8053003a059c00181871e96317c1cf8055029d061e13683fb1489000e01881670322037406f81d7030e103c59f81eb162603a4001900b06d61c040aa8ed483d7379c6ee83bd1bb5061e0c882bb0fd2379c6df83f9065606b2085c10b030e07ac71b83c11c7507ae15d87e90a2e37520c3cd970782364a085cd23078234a2005c0b10166061c07080d301ba037c06d80b50056042c097800b03063dac1d7806304ae0c6409c826d059504e679f8da11e763b5c7218d3101f7015405bc44302ce053a031c0631e4e3cbc1dd8f2280c704e479283bd1e41002e00e810b02520384013812f00c602c4059818701a6037c06d80b50056008c1d885e90b6a2e540058dc504e6372415f8b3f1e8e0af42b080b71afe078415980fb0272014c79289111e4104e610583c11e3d03ee79a85bd0819002e0598215016a17a4058818706363d8c12b830907f203ec28a800a8217007403180df01b602d4058802b004e04ec1d78121038204e408a82bf0455018e07080d301ba037c33f8683039207441a6803302160b7c7c586730e4e0ff4031410b81be03840e8803301ba034c05880b3030e16d410a810b04b630ec1928ebc821700740118027172a072433f8561094607bc1568853021503860f580b5016600ac094826f01c20c9c1d885e9042a07c2070c327003a09bc015802301c2472c06980df01b602d405983b1075a3dac59f870f0b920b9403386830d1e0cbc6e2843907e2094c03d833e84a7299c18f87e083d7037c06d80b5016202cc015802703d2079c0ea8143075e19fc3418621075a04847b581eb059208aa0f8c1f1051e094c165422b9fd6012c18d40b7816e08ac1e08928865f18dc31c8036865b1a3c11c8152865311fc13943278382008c013801d0a7e02d4059802b075e179c2c14325832a0fe412b4323816a2f72190c07f12350c7e38d88d514d10c760e488b50a450c6e0cf82cf0ab2294218cc25701560a4a007c00f12cd01be007806e862f003c201400b877e002a18ac00f19750c4e1e1800a81f7003c07d4311801e2552078c00f01e106de00781b68293003c0a4430f801e2372141c00f05050c2600789768493003c12441e383c6002a033c0670015090e0078242854f003c153408f811e002a06ac0d500150c1e007896285ff003c7d540bb8176002a162c2c50015038e00780e285eb205c005422d845a002a0cac19500150946007825085e7003c7ef42f1927e002a09ec00f02790bae0078fae85d3003c84842e7801e0f52172c00f1e390b7e7f8800a85b3340400540e5801e039216ace27001502e600780b885a7003c58242cf801e202a165c00f0b290b260078edc8587003c4fd42bf93ca002a15ccd5100150ad6252800a8567003c5fb42af801e1f62152ca0500150a4e00788ca851f003c4634281801e231213fc00f21bd09ee007911884ef003c6b642739ece002a012c00f004909be007831a84cb162c005425993ae002a12bc00f13f909160078658847744e4005422fa12a002a112d14d0015087e598800a8437003c55b420f956a002a0ffcbd7001507ce825800a83d319b400541e78d9a002a0efc4df0015076626e800a83ab3e7c00541d18cc2002a0e4c6990015070e32d800a8383193400541bf801e23ba0dec00f121906e60078a1c836b003c50741b1801e20fa0d6c00f1421068e0078a9e833f003c18f4193801e07520c3c00f0639061600789b4830716ac005417d8b5e002a0bcc00f143505b6007894882c7003c4cc4161801e28620aec00f057105462d8800a829b198c005414b8cce002a0a1c66b001504ee334800a825b003c4b04113801e285a087c65f0015043600789f6820b003c3f840eb801e0ac4728408b861606740c4816b01160992029c0eb1b56014c4818d8301da35dc12d810481db002c48080b3008606b410a85ab09e9032648080b52111014e005803301d636ac0d18d9f077a368c0f38d7701da360c13d88cd001a)) (q (ReplayFast.packedGroup 6 0x34c01e800d08662b3c0fa8b9b0106027c0cf80851566362425080a8813f065c08a40839d3a1a0c33f862d046a03f411b8243049203cc411400d8046187c09d867f0d0609d401e80d31d3a18b4042802b004e0fac01983e707ba02e40088047001a02540418235046e178404c8cdd05ce0b4c43782e3072a145c2588a508133308457e81771045020e0068085033e187c09d85e101323af40918125032a40c412b40278046004474a4023808e004401381d5028607a433f86810d06187c30e8023022e264c7ca834d173a1784041815e8047009c0ea86832022050c30f86810cfe0104015804700b6280404f8385040e07841a68389084e1784056819f00462c8c77b40ad8472057a04fc047004e0754341901100b628040f4800d010a011c00885e1023212b452a405b83d202140a1861d03aa19fc02081ef008e0eb42ad8f950bc234ec87681e1076e030405f82d3015a048402581fd1f0a071c57f4027808200ac023815107ba0fac1f381b71a7643b410381e100b619fc33a86810d0607240e181e5010a014c2198acf199a0fdc1f283430bc2067c0138ab280b701040158151040e07841f383eb07ba016c04f8f77015e1a2c34784fd1bfd02be01583eb00820f741f38523013f02140158151040e07848768047013e35a402985010852054c196811502b6067c12a85e1004f36242508257004d027e09d861b02e2014c034c5cd0879016e02d802b808e2334034800b039207a42da85cb005608b411185bf006101a605785df0ff604ec0ea861d06b216d2001ca350082000c10340478382079c0be813b015e031a008c011052a038403481c105be04ec0238e9c80d30044070829500d2084c14d90eb03b6353c04f801d1d3a047c0ea80e901323c6c73480b51de903a67868e651de202d67c281fb052605444664099816a3e140748e6303f6026446640e98bb20a3a05acef9016a3742070c2e905d62e82008c2950516070416f813b0cfe1a0c00882da81b726ac2a581fc8193145c71584a11abd031e0e081e702fa04ec062c1c9001502de1e083bd0066264c75f40b589620b2a029c00d001602d404284ad14aa014c05b8033150a24ac25340b780ea14444d28599016317641254053801a021425680b0801b002c760800d0066014c05ac17d03cd014e542892b1e1a0fac2f78f0a801b3b0400585f30be23c2c786817d0bc1002e042800d090200cc1e683c1000e014c7f480c900163b0428b809d0562068a029c085001a120401983cd000e0f041058efb1d7e3ee42f88052801b2334042800d018a02dc05a40c58c263dea05bc8cd07820ef41e280331e063afc06f85bf095a122418384550446242a05ac0851d82061c058c2b100e9003604289930e8600cc05a80db078242240058517030e00343e789a51932399204bc4ad060d021604b81c103ce04ec33f8681010a02c41108c5b006502c604b81e702fa070409d80af85d603742ef88cd05e5021604280dd04f5021604b81e70aea00040e0813b0d0619fc0be82df1d8a021410c8e68813305440fe4097812e178413f82911309025e04b85e1015e085c762814901ea09ac74e803d01320752057cec5000230ec10e80411e3202663eb8336812f17845e340638a120af402fc1c90a4d01561fe8a6680a73c6c1058f0480a33c3434a8ef080973be404c82ca8087067c13782d31c060ce41738f410485008e0ea819505960a3c12b84bf1e363c242b38f188027067c0f8400d808623343a187fb00260b7c2ab858f016a3e3c01180b3006200cc025800d070608f4022809d12e2017c096404b8aaa1d0c05a8f8f119a036c058827917d60c2c181804b04560b3c47c812318423232009c02303aa050c33f861d023a157410181d50d0619fc13881430c3a157431082df016a3e3c01180b3042217ac0578ad10512308462580ef1bfa40d40d7841100260b4407f8df5031a104c2848a328027004c168403183921494291868b026600ae06d81c903d204ec7f48a351725009e0d6807f0fee246a011c003184500360068ec107823b12006c307030e3c241dd85071e020c447b5855714c1002e71883c11c59000e07080dd01be036c015800d0646000c7268e471c460ef47208f6b0aae03b470982191c35000e19180df0016025c006805300a200c400e80b30162036c54880270056008c8e5815505ba03140eb800302ce01547978c5f1bce1b1475981e116a639cc706813f1659015602880df0016025c006805302ce0c8c018801d01c202c406d8a91004e00ac01191cb02aa03740c3805503d6063c0748b11018e1b741fc87e280ab059c01981d10056007401191cb004e3dac59f855701da2e5420791ab03da0aec11b82291b7d014601580b5075e037c00680d301b6339400582dd012e014c01380b10056007401191cb02aa350c0c38a91198a2c4436e901907ea33540708d37077a34bc7b5855701da2e540f6825316a6349a006c0b101b6034c06f800b012e2a44013802b003a008c8e5815506460144031800d00aa0f0428b818719822694522818f0aee2c4204bc0270162036c06f802b003a008c8e58155022a09bc180405180c6009c05880db01be002c015801d0046472c0aa805100aa145c0c383c10416038406980b71ed62cfc2ab8b95081e03b479881ed03a246ac04b8d4902ce23e204bc18f012e) (ReplayFast.packedGroup 6 0xcbc02982a1055626ac60f86e108c60ff4237873d0f62077c141850700c6016c3ad89c480c717542998c7908fa0da411383ad1d3a0e64162856f14a9016e158818480a70cbc028c9ab009717543e3404983820a32023c5a10309011652a8d0500e900f628284108073238409e40378a96294a01ac5d505c229ba019c1c9007d00c602790e080033cb4000402b824e0002014c1f30001009e0948000803f04bc000401b826e0002009c1d10001003e0a68000801700dc06680ca800f04cc0004005806e152c0654001800a04ac00040058002077c0098005000e002c000800f05aa14e40c1801b014219fc2ad80c1053a2cac11d400f801e007c2408033013a28da00fcf550001003e0ae82051282003c72e401b811e3f9c0504017855603c2009c0070016004c00083fd006612040e98135119a04c44c98028802311bc4ce40058002002c00381df026204d44668231000a037406f8033002207747f585eb00660ff41678bc4802302741fe8a36800b23340bf874300ba007c1d98011017a02fc659820d028a051c01480331afe3464002401180ba1e1c00f801b0e8628d4466823102fe004400b80c10052009c18582230311009e11f8026805337948664027890200cc04e8045004d005e1d9817f00d6030c244803319e6005c0c4830b060a02740138045052e00161618004804f0ff44b840178d160f7c111806707d90046175815d21fe05ec0454007800204c4008800b002601ec00b8027000e00cc1fe8029196a362a014c3b518ee0b4c6c4402783820b5429c81830cfe19d40d08d8e802f0044009807b0002005c0c18246802f0404005801300f6001c01983fd134a291408388f8800f002c0088013002e03940718cb309023a6c2e488cd000e316c4c980df0b7e1f5c34780e702a6158400d82d31fa218ac75e82f9062900460098011000216d41e78246804726a408388fc802f085410980b31845004e0ef8000802300040ef8001001600440878017134a004c1e38246802f002c00b83c70045005e00084bd0196069c0dd40118382002c00084bd0296163c0be8011002e008c0dd80ca8047008c52281ad00330ff400c402383f600860558fb0802f05f400084bd134a00dc00980ab09561e0475d4011801607040a5817d0022269401b80130156163c00084bd1aa5004e47581850092277a008c1a70202000400584bd03f6004401980e501c60f5c2df86ab1cda176c1894011800212f41fe80cf1489002e0ec8000800b3bbc1dd8ef08003002c00081e902a200447c5858f08c600145dc4001801600441f58000800b005c023801108c600142ec814918562fa2000c085002612b402380010536076c6a78050800300840008023043a3c2a011c047022e0042010c017008e00840084013802e011c008800514aa0c1c76380130043045c7604013802e011c2b585670002353c764400b802e004c0054017800a0572009c00502ba011c009801700420e840a44021800a0c1a00bc0b71d89004e002801102ba011c74d8013060e3b02009c011008e3a6c78481c90276187c25780630a12372c28e8c21002d004600280110382079c0be813b02ba0312008c011000a004c0ae800a802700440f485b50062004600881e902a2004c002820502ba024c1838e5c802707242848034802300cc009800502ba004406a805280230044009c00502ba076c00983b716820f7474a401388be0b4c009815103aa050c33f861d1402156a009c005040a3f8415b4011800a0814042815d0a22250473280971cb900362ea80da800b00ac0238011001a0ba4175827701ba094487f80050026008c01087570c420b3409d814305e6054466c4023800a003406e802b05d60bfc0238b3d07ba045c0ea805b05e5008600080210596020414740219b8e2d1c77880771de9004e002800d01ba0bac1748251008e09dc0918c21024a04840bf88d100420acc0538ef8800b003406e802b05d60ba487f8251008e09dc008803d04c626140118005024603e40928c210242362417d8029076e004c1f583e71566128452282571c71004e0ea81190d0229542848016800b003417482eb01ba43fc128804704ee004400289031402050c00986210ead0016015800d01ba00f41748023008e098415a8027028600e409d8acf0cea064c4118005022900e6015800d04c20ad4013814307ba037401e82e905d6098c0118251008e09dc4c290ff190a0b1c019809905f6144418d4027801a0984023827705d2094417582b701ba43fc31087570072012a011c20f043e0252006c02b001a087c00681c90056009c1f5802300d2088c29140698392034c01e8f77012900360158027001a0f74029400d8056009c1f383eb004600341118068801b00ac013808507d600cc1ee8011008e0034038851114ce02045284071808e1782006c03d001a0214015802707d600cc1f383dd02a2008c0088123024a30840418621038601c417e819f1d7a0b3c064825680e3187430d8c210b9a02e4023825f02d610a40a9836704aa17843108c21010a027c0d582f900e1027e3108085055e0914038cd8900e212842818a448107173405c8047027619d43408e9d086605cc5cd808306ca05a2041c08501ee2ec401683e315663624250846a801b00ac01383eb07ce008c05c861f0c4a18a4316813b0cfe1a043418e9d04ea))) (q (q (ReplayFast.packedGroup 6 0x7bc001810508321d5c160883a8007004400280170a960ac401a8003139246da00bc01100b60012001c30d002207040048205003e000c132867f002e00c40d98756802f37dc10281750082047a001c01b0005004600f867100220014004802b005a2d0400b801d061a00940ef82f0803b3fbc5a08a430a7207040f7801d021208bc0ac81a51cb6174401b9067236e358c39e402b805e001431c803902f231740158958807300bc0028639137100be0028639061a00bc01c803b1f3a05b201dc1b10022044c0d6801f000a00240f785cb040232e40df808d228200f201cc02f0bb216641258004805f0c3400f80050c7200240f7817914920ac40158959049e3de441d8023044e0132015c005003e18e400481ef060629cc370826710761fcc38d82a2803f001431c800903de007c33988530e8a419c086401d8c7219fc37087f3003a0bc40ef80ba803f004400282cf003e0a047e4850713fd007e00880050a960a4c167801f0c72002400a82c308de00e41478599140d007e0028639001207bc7d6816e803b446c03c401180220af427f8005001207bc054850900ad004600882f50c42186c30f81c9000a00240f7801f00560c0c01f818b128e09748768d3b003a0bf440682d31fa2101c0af402b85ea070430f81d9033e00bc015401f85ea186c0e4817103960c2c00f8188805707240b7871f1eda446c52a802b0ab2142403e402f84ae00bc65c82b2805f0bd40e0828f0bb2095c30d81c900920afc0ce829308c60d841614011801207bc0088005041e05bc3938832802307640e48011005e13fc0e58526805f002417a81c1061a00140f780a9005e0b5c15387f7004500be31f81c10e3e1c847b6873d0d2e2fe4833821a8023002417a8b41008242a4102861d03b2072470f868d0d1e00042ad4005801200144d281d900220c344cf803b0c6e00740218009000a2694008830d0076007417a81c113521764310861b0392172c3ab830302d6178420c82bd0a12011200ec2f50c3a1884102875703c200c47ca4011800a00744d2400581b2271c03180050012267c01d86370022011c0ef802e808f0024002803b0022267c31b8043005a26ac2f08f85183e14447b04043861a00944d48f9d126d009629c80bb0cfe1a0c084815921520bda008c30d00f616640ef8073135202ec29c913d0cfe1a0c0ac80392152387a002c0050b42269a002c0250a1e0044002819f0076010c02383fd03be3ccc28b8d14808f001401d8043004b3e2c012404380a6011a002cf8b000a01ec017c3fd004b307c4d540058012081418185cd1a7643b46fb850f03be0014018804f1c3e081c1a191cb04de041416981a918c6010c1a6829f085a2f2c76c851700b100160048205060634ec002802501222edc2318050800b077c004820521da37dc0028dfd005e017423180070082081c08f85e1067e40c40828ca880bb3e2c7c28401177101461508f8b1f0a3382017c00921da077c3388d3b1bee00bc0e0819907b22b0a017c2c50d02070410283030ce234ec8768df7046605d40cc8fc104720f92016c0090b9608bc1528355005e00e2012cfc1008200940168acd02220cec104826f05a6380a024c2f50c360ae201cc2010b9608bc152835500920e3a017d13d05e100260178009007201442cc90670e76026c7b68bf914e5014601c802f00a2014e7c5872280a307040048df90cfe099403d40398072014c004402f801200bc02880538b3205e2028c02f0073070417a80378226141c03a402f80121684004802f0c7201ec2cc81df006e099416286210c3a100414790210aba256434681f7039d00de0048599005e18e433f8683006e10041478a490aba29cc52a852f07a500de0e4867f1bf229942838036805f01ec2d0859903be269c4d48df90cfe0b12004c00902c60024013c99f0c6e0ac4028401d85ea070403240098012019c02982f50382076400e8293051e0b2c0fd802f0a6215f473a401d80120c3402982f50c42072400e803f0eae08d410781d9000e259413f822300bd00760338053003a001c00f8aed13e2019c029801d05ea18840e081c9000e007c0138883042a1a3c60c402782ba009c01c80a4803b076427e8007003e0964194805d00d2007403f802680d30c144c1401d89fa057417a81c103b2001c00f82590652017400e8213004e00e60838d7b1ae608646c34027845200e2004c05303b2002427e800700bd0026033805305ea070400480271cde07ec0358e9104323b4413b806880d7353c034c1fd1e6d009e0ec819f020a0c0c003805f0d1613fc06b400985ea0704576801f000e186c2f085cf001208940138e6f01123cda013c15d033e0bbc176830501460a64187803880130bd40e08aed0bc201a4013801f000e076415e806b05a60fbc0378089001101ae0ae8e6f01d63b42034c007071a264c295406780a607640e481ff05b21a2c00040639f0a1fba029c06700a605747f080171cc1014e033803501b2014c3e382a11ab2018a008c0111349019e06c805300ce0054031c0630dbe1ae4034806b050a28f2035c5d5048101a60dc85510369019e06c808700ce06e400b804a80cf067c0ae80d90562012c4a98ed080a7014c197806382260ac40258a6880a7014c054405b8a960582029c053065e040c083805b00ea12fc0dd405b8a0e0ac40258a5680a7) (ReplayFast.packedGroup 4 0x2e00380030306003c006800b03a6039418b892b1d9e1a54775400d800e000c0c1801100a9002e0018183001e3b8c13b81051eba1a547974007802a0034001858f000e002c00480170c7201b400c80090c72000c2c78957006a378a00cc0170562040400486391836012c5744015801a000c2c7800b0012005c31c82b100da093c00c863900962ba400a82a91531006631c804b131d002e00580a88027004c16240018026000200ac0130389002e00a80cb0016002447d8a3900c20592005c00b11f6002c065801904da294a00cc00b019609a4004400b80260064001800f002e00240038dc508c6002c0fd80030b1e02ac2a740198006163c004801703f6008400c8a44802b02ac00481fb20fd0046008801f002d00460098011003a005400280251ca600a40fc4025800a007c008801d002a06d40d684ff07be0734089401d801a007400f8160803b0024012801f035a001400e8269035900960df801f8006163c0588008803b09b403a40118bb2002400e801f0022163c125401f8012003431c8f9d12ad00762ec80090c72005c008858f1bc605b200bc00d02c1004e0098002801b152c004c0030b1e009c0b1400582a20042001c00900060044002800d0a9629b2006c6390b32090402d4009800600440064003803e00240088205000a)) (q (ReplayFast.packedGroup 2 0x2c0018183001e00442e484fd001a057408d831d002a078c147819f0001005600680070006060c00883210012008c12789588003002c001800f1d9e3b341de80011d9500360058009000e000c0c1801100660a3c83391910e79002e003800303060044005818714a9002e00380030306004400582b102f1) (ReplayFast.packedGroup 1 0x1b0006005c004801101a20004001801314d9000e0028001800e000c0c1801102f2000400480070006060c31c801100da28ea000c0070562))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28699 : (runProg 6 (evenMask 217) (s28699,get4 s28699 0) p28699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h47 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4087 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R (R Z5423 u27 27) u91 91),Z909,Z909⟩,⟨Z1902,Z6400,Z1902,Z1902⟩,⟨(R u57 Z2936 57),(R Z7322 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z271,Z4443,Z271,Z271⟩,⟨(R u7 Z1141 7),Z5521,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u120 120),Z6646,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3202 126),(R Z7589 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z440,Z4968,Z440,Z440⟩,⟨(R u126 Z1530 126),(R Z5772 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2394 126),Z6975,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,(R Z7744 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z700,(R Z5283 u107 107),Z700,Z700⟩,⟨Z1741,Z6154,Z1741,Z1741⟩,⟨Z2658,Z7121,Z2658,Z2658⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4245,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R Z5443 u27 27) u91 91),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1951,Z6468,Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z7437,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4555 u106 106) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z5610 u106 106),Z1182,Z1182⟩,⟨Z2151,Z6885,Z2151,Z2151⟩,⟨Z3317,Z7625,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z5022 u107 107),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5812 u107 107) u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2500,(R Z6999 u28 28),Z2500,Z2500⟩,⟨Z3564,Z7771,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,Z6206,Z1773,Z1773⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7148,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4321 u27 27) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1074 u117 117),(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1981 7),Z6532,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7463,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R Z5663 u106 106) u107 107),Z1235,Z1235⟩,⟨Z2244,Z6910,Z2244,Z2244⟩,⟨Z3375,(R Z7690 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z5201 u90 90),Z621,Z621⟩,⟨Z1653,Z5950,Z1653,Z1653⟩,⟨(R u121 Z2548 121),Z7026,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,Z7810,Z3617,Z3617⟩⟩,⟨⟨Z788,(R Z5356 u90 90),Z788,Z788⟩,⟨Z1823,Z6260,Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),Z7244,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4364 u27 27) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R (R Z5484 u27 27) u91 91) u117 117),Z1114,Z1114⟩,⟨(R Z2024 u111 111),Z6586,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3115,Z7520,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z368 71),Z4931,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,(R Z5717 u107 107),Z1461,Z1461⟩,⟨(R (R Z2289 u106 106) u107 107),Z6937,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3427,Z7722,Z3427,Z3427⟩⟩,⟨⟨Z653,Z5236,Z653,Z653⟩,⟨(R u65 Z1701 65),Z6084,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z7073,Z2611,Z2611⟩,⟨Z3661,Z7851,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z6328,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7276,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4099,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5427 u27 27) u91 91) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z6410 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2945 57),(R Z7357 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,(R Z4475 u106 106),Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5551 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),Z6660,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3206 126),(R Z7593 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z460,(R Z4981 u106 106),Z460,Z460⟩,⟨(R u126 Z1542 126),(R (R Z5784 u106 106) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z6982 u28 28),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3503,(R Z7750 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z704,Z5293,Z704,Z704⟩,⟨Z1754,Z6168,Z1754,Z1754⟩,⟨Z2663,(R Z7128 u28 28),Z2663,Z2663⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4259 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,(R (R Z5447 u27 27) u91 91),Z1024,Z1024⟩,⟨Z1959,Z6492,Z1959,Z1959⟩,⟨(R u121 Z2961 121),Z7443,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4584 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1193 20),(R Z5620 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2161 u46 46),Z6889,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,Z7641,Z3321,Z3321⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z5029,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨(R Z2504 u111 111),Z7005,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3589,Z7780,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5322 u27 27) u90 90) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,Z6216,Z1790,Z1790⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7163,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4327 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z6542 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7470,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4659 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1253 57),(R Z5672 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2250,Z6919,Z2250,Z2250⟩,⟨Z3382,(R Z7696 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z631,(R (R Z5209 u27 27) u91 91),Z631,Z631⟩,⟨Z1657,Z6040,Z1657,Z1657⟩,⟨(R Z2581 u54 54),Z7046,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3632,Z7822,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z796 76),(R Z5366 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1830,Z6288,Z1830,Z1830⟩,⟨(R u126 Z2815 126),(R Z7249 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R (R Z5490 u27 27) u91 91) u117 117),Z1121,Z1121⟩,⟨(R u56 Z2038 56),Z6600,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3120,(R Z7527 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4942 u90 90) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5739 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6944,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,Z7728,Z3443,Z3443⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5241,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,Z6108,Z1712,Z1712⟩,⟨Z2620,Z7080,Z2620,Z2620⟩,Z3670⟩,⟨⟨(R u65 Z854 65),(R (R Z5393 u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),Z6336,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7285,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4113,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5433 u27 27) u91 91) u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1925,Z6428,Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z7404,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z293,(R Z4519 u107 107),Z293,Z293⟩,⟨(R u71 Z1163 71),Z5561,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6682,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3210 126),Z7603,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4992 u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u63 Z1562 63),(R Z5794 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u47 Z2459 47),Z6987,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3519,(R Z7757 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),Z5301,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1761,Z6178,Z1761,Z1761⟩,⟨(R u56 Z2667 56),(R Z7136 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4288 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5452 u27 27) u91 91),Z1046,Z1046⟩,⟨Z1966,Z6502,Z1966,Z1966⟩,⟨Z2965,(R Z7449 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z320 71),(R Z4616 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5630,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2198,Z6893,Z2198,Z2198⟩,⟨Z3326,Z7671,Z3326,Z3326⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z5040,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5843 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z7012,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7789,Z3596,Z3596⟩⟩,⟨⟨Z772,(R Z5344 u90 90),Z772,Z772⟩,⟨(R Z1814 u67 67),Z6232,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2706,Z7176,Z2706,Z2706⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4339 u27 27) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5474 u27 27) u91 91) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6552 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7482,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),Z4688,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5680,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,Z6925,Z2259,Z2259⟩,⟨Z3390,Z7703,Z3390,Z3390⟩⟩,⟨⟨Z641,(R (R (R Z5213 u27 27) u91 91) u107 107),Z641,Z641⟩,⟨(R u1 Z1666 1),Z6052,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,(R Z7058 u28 28),Z2589,Z2589⟩,⟨Z3641,Z7828,Z3641,Z3641⟩⟩,⟨⟨Z800,(R (R Z5374 u90 90) u106 106),Z800,Z800⟩,⟨Z1846,Z6304,Z1846,Z1846⟩,⟨Z2825,(R Z7256 u28 28),Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨Z247,Z4396,Z247,Z247⟩,⟨Z1126,(R (R Z5497 u27 27) u91 91),Z1126,Z1126⟩,⟨(R u56 Z2046 56),Z6614,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7544,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4954 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,(R (R Z5754 u106 106) u107 107),Z1485,Z1485⟩,⟨(R Z2345 u111 111),Z6955,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3449,(R Z7734 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z680,Z5261,Z680,Z680⟩,⟨Z1724,Z6126,Z1724,Z1724⟩,⟨Z2644,Z7091,Z2644,Z2644⟩,Z3677⟩,⟨⟨(R u20 Z868 20),(R (R Z5399 u90 90) u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,⟨(R u56 Z2888 56),Z7292,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4219 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),(R (R Z5437 u27 27) u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6448,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7416,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,(R Z4539 u117 117),Z298,Z298⟩,⟨(R u71 Z1171 71),(R Z5573 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6700,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),Z7614,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5015 u106 106),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1581,(R Z5800 u107 107),Z1581,Z1581⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6993 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3528,(R Z7764 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R (R Z5314 u27 27) u90 90) u91 91),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1765,(R Z6194 u28 28),Z1765,Z1765⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7143,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4315 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1060,(R (R Z5458 u27 27) u91 91),Z1060,Z1060⟩,⟨Z1974,Z6518,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7456,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4628,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5648 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u47 Z2207 47),Z6897,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3335,Z7683,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z595 76),(R Z5195 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1640,Z5855,Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z7018,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7798,Z3613,Z3613⟩⟩,⟨⟨(R Z781 u12 12),(R Z5352 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1818,Z6245,Z1818,Z1818⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7217 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3806⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R Z4348 u27 27) u91 91),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1105,(R (R (R Z5479 u27 27) u91 91) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z6568 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7502 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4921 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u76 Z1439 76),Z5696,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2285,Z6930,Z2285,Z2285⟩,⟨Z3420,Z7713,Z3420,Z3420⟩⟩,⟨⟨Z649,(R (R Z5217 u27 27) u91 91),Z649,Z649⟩,⟨(R u65 Z1694 65),(R Z6064 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z7064,Z2605,Z2605⟩,⟨Z3647,Z7842,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5380 u90 90) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),Z6318,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7265,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3862⟩⟩,⟨⟨⟨Z267,Z4413,Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5512 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z6634,Z2058,Z2058⟩,⟨(R u126 Z3198 126),(R Z7568 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4959 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1496,(R (R Z5764 u106 106) u117 117),Z1496,Z1496⟩,⟨(R u126 Z2382 126),Z6967,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z7740 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z686,(R Z5270 u106 106),Z686,Z686⟩,⟨Z1735,Z6136,Z1735,Z1735⟩,⟨Z2648,Z7103,Z2648,Z2648⟩,Z3692⟩,⟨⟨(R u20 Z877 20),(R (R Z5419 u27 27) u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1893,Z6380,Z1893,Z1893⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7300,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R (R Z3914 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4091,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5424 u27 27) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1908,Z6404,Z1908,Z1908⟩,⟨(R u57 Z2939 57),(R Z7333 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z272,(R Z4453 u117 117),Z272,Z272⟩,⟨(R u7 Z1143 7),(R (R Z5542 u106 106) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,Z6648,Z2078,Z2078⟩,⟨(R u126 Z3203 126),(R Z7590 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z446,Z4971,Z446,Z446⟩,⟨(R u126 Z1535 126),(R Z5777 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u47 Z2402 47),Z6976,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3472,(R Z7746 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z701,Z5285,Z701,Z701⟩,⟨Z1744,Z6156,Z1744,Z1744⟩,⟨Z2660,Z7123,Z2660,Z2660⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R (R Z5444 u27 27) u91 91) u106 106),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1953,Z6472,Z1953,Z1953⟩,⟨(R u121 Z2958 121),Z7439,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4567 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,(R Z5615 u106 106),Z1184,Z1184⟩,⟨(R Z2157 u46 46),Z6886,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3318,Z7626,Z3318,Z3318⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z5023 u107 107),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R Z1603 u127 127),Z5817,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2501 u111 111),Z7002,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3566,Z7772,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5319 u27 27) u90 90) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,Z6208,Z1787,Z1787⟩,⟨(R u20 Z2681 20),Z7153,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4323 u27 27) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1075 u117 117),(R (R (R Z5465 u27 27) u91 91) u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1984 7),(R Z6534 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z7464,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4649,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1242 57),(R Z5664 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z6911,Z2245,Z2245⟩,⟨Z3376,(R Z7692 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z625,(R Z5202 u90 90),Z625,Z625⟩,⟨Z1654,Z6030,Z1654,Z1654⟩,⟨(R Z2556 u117 117),Z7027,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3618,Z7813,Z3618,Z3618⟩⟩,⟨⟨(R u76 Z790 76),(R Z5361 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1824,Z6268,Z1824,Z1824⟩,⟨(R (R Z2741 u54 54) u61 61),Z7246,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4371,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R (R Z5486 u27 27) u91 91),Z1116,Z1116⟩,⟨Z2030,Z6588,Z2030,Z2030⟩,⟨Z3117,(R Z7522 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z369 71),(R Z4933 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1464,(R Z5723 u107 107),Z1464,Z1464⟩,⟨Z2295,Z6939,Z2295,Z2295⟩,⟨Z3428,Z7723,Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z5238 u107 107),Z654,Z654⟩,⟨(R u65 Z1703 65),Z6086,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2612,Z7075,Z2612,Z2612⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R (R Z5388 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1858,Z6330,Z1858,Z1858⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7277,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4100,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5429 u27 27) u91 91),Z917,Z917⟩,⟨(R Z1922 u117 117),(R Z6412 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2946 57),(R Z7360 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,Z4487,Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5552 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u120 120),Z6668,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3207 126),(R Z7595 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4983,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5789 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6983,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3505,(R Z7752 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z5294 u117 117),Z705,Z705⟩,⟨Z1757,Z6172,Z1757,Z1757⟩,⟨Z2664,(R Z7130 u28 28),Z2664,Z2664⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4263 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z5448 u27 27) u91 91),Z1032,Z1032⟩,⟨Z1960,(R Z6493 u28 28),Z1960,Z1960⟩,⟨(R u121 Z2962 121),(R Z7445 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4591 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5623 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2162 u46 46),Z6890,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3322,(R Z7647 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z5031,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1614,(R Z5828 u117 117),Z1614,Z1614⟩,⟨(R Z2505 u111 111),Z7008,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3591,Z7781,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z6218,Z1791,Z1791⟩,⟨Z2694,Z7165,Z2694,Z2694⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4328 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z1082,Z1082⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6548 u28 28),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u57 Z3032 57),Z7472,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4668,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1254 57),(R Z5673 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2253,Z6920,Z2253,Z2253⟩,⟨Z3384,Z7697,Z3384,Z3384⟩⟩,⟨⟨Z632,(R (R Z5210 u27 27) u91 91),Z632,Z632⟩,⟨Z1658,Z6044,Z1658,Z1658⟩,⟨(R Z2582 u54 54),Z7048,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3633,Z7823,Z3633,Z3633⟩⟩,⟨⟨(R u76 Z797 76),(R Z5367 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1832,Z6292,Z1832,Z1832⟩,⟨(R u126 Z2816 126),(R Z7250 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4391,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R (R Z5492 u27 27) u91 91),Z1123,Z1123⟩,⟨Z2041,Z6602,Z2041,Z2041⟩,⟨Z3121,(R Z7529 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z392 1),(R Z4946 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5741,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,Z6945,Z2339,Z2339⟩,⟨Z3445,Z7729,Z3445,Z3445⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5242,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1713,Z6112,Z1713,Z1713⟩,⟨Z2623,(R Z7085 u28 28),Z2623,Z2623⟩,Z3671⟩,⟨⟨(R u65 Z856 65),(R Z5395 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1863 68),Z6342,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7286,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z5434 u27 27) u91 91) u107 107),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1928,Z6432,Z1928,Z1928⟩,⟨(R u121 Z2950 121),Z7406,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z294,Z4523,Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5562 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6688,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u47 Z3230 47) 63),Z7604,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u76 Z477 76),Z5010,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u63 Z1563 63),(R Z5796 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u47 Z2461 47),Z6988,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3521,(R Z7759 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5305,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R Z1762 u106 106),Z6184,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u20 Z2670 20),Z7138,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4291 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R (R (R Z5455 u27 27) u91 91) u107 107),Z1049,Z1049⟩,⟨Z1971,Z6512,Z1971,Z1971⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7451 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4623,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,Z5633,Z1210,Z1210⟩,⟨(R u47 Z2200 47),Z6894,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3327,Z7678,Z3327,Z3327⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z5045,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1637,Z5845,Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z7014,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z7792,Z3609,Z3609⟩⟩,⟨⟨Z774,(R Z5345 u90 90),Z774,Z774⟩,⟨(R (R Z1815 u67 67) u107 107),Z6236,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7198,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4340 u27 27) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5475 u27 27) u91 91) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6554 u28 28),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R Z3092 u64 64),Z7484,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4695 u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5689 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2264 u12 12),Z6926,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3412,Z7704,Z3412,Z3412⟩⟩,⟨⟨Z644,(R (R Z5214 u27 27) u91 91),Z644,Z644⟩,⟨(R u1 Z1672 1),Z6056,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z7059,Z2596,Z2596⟩,⟨Z3642,Z7829,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5375 u90 90) u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1847,Z6308,Z1847,Z1847⟩,⟨(R u56 Z2826 56),Z7258,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3859⟩⟩,⟨⟨⟨Z261,Z4400,Z261,Z261⟩,⟨Z1127,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1127,Z1127⟩,⟨(R u56 Z2047 56),Z6622,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7557,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R (R Z5755 u106 106) u107 107),Z1487,Z1487⟩,⟨Z2346,Z6957,Z2346,Z2346⟩,⟨Z3451,(R Z7736 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z681,Z5262,Z681,Z681⟩,⟨Z1726,Z6128,Z1726,Z1726⟩,⟨Z2645,Z7093,Z2645,Z2645⟩,Z3689⟩,⟨⟨Z869,(R Z5401 u90 90),Z869,Z869⟩,⟨Z1879,(R Z6362 u28 28),Z1879,Z1879⟩,⟨(R u56 Z2897 56),Z7295,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4227,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),(R (R Z5438 u27 27) u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6452,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z7418,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4545,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5575,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6710,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),Z7621,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5016 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1582,(R Z5805 u107 107),Z1582,Z1582⟩,⟨Z2491,(R Z6995 u28 28),Z2491,Z2491⟩,⟨Z3531,(R Z7765 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5315 u27 27) u90 90) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1766,(R Z6196 u28 28),Z1766,Z1766⟩,⟨(R u20 Z2675 20),Z7145,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4316 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R (R Z5459 u27 27) u91 91),Z1070,Z1070⟩,⟨Z1975,Z6520,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7457,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4632,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5653 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2209,Z6899,Z2209,Z2209⟩,⟨Z3341,Z7684,Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z5198 u90 90) u106 106),Z599,Z599⟩,⟨Z1643,(R Z5864 u117 117),Z1643,Z1643⟩,⟨(R u121 Z2541 121),Z7020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z7799,Z3614,Z3614⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5353 u90 90) u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1819,Z6248,Z1819,Z1819⟩,⟨(R (R Z2718 u84 84) u120 120),Z7220,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3808⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R (R Z4355 u27 27) u91 91) u117 117),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1108,(R (R Z5481 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6576,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3102,Z7510,Z3102,Z3102⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4922 u27 27) u91 91),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5700,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u76 Z2286 76),Z6931,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3422,Z7714,Z3422,Z3422⟩⟩,⟨⟨Z650,(R (R Z5220 u27 27) u91 91),Z650,Z650⟩,⟨(R u65 Z1695 65),Z6068,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2607,Z7066,Z2607,Z2607⟩,⟨Z3649,Z7844,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5382 u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),Z6320,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7267,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3864⟩⟩,⟨⟨⟨Z268,Z4427,Z268,Z268⟩,⟨(R u7 Z1135 7),Z5513,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,Z6636,Z2067,Z2067⟩,⟨(R u126 Z3199 126),(R Z7578 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4960 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1497,(R Z5766 u106 106),Z1497,Z1497⟩,⟨(R u126 Z2384 126),Z6969,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R Z7741 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z687,(R Z5275 u106 106),Z687,Z687⟩,⟨Z1736,Z6142,Z1736,Z1736⟩,⟨Z2649,Z7105,Z2649,Z2649⟩,Z3696⟩,⟨⟨(R u20 Z879 20),(R (R Z5420 u27 27) u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1894,Z6382,Z1894,Z1894⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7302,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,(R (R Z4064 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4093,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5425 u27 27) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,Z6408,Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z7349,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z286,(R Z4455 u117 117),Z286,Z286⟩,⟨(R u7 Z1145 7),(R Z5544 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u120 120),Z6652,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3204 126),(R Z7591 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z450,(R Z4975 u117 117),Z450,Z450⟩,⟨(R u126 Z1536 126),(R (R Z5779 u106 106) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6980,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3475,(R Z7747 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z702,Z5290,Z702,Z702⟩,⟨Z1750,Z6162,Z1750,Z1750⟩,⟨Z2661,Z7124,Z2661,Z2661⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4255 u27 27) u90 90) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R (R Z5445 u27 27) u91 91) u107 107),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1954,Z6476,Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z7440,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4571 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z1187 20),(R Z5618 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2159 u46 46),Z6887,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3319,(R Z7633 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z5024 u107 107),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5819 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2502 u111 111),Z7003,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3568,Z7777,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5320 u27 27) u90 90) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,Z6212,Z1788,Z1788⟩,⟨(R u56 Z2683 56),Z7154,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4324 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1076,Z1076⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z6536 u28 28),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u57 Z3021 57),Z7466,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4652,Z334,Z334⟩,⟨(R u57 Z1244 57),(R Z5665 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2247,Z6912,Z2247,Z2247⟩,⟨Z3378,(R Z7693 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z628,(R Z5206 u90 90),Z628,Z628⟩,⟨Z1655,Z6032,Z1655,Z1655⟩,⟨Z2560,Z7036,Z2560,Z2560⟩,⟨Z3619,Z7817,Z3619,Z3619⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5364 u90 90) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1826,Z6272,Z1826,Z1826⟩,⟨(R (R Z2743 u54 54) u61 61),Z7247,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4379,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R Z5488 u27 27) u91 91),Z1118,Z1118⟩,⟨Z2031,Z6594,Z2031,Z2031⟩,⟨Z3118,(R Z7524 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z370 71),Z4935,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5730,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u47 Z2306 47),Z6941,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3430,Z7725,Z3430,Z3430⟩⟩,⟨⟨Z657,Z5239,Z657,Z657⟩,⟨(R u65 Z1704 65),Z6094,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z7077,Z2613,Z2613⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R Z5390 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1859 68),Z6332,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7281,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4104,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z943 u27 27),(R (R Z5431 u27 27) u91 91),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1923 u117 117),Z6416,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2947 57),Z7388,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,Z4491,Z291,Z291⟩,⟨(R u71 Z1158 71),(R Z5557 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,⟨(R u126 Z3208 126),(R Z7596 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4984,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,(R Z5790 u107 107),Z1553,Z1553⟩,⟨(R u47 Z2423 47),Z6985,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3509,(R Z7753 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z707 7),Z5296,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u106 106),Z6174,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2665,(R Z7132 u28 28),Z2665,Z2665⟩,Z3727⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4271 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1038,(R (R Z5449 u27 27) u91 91),Z1038,Z1038⟩,⟨Z1963,(R Z6494 u28 28),Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R Z7446 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4595 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1196,Z5625,Z1196,Z1196⟩,⟨(R u47 Z2194 47),(R Z6891 u28 28),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3323,(R Z7650 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z5032 u117 117),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5833 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2506,Z7010,Z2506,Z2506⟩,⟨Z3594,Z7783,Z3594,Z3594⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5325 u27 27) u90 90) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1797,Z6220,Z1797,Z1797⟩,⟨Z2695,Z7166,Z2695,Z2695⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4332 u27 27) u91 91) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z6549 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7479,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4679 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R Z5676 u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6922 u28 28),Z2254,Z2254⟩,⟨Z3385,Z7698,Z3385,Z3385⟩⟩,⟨⟨Z635,(R (R Z5211 u27 27) u91 91),Z635,Z635⟩,⟨Z1659,Z6046,Z1659,Z1659⟩,⟨(R Z2585 u54 54),Z7049,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3635,Z7825,Z3635,Z3635⟩⟩,⟨⟨Z798,(R Z5371 u90 90),Z798,Z798⟩,⟨Z1835,Z6294,Z1835,Z1835⟩,⟨(R u126 Z2818 126),(R Z7252 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R (R Z5494 u27 27) u91 91),Z1124,Z1124⟩,⟨(R u56 Z2042 56),Z6608,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3123,(R Z7530 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4952 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1475,(R Z5748 u117 117),Z1475,Z1475⟩,⟨(R Z2342 u111 111),(R Z6949 u28 28),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3446,Z7732,Z3446,Z3446⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5243 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1717,Z6114,Z1717,Z1717⟩,⟨Z2632,Z7088,Z2632,Z2632⟩,Z3674⟩,⟨⟨Z859,(R Z5397 u90 90),Z859,Z859⟩,⟨(R u68 Z1864 68),Z6348,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 Z2884 56),Z7288,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4195 u27 27) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5435 u27 27) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1931,Z6434,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z7407,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z295,Z4524,Z295,Z295⟩,⟨(R u71 Z1167 71),(R Z5568 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z6694,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7612,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5012 u106 106) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u63 Z1568 63),(R Z5797 u107 107),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u47 Z2463 47),Z6990,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3524,(R Z7761 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z5308 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u106 106),Z6188,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2671 56),Z7140,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4299 u90 90) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R (R Z5456 u27 27) u91 91),Z1051,Z1051⟩,⟨Z1972,Z6513,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7452 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4624,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z5634 u117 117),Z1222,Z1222⟩,⟨Z2204,Z6895,Z2204,Z2204⟩,⟨Z3328,Z7680,Z3328,Z3328⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5047 u117 117),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1638,(R Z5848 u117 117),Z1638,Z1638⟩,⟨(R u57 Z2518 57),Z7016,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,Z7793,Z3610,Z3610⟩⟩,⟨⟨(R Z779 u12 12),(R Z5346 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6240,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7200,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4343 u27 27) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5476 u27 27) u91 91) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z6562 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7488,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4704,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1312 u28 28),Z5691,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2267 u12 12),Z6927,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3413,Z7707,Z3413,Z3413⟩⟩,⟨⟨Z646,(R (R Z5215 u27 27) u91 91),Z646,Z646⟩,⟨(R u65 Z1689 65),Z6060,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z7061,Z2598,Z2598⟩,⟨Z3644,Z7832,Z3644,Z3644⟩⟩,⟨⟨Z808,(R (R Z5376 u90 90) u106 106),Z808,Z808⟩,⟨(R u68 Z1848 68),(R Z6310 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7261,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3860⟩⟩,⟨⟨⟨Z264,Z4404,Z264,Z264⟩,⟨Z1128,(R (R Z5501 u27 27) u91 91),Z1128,Z1128⟩,⟨Z2052,Z6628,Z2052,Z2052⟩,⟨(R u126 Z3195 126),Z7562,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R (R Z5759 u106 106) u107 107),Z1490,Z1490⟩,⟨(R Z2347 u111 111),(R Z6961 u28 28),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3454,(R Z7737 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z682,Z5266,Z682,Z682⟩,⟨Z1729,(R Z6130 u28 28),Z1729,Z1729⟩,⟨Z2646,(R Z7097 u28 28),Z2646,Z2646⟩,Z3690⟩,⟨⟨Z873,(R Z5406 u90 90),Z873,Z873⟩,⟨Z1885,Z6368,Z1885,Z1885⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7297 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4232,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z977 20),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6456 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7419,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4548,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1174 71),(R Z5577 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6712,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3306 126),Z7622,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5019 u106 106),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1600 u91 91),(R (R Z5807 u107 107) u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2495,(R Z6996 u28 28),Z2495,Z2495⟩,⟨Z3534,(R Z7768 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R (R Z5316 u27 27) u90 90) u91 91),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1767,Z6200,Z1767,Z1767⟩,⟨(R u56 Z2677 56),Z7146,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4319 u27 27) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1072 u117 117),(R (R (R Z5460 u27 27) u91 91) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1976,Z6526,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7459,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4633 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5656,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,⟨Z3372,(R Z7688 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z609,(R (R Z5199 u90 90) u107 107),Z609,Z609⟩,⟨Z1649,Z5890,Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z7023,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z7801,Z3615,Z3615⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5354 u90 90) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1820,Z6252,Z1820,Z1820⟩,⟨Z2735,(R Z7238 u28 28),Z2735,Z2735⟩,Z3809⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R (R Z4356 u27 27) u91 91) u117 117),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1109,(R (R Z5482 u27 27) u91 91),Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z6580,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3106,(R Z7512 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4924,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1447,(R Z5710 u106 106),Z1447,Z1447⟩,⟨(R u76 Z2287 76),Z6934,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3424,Z7716,Z3424,Z3424⟩⟩,⟨⟨Z651,Z5227,Z651,Z651⟩,⟨(R u65 Z1698 65),Z6076,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z7070,Z2608,Z2608⟩,⟨Z3651,Z7845,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5383 u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1854 68),Z6322,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u63 Z2836 63),Z7273,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3866⟩⟩,⟨⟨⟨Z269,(R Z4435 u107 107),Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z5517 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2069,Z6638,Z2069,Z2069⟩,⟨(R u126 Z3200 126),Z7584,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4961 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1498,(R Z5768 u106 106),Z1498,Z1498⟩,⟨(R u126 Z2388 126),(R Z6972 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,(R Z7742 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z689,(R Z5279 u107 107),Z689,Z689⟩,⟨Z1737,Z6148,Z1737,Z1737⟩,⟨Z2651,Z7113,Z2651,Z2651⟩,Z3707⟩,⟨⟨Z882,(R (R (R Z5421 u27 27) u91 91) u106 106),Z882,Z882⟩,⟨Z1897,Z6386,Z1897,Z1897⟩,⟨(R u57 Z2933 57),Z7303,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4095,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5426 u27 27) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z6409 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),(R Z7354 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,Z4469,Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5549 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),Z6656,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7592 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,Z4977,Z459,Z459⟩,⟨(R u126 Z1541 126),(R Z5781 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6981,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3501,(R Z7749 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z703,Z5292,Z703,Z703⟩,⟨Z1751,Z6164,Z1751,Z1751⟩,⟨Z2662,Z7126,Z2662,Z2662⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4256 u27 27) u90 90) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5446 u27 27) u91 91),Z1023,Z1023⟩,⟨Z1957,Z6488,Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z7442,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4575 u106 106) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u56 Z1191 56),(R Z5619 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2160,Z6888,Z2160,Z2160⟩,⟨Z3320,Z7634,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z578 76),(R Z5027 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5821,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2503 u111 111),Z7004,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3570,Z7778,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5321 u27 27) u90 90) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1789,Z6214,Z1789,Z1789⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7158,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4325 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z6538 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7469,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4656,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R Z5670 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2248,Z6913,Z2248,Z2248⟩,⟨Z3380,(R Z7695 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z629,(R (R Z5208 u27 27) u91 91),Z629,Z629⟩,⟨Z1656,Z6036,Z1656,Z1656⟩,⟨Z2576,Z7039,Z2576,Z2576⟩,⟨Z3620,Z7821,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z795 76),(R Z5365 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1829,Z6276,Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7248 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4383 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5489 u27 27) u91 91),Z1119,Z1119⟩,⟨(R u56 Z2033 56),Z6596,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3119,(R Z7526 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z387,(R (R (R Z4937 u27 27) u90 90) u91 91),Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),Z5736,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u47 Z2310 47),Z6942,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3441,Z7726,Z3441,Z3441⟩⟩,⟨⟨Z663,Z5240,Z663,Z663⟩,⟨Z1706,Z6100,Z1706,Z1706⟩,⟨Z2619,Z7078,Z2619,Z2619⟩,Z3668⟩,⟨⟨(R u65 Z849 65),(R Z5392 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),Z6334,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7283,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4107 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5432 u27 27) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1924,Z6424,Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7401 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z292,(R Z4499 u117 117),Z292,Z292⟩,⟨(R u71 Z1161 71),Z5559,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z6674,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z7598,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4989,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u63 Z1557 63),(R (R Z5792 u107 107) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2454,Z6986,Z2454,Z2454⟩,⟨Z3512,(R Z7754 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z710 7),(R Z5299 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u106 106),Z6176,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R Z7135 u28 28),Z2666,Z2666⟩,Z3729⟩⟩,⟨⟨⟨Z35,(R (R Z4279 u90 90) u107 107),Z35,Z35⟩,⟨Z1044,(R (R (R Z5450 u27 27) u91 91) u117 117),Z1044,Z1044⟩,⟨Z1965,Z6500,Z1965,Z1965⟩,⟨(R u121 Z2964 121),(R Z7448 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4607 u107 107) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1197 56),(R Z5628 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u47 Z2196 47),Z6892,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3325,Z7656,Z3325,Z3325⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z5036,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5841,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z7011,Z2507,Z2507⟩,⟨Z3595,Z7787,Z3595,Z3595⟩⟩,⟨⟨Z758,(R (R Z5342 u90 90) u106 106),Z758,Z758⟩,⟨(R (R Z1813 u67 67) u107 107),Z6226,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2700,Z7172,Z2700,Z2700⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4336 u27 27) u91 91) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5473 u27 27) u91 91) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z6550 u28 28),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7481,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4680 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5678 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z6923,Z2256,Z2256⟩,⟨Z3386,Z7701,Z3386,Z3386⟩⟩,⟨⟨Z637,(R (R (R Z5212 u27 27) u91 91) u106 106),Z637,Z637⟩,⟨(R u1 Z1663 1),Z6048,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2586 u54 54),Z7056,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3637,Z7826,Z3637,Z3637⟩⟩,⟨⟨Z799,(R (R (R Z5373 u90 90) u106 106) u107 107),Z799,Z799⟩,⟨(R Z1844 u4 4),Z6302,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7255 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4393,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1125,Z1125⟩,⟨(R u56 Z2044 56),Z6610,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7537,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4953 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1476,(R (R Z5753 u106 106) u107 107),Z1476,Z1476⟩,⟨(R Z2344 u111 111),Z6953,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3447,(R Z7733 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z679,Z5245,Z679,Z679⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨Z2634,Z7090,Z2634,Z2634⟩,Z3675⟩,⟨⟨Z864,(R Z5398 u90 90),Z864,Z864⟩,⟨Z1865,Z6356,Z1865,Z1865⟩,⟨(R u56 Z2885 56),Z7289,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4196 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5436 u27 27) u91 91),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1937,Z6444,Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R Z7413 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z296,Z4527,Z296,Z296⟩,⟨(R u71 Z1169 71),Z5570,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z6698,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7613,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,(R Z5014 u106 106),Z493,Z493⟩,⟨(R Z1574 u27 27),(R (R Z5798 u107 107) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2472,Z6991,Z2472,Z2472⟩,⟨Z3527,(R Z7762 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5313 u27 27) u90 90) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u106 106),Z6192,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2672 56),Z7141,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4307 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1054,(R (R Z5457 u27 27) u91 91),Z1054,Z1054⟩,⟨Z1973,Z6516,Z1973,Z1973⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7454,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4627,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R Z5643 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u47 Z2206 47),Z6896,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3333,Z7681,Z3333,Z3333⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1639,(R Z5853 u117 117),Z1639,Z1639⟩,⟨(R u57 Z2525 57),Z7017,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3611,Z7796,Z3611,Z3611⟩⟩,⟨⟨(R Z780 u12 12),(R Z5350 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6244,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R Z2716 u84 84),(R Z7205 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3805⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R (R Z4344 u27 27) u91 91),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1103,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z6566 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7491 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4715 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5693,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2268 u12 12),Z6928,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3415,Z7708,Z3415,Z3415⟩⟩,⟨⟨Z647,(R (R Z5216 u27 27) u91 91),Z647,Z647⟩,⟨(R u65 Z1692 65),(R Z6062 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z7063,Z2602,Z2602⟩,⟨Z3645,Z7839,Z3645,Z3645⟩⟩,⟨⟨Z811,(R (R (R Z5378 u90 90) u106 106) u117 117),Z811,Z811⟩,⟨Z1850,Z6316,Z1850,Z1850⟩,⟨(R u56 Z2829 56),Z7263,(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3861⟩⟩,⟨⟨⟨Z265,(R Z4407 u117 117),Z265,Z265⟩,⟨Z1129,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1129,Z1129⟩,⟨Z2057,Z6632,Z2057,Z2057⟩,⟨(R u126 Z3197 126),Z7563,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4958 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1495,(R Z5761 u106 106),Z1495,Z1495⟩,⟨(R u126 Z2377 126),Z6965,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,(R Z7739 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z683,(R (R Z5268 u106 106) u107 107),Z683,Z683⟩,⟨Z1734,(R Z6132 u28 28),Z1734,Z1734⟩,⟨Z2647,Z7102,Z2647,Z2647⟩,Z3691⟩,⟨⟨(R u20 Z875 20),(R (R Z5418 u27 27) u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1888,Z6374,Z1888,Z1888⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7298,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4239 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z983 20),(R (R Z5441 u27 27) u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6460,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z7434 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4553 u106 106) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z5601,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z6884,Z2145,Z2145⟩,⟨(R (R Z3315 u120 120) u127 127),Z7623,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z519 u27 27),(R Z5021 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5809 u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2497,(R Z6997 u28 28),Z2497,Z2497⟩,⟨Z3563,Z7769,Z3563,Z3563⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1770,Z6202,Z1770,Z1770⟩,⟨(R u56 Z2678 56),Z7147,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4320 u27 27) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1073 u117 117),(R (R Z5462 u27 27) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,Z6529,Z1977,Z1977⟩,⟨Z3018,Z7461,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4635 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5661,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2243,Z6905,Z2243,Z2243⟩,⟨Z3373,(R Z7689 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z620,(R Z5200 u90 90),Z620,Z620⟩,⟨Z1651,Z5918,Z1651,Z1651⟩,⟨(R u121 Z2547 121),Z7025,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z7808,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z785 76),(R Z5355 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1821,(R Z6256 u28 28),Z1821,Z1821⟩,⟨Z2738,Z7243,Z2738,Z2738⟩,Z3823⟩⟩,⟨⟨⟨Z194,(R (R Z4363 u27 27) u91 91),Z194,Z194⟩,⟨Z1110,(R (R Z5483 u27 27) u91 91),Z1110,Z1110⟩,⟨(R u71 Z2022 71),Z6584,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3114,Z7518,Z3114,Z3114⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4930,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1458,(R Z5715 u106 106),Z1458,Z1458⟩,⟨(R u76 Z2288 76),(R Z6936 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3425,Z7717,Z3425,Z3425⟩⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨(R u65 Z1700 65),Z6080,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R Z7072 u28 28),Z2610,Z2610⟩,⟨Z3653,Z7848,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5384 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1855,Z6324,Z1855,Z1855⟩,⟨Z2837,Z7274,Z2837,Z2837⟩,Z3868⟩⟩,⟨⟨⟨Z270,Z4439,Z270,Z270⟩,⟨(R u7 Z1139 7),Z5519,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z6640,Z2071,Z2071⟩,⟨(R u126 Z3201 126),(R Z7588 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z436,(R (R Z4964 u27 27) u91 91),Z436,Z436⟩,⟨Z1499,(R (R Z5770 u106 106) u117 117),Z1499,Z1499⟩,⟨(R u126 Z2390 126),Z6973,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,(R Z7743 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z699,(R (R Z5281 u107 107) u117 117),Z699,Z699⟩,⟨Z1738,Z6152,Z1738,Z1738⟩,⟨Z2656,Z7116,Z2656,Z2656⟩,Z3708⟩,⟨⟨Z897,(R (R (R Z5422 u27 27) u91 91) u107 107),Z897,Z897⟩,⟨Z1899,Z6394,Z1899,Z1899⟩,⟨(R u57 Z2935 57),Z7305,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28699 ok28699)
